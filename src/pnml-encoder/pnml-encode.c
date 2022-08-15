// -*- tab-width:4 ; indent-tabs-mode:nil -*-
#include <hre/config.h>

#include <assert.h>
#include <ctype.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include <dm/bitvector.h>
#include <dm/dm.h>
#include <hre/stringindex.h>
#include <hre/unix.h>
#include <hre/user.h>
#include <ltsmin-lib/ltsmin-standard.h>
#include <mc-lib/atomics.h>
#include <pins2lts-sym/aux/options.h>
#include <pins2lts-sym/aux/output.h>
#include <pins2lts-sym/aux/prop.h>
#include <pins-lib/pins.h>
#include <pins-lib/pins2pins-group.h>
#include <pins-lib/pins-impl.h>
#include <pins-lib/modules/pnml-pins.h>
#include <pins-lib/pins-util.h>
#include <vset-lib/vector_set.h>

#include <sylvan.h>
#include <sylvan_int.h>
#include <sylvan_ldd.h>

#include <rel-bdd.h>

static char            *files[2];
static int docopy = 0;
static int merge = 0;
static int reachability = 0;
static int max_val = 8;
static int hmorph = 0;

int vset_count_dbl(vset_t set, long* nodes, long double* elements);
int vset_count_ldbl(vset_t set, long* nodes, long double* elements);

vset_count_t vset_count_fn = &vset_count_dbl;
vset_next_t vset_next_fn = vset_next;

int
vset_count_dbl(vset_t set, long* nodes, long double* elements)
{
    if (elements != NULL) {
        *elements = 0.0;
        double e;
        vset_count(set, nodes, &e);
        *elements += e;
        if(vdom_supports_ccount(domain) && isinf(e)) {
            vset_count_fn = &vset_count_ldbl;
            vset_count_fn(set, nodes, elements);
            return LDBL_DIG;
        }
    } else {
        vset_count(set, nodes, NULL);
    }
    return DBL_DIG;
}
int
vset_count_ldbl(vset_t set, long* nodes, long double* elements)
{
    vset_ccount(set, nodes, elements);
    return LDBL_DIG;
}


typedef struct group_context {
    int                 len;
    int                *transbegin;
    int                *transmap;
    int                *statemap;
    int                *groupmap;
    TransitionCB        cb;
    void               *user_context;
    int               **group_cpy;
    int                 group;
}                  *group_context_t;

static void enum_edges(void *context, int *src)
{
    for (int i = 0; i < N; i++) {
        Printf1(info, "%2d, ", src[i] );
    }
    Printf1(info,  "\n");
}

static MDD lddmc_make_homomorphism_node(uint32_t value, bool neg, MDD ifeq, MDD ifneq)
{
    HREassert(value < (uint32_t)(1<<30)); 
    // value should always be a positive int
    value = value | 0x80000000; // first bit is hmorph flag
    if (neg) value = value | 0x40000000; // second bit is sign
    return lddmc_makenode(value, ifeq, ifneq);
}


typedef struct ctx_s {
    model_t model;
    int group;
    vset_t set;
    int *src;
} ctx_t;

void next_states(void*context,transition_info_t*transition_info,int*dst,int*cpy)
{
    ctx_t *ctx = (ctx_t *) context;
    if (!vset_member(ctx->set, dst)) {
        enum_edges(NULL, ctx->src);
        enum_edges(NULL, dst);
        Printf1(info,  "(%d)\n", ctx->group);
        vset_enum(ctx->set, enum_edges, NULL);
        exit(1);
    }
}

static void test_edges(void *context, int *src)
{
    ctx_t *ctx = (ctx_t *) context;
    ctx->src = src;
    GBgetTransitionsLong(ctx->model, ctx->group, src, next_states, ctx);
}

void
reach (int *order)
{
    enum_edges(NULL, order);

    vset_t visited1 = vset_create(domain, -1, NULL);
    vset_t temp = vset_create(domain, -1, NULL);
    vset_t temp2 = vset_create(domain, -1, NULL);
    vset_t temp3 = vset_create(domain, -1, NULL);
    vset_copy(visited, initial);
    int level = 0;
    do {
        vset_copy(visited1, visited);
        long int nodes;
        double states;
        vset_count(visited, &nodes, &states);
        Print1(info, "level [%d] has %.0f states and %lu nodes", level++, states, nodes);
//        vset_enum(visited, enum_edges, NULL);
//        if (level == 2) exit(0);
        for (int g = 0; g < nGrps; g++) {
            vset_next(temp2, visited, group_next[g]);

            ctx_t ctx;
            ctx.set = temp2;
            ctx.group = g;
            ctx.model = model;
            vset_enum(visited, test_edges, &ctx);

            vset_union(temp, temp2);
        }
        vset_union(visited, temp);
    } while(!vset_equal(visited, visited1));

}


VOID_TASK_3(enum_edges2, uint32_t*, values, size_t, count, struct enum_context*, ctx)
{
    for (int i = 0; i < count; i++) {
        Printf1(info, "%2d, ", values[i] );
    }
    Printf1(info,  "\n");
}


typedef struct vector_relation {
    vdom_t dom;

    expand_cb expand; // callback for on-the-fly learning in saturation
    void *expand_ctx; // callback parameter

    MDD mdd;          // LDD of the relation

    int r_k, w_k;     // number of read/write in this relation
    int *r_proj;
    int *w_proj;

    // The following variables are computed based on the above variables

    int size;         // depth of the LDD
    MDD meta;         // "meta" for set_next, set_prev

    // The following variables are for the Saturation implementation

    int topvar;       // top variable depth (vs full vector)
    MDD topmeta;      // "meta" for set_next, set_prev (at <topvar>)
    MDD topread;      // "meta" for getting short read vectors (at <topvar>)
    MDD r_meta;       // meta of read vector (relative to full)
} rel_tt ;


static void
init_rels_ldd (model_t reorder, model_t orig)
{
    pn_context_t *pn = GBgetContext(orig);
//    size_t ntrans = pn->num_transitions;
    size_t nplace = SIgetCount(pn->place_names);
    //HREassert(ntrans == nGrps);
    group_context_t rg = GBgetContext(reorder);

    rel_tt **Groups = (rel_tt **)group_next;

    int placemap[N];
    for (int i = 0; i < N; i++) {
        placemap[ rg->statemap[i] ] = i;
    }

    HREassert(ARC_IN  == 0);
    HREassert(ARC_OUT == 1);
    uint32_t inout[2][nplace];
    long int nodes;
    double states;

    //HREassert(max_val < 30);
    int NVAL = 1ULL<<max_val;           //nr of values to consider (max tokens)
    MDD Trans = lddmc_true;
    lddmc_protect(&Trans);
    MDD Rel = lddmc_false;
    lddmc_protect(&Rel);
    MDD Val = lddmc_false;
    lddmc_protect(&Val);
    MDD Temp = lddmc_false;
    lddmc_protect(&Temp);
    MDD Union = lddmc_false;
    lddmc_protect(&Union);
    LACE_ME;

    // Loop over transitions
    for (int g = 0; g < nGrps; g++) {
        Rel = lddmc_false;
        int                 begin = rg->transbegin[g];
        int                 end = rg->transbegin[g + 1];
        for (int *t = &rg->transmap[begin]; t != &rg->transmap[end]; t++) {

            // convert transition to vector addition system
            memset(inout[0], 0, sizeof(uint32_t[nplace]));
            memset(inout[1], 0, sizeof(uint32_t[nplace]));
            int start = pn->transitions[*t].start;

//            Printf1(info,  "%3d:    ", g);
            for (arc_t *arc = pn->arcs + start; arc->transition == *t; arc++) {
                int place = placemap[arc->place];

//                Printf1(info,  "(%c) %2d, ", arc->type == ARC_IN ? 'i' : 'o', place);
                switch(arc->type) {
                    case ARC_IN :  inout[ARC_IN ][place] += arc->num; break;
                    case ARC_OUT:  inout[ARC_OUT][place] += arc->num; break;
                    case ARC_LAST: break;
                }
//                HREassert(!arc->safe);
                HREassert(ci_find(l_projs[g], place) != -1);
            }
//            Printf1(info,  "\n");

            Trans = lddmc_makenode(0, lddmc_true, lddmc_false); // action label

            for (int *p = ci_end(l_projs[g]) - 1; p >= ci_begin(l_projs[g]); p--) {   // produced from reorder layer!
                int in  = inout[ARC_IN ][*p];
                int out = inout[ARC_OUT][*p];

                if (!dm_is_set(write_matrix, g, *p)) {  // not-write can only be introduced by -r-2r
                    HREassert(in == 0 && out == 0);
                    Val = lddmc_make_copynode(Trans, lddmc_false);
                } else if (!dm_is_set(read_matrix, g, *p)) { // safe places
                    Val = lddmc_makenode(out, Trans, lddmc_false);
                } else {
                    Val = lddmc_false;
                    // forall v >= in, read (v), write (v + out - in)
                    if (hmorph) {
                        Temp = lddmc_make_homomorphism_node(abs(out-in), (out<in), Trans, lddmc_false); // write v + out - in
                        Val = lddmc_make_homomorphism_node(in, 0, Temp, Val); // only when v >= in
                    }
                    else {
                        for (int v = NVAL - 1; v >= in; v--) {
                            Temp = lddmc_makenode(v + out - in, Trans, lddmc_false);
                            Val = lddmc_makenode(v, Temp, Val);
                        }
                    }
                }
                Trans = Val;
            }

            Rel = lddmc_union(Rel, Trans);
        }
//        lddmc_sat_all_nopar(Rel, (lddmc_enum_cb)TASK(enum_edges2), NULL);
        Groups[g]->mdd = Rel;

//        char str[1024];
//        sprintf(str, "a-%d.dot", g);
//        FILE *fp = fopen(str, "w");
//        lddmc_fprintdot(fp, Group->mdd);

        vrel_count(group_next[g], &nodes, &states);
        Printf1(infoLong,  "Group LDD %d  has %.0f states and %lu nodes\n", g, states, nodes);
    }
    lddmc_unprotect(&Trans);
    lddmc_unprotect(&Temp);
    lddmc_unprotect(&Rel);
    lddmc_unprotect(&Val);
}

/**
 *   Setup of vsets, copied from pins2lts-sym
 */

static void
init_domain(vset_implementation_t impl)
{
    domain = vdom_create_domain(N, impl);

    for (int i = 0; i < dm_ncols(GBgetDMInfo(model)); i++) {
        vdom_set_name(domain, i, lts_type_get_state_name(ltstype, i));
    }

    group_next     = (vrel_t*)RTmalloc(nGrps * sizeof(vrel_t));
    group_explored = (vset_t*)RTmalloc(nGrps * sizeof(vset_t));
    group_tmp      = (vset_t*)RTmalloc(nGrps * sizeof(vset_t));
    r_projs        = (ci_list **)RTmalloc(sizeof(ci_list *[nGrps]));
    w_projs        = (ci_list **)RTmalloc(sizeof(ci_list *[nGrps]));

    l_projs        = (ci_list **)RTmalloc(sizeof(ci_list *[sLbls]));
    label_false    = (vset_t*)RTmalloc(sLbls * sizeof(vset_t));
    label_true     = (vset_t*)RTmalloc(sLbls * sizeof(vset_t));
    label_tmp      = (vset_t*)RTmalloc(sLbls * sizeof(vset_t));

    if (!vdom_separates_rw(domain) && !PINS_USE_GUARDS) {
        read_matrix = GBgetDMInfo(model);
        write_matrix = GBgetDMInfo(model);
        Warning(info, "Using GBgetTransitionsShort as next-state function");
        transitions_short = GBgetTransitionsShort;
    } else if (!vdom_separates_rw(domain) && PINS_USE_GUARDS) {
        read_matrix = GBgetMatrix(model, GBgetMatrixID(model, LTSMIN_MATRIX_ACTIONS_READS));
        write_matrix = GBgetDMInfo(model);
        Warning(info, "Using GBgetActionsShort as next-state function");
        transitions_short = GBgetActionsShort;
    } else if (vdom_separates_rw(domain) && !PINS_USE_GUARDS) {
        read_matrix = GBgetDMInfoRead(model);
        write_matrix = GBgetDMInfoMayWrite(model);
        Warning(info, "Using GBgetTransitionsShortR2W as next-state function");
        transitions_short = GBgetTransitionsShortR2W;
    } else { // vdom_separates_rw(domain) && PINS_USE_GUARDS
        read_matrix = GBgetMatrix(model, GBgetMatrixID(model, LTSMIN_MATRIX_ACTIONS_READS));
        write_matrix = GBgetDMInfoMayWrite(model);
        Warning(info, "Using GBgetActionsShortR2W as next-state function");
        transitions_short = GBgetActionsShortR2W;
    }

    r_projs = (ci_list **) dm_rows_to_idx_table (read_matrix);
    w_projs = (ci_list **) dm_rows_to_idx_table (write_matrix);
    for(int i = 0; i < nGrps; i++) {

        if (HREme(HREglobal())==0)
        {
            if (vdom_separates_rw(domain)) {
                group_next[i] = vrel_create_rw (domain, r_projs[i]->count, r_projs[i]->data, w_projs[i]->count, w_projs[i]->data);
            } else {
                group_next[i] = vrel_create (domain, r_projs[i]->count, r_projs[i]->data);
            }

            group_explored[i] = vset_create (domain, r_projs[i]->count, r_projs[i]->data);
            group_tmp[i]      = vset_create (domain, r_projs[i]->count, r_projs[i]->data);
        }
    }

    l_projs = (ci_list **) dm_rows_to_idx_table (GBgetStateLabelInfo(model));
    for (int i = 0; i < sLbls; i++) {

        /* Indeed, we skip unused state labels, but allocate memory for pointers
         * (to vset_t's). Is this bad? Maybe a hashmap is worse. */
        if (bitvector_is_set(&state_label_used, i)) {

            if (HREme(HREglobal()) == 0) {
                label_false[i]  = vset_create(domain, l_projs[i]->count, l_projs[i]->data);
                label_true[i]   = vset_create(domain, l_projs[i]->count, l_projs[i]->data);
                label_tmp[i]    = vset_create(domain, l_projs[i]->count, l_projs[i]->data);
            }
        } else {
            label_false[i]  = NULL;
            label_true[i]   = NULL;
            label_tmp[i]    = NULL;
        }
    }

    l_projs = (ci_list **) dm_rows_to_idx_table (GBgetDMInfo(model));
}

/**
 *   HRE loading stuff
 */

struct args_t
{
    int argc;
    char **argv;
};

#define init_hre(c) TOGETHER(init_hre, c)
VOID_TASK_1(init_hre, hre_context_t, context)
{
    if (LACE_WORKER_ID != 0) {
        HREprocessSet(context);
        HREglobalSet(context);
    }
}

struct poptOption pnml_encode_options[] = {
    {"reach", 0, POPT_ARG_VAL, &reachability, 1, "Check correctness with reach (& next-state function).", NULL },
    {"merge", 0, POPT_ARG_VAL, &merge, 1, "Merge relations.", NULL },
    {"copy", 0, POPT_ARG_VAL, &docopy, 1, "Use copy nodes (deprecated: use -r-2r ).", NULL },
    {"hmorph", 0, POPT_ARG_VAL, &hmorph, 1, "Use homomorphism nodes.", NULL },
    {"maxval", 0, POPT_ARG_INT, &max_val, 0, "Number of values (logarithm2) considered in LDDs (default: 8).", NULL },
     POPT_TABLEEND
};

struct poptOption options2[] = {
    {NULL, 0, POPT_ARG_INCLUDE_TABLE, pnml_encode_options, 0, NULL, NULL},
    {NULL, 0, POPT_ARG_INCLUDE_TABLE, options, 0, NULL, NULL},
     POPT_TABLEEND
};

VOID_TASK_1(actual_main, void*, arg)
{
    int argc = ((struct args_t*)arg)->argc;
    char **argv = ((struct args_t*)arg)->argv;

    /* initialize HRE */
    HREinitBegin(argv[0]);
    HREaddOptions(options2,"Tool for genering transition relations for petrinets.\n\nOptions");
    //lts_lib_setup(); // add options for LTS library
    HREinitStart(&argc,&argv,2,2,files,"<arguments> <file>");
    char *ext = files[1] + strlen(files[1]) - 4;
    if (0 == strncmp(".ldd", ext, 4)) {
        vset_default_domain = VSET_LDDmc;
    } else if (0 == strncmp(".bdd", ext, 4)) {
        vset_default_domain = VSET_Sylvan;
    } else {
        Print1(lerror, "Use .ldd or .bdd file extension for write file.");
        HREabort(-1);
    }

    /* initialize HRE on other workers */
    init_hre(HREglobal());

    /* turn off Lace for now to speed up while not using parallelism */
    lace_suspend();

    model = GBcreateBase ();
    GBsetChunkMap (model, simple_table_factory_create());
    Print1 (info, "Loading model from %s", files[0]);
    model_t             model1 = model; // original model without reordering wrapper
    GBloadFile (model, files[0], &model);

    // Fake reordering, if none is supplied (so we can always assume there is a reordering wrapper)
    int *order;
    N = lts_type_get_state_length(GBgetLTStype(model));
    nGrps = dm_nrows(GBgetDMInfo(model));
    order = RTmalloc(sizeof(int[max(N,nGrps)]));
    for(int i = 0; i < max(N,nGrps); i++) order[i] = i;
    if (model == model1) {
        GBsetVarPerm(model, order);
        GBsetGroupPerm(model, order);
        model = GBregroup(model);
    }
    HREassert(model != model1);

    HREbarrier(HREglobal());
    if (HREme(HREglobal())==0 && log_active(infoLong) && !no_matrix) {
        fprintf(stderr, "Dependency Matrix:\n");
        GBprintDependencyMatrixCombined(stderr, model);
    }
    ltstype = GBgetLTStype(model);
    N = lts_type_get_state_length(ltstype);
    eLbls = lts_type_get_edge_label_count(ltstype);
    sLbls = GBgetStateLabelInfo(model) == NULL ? 0 : dm_nrows(GBgetStateLabelInfo(model));
    nGrps = dm_nrows(GBgetDMInfo(model));
    max_sat_levels = (N / sat_granularity) + 1;
    if (HREme(HREglobal())==0) {
        Warning(info, "state vector length is %d; there are %d groups", N, nGrps);
    }
    HREbarrier(HREglobal());

    /* initialize action detection */
    act_label = lts_type_find_edge_label_prefix (ltstype, LTSMIN_EDGE_TYPE_ACTION_PREFIX);
    if (act_label != -1) action_typeno = lts_type_get_edge_label_typeno(ltstype, act_label);
    bitvector_create(&state_label_used, sLbls);
    init_maxsum(ltstype);

    lace_resume();

    init_domain(vset_default_domain);

    visited = vset_create(domain, -1, NULL);
    initial = vset_create(domain, -1, NULL);
    int src[N];
    long int nodes;
    double states;
    GBgetInitialState(model, src);
    vset_add(initial, src);
    vset_count(initial, &nodes, &states);
    Print(infoShort, "DD for initial %.0f states and %lu nodes", states, nodes);


    switch (vset_default_domain) {
    case VSET_LDDmc:
        init_rels_ldd (model, model1);
        break;
    case VSET_Sylvan: {
        int a[N];
        memset(a, 0, sizeof(int[N]));
        vset_t temp = vset_create(domain, 1, a);
        vset_add(temp, a);
        vset_count(temp, &nodes, NULL);
        Print1(info, "BITS PER INT: %d", nodes -1);

        init_rels_bdd (model, model1, nodes - 1);
        break;
    }
    default: HREassert(false);
    }

    if (reachability)
        reach(order);

    do_dd_output(files[1]);

    HREexit(EXIT_SUCCESS);
}

struct poptOption options3[] = {
    {NULL, 0, POPT_ARG_INCLUDE_TABLE, pnml_encode_options, 0, NULL, NULL},
    {NULL, 0, POPT_ARG_INCLUDE_TABLE, lace_options, 0, NULL, NULL},
     POPT_TABLEEND
};

int
main (int argc, char *argv[])
{
    struct args_t args = (struct args_t){argc, argv};
    poptContext optCon = poptGetContext(NULL, argc, (const char**)argv, options3, 0);
    while(poptGetNextOpt(optCon) != -1 ) { /* ignore errors */ }
    poptFreeContext(optCon);

    //HREassert(max_val >= 1)
    pthread_attr_t attr;
    size_t stacksize;
    pthread_attr_init(&attr);
    pthread_attr_getstacksize(&attr, &stacksize);
    printf("%ld\n", stacksize);
    //lace_stacksize = stacksize << max(0, max_val - 10);

    lace_init(lace_n_workers, lace_dqsize);
    lace_startup(lace_stacksize, TASK(actual_main), (void*)&args);

    return 0;
}
