// -*- tab-width:4 ; indent-tabs-mode:nil -*-
#include <hre/config.h>

#include <assert.h>
#include <ctype.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include <libxml/parser.h>
#include <libxml/tree.h>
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

static char            *files[2];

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


static void
init_rels (model_t reorder, model_t orig)
{
    pn_context_t *pn = GBgetContext(orig);
    size_t ntrans = pn->num_transitions;
    size_t nplace = SIgetCount(pn->place_names);
    //HREassert(ntrans == nGrps);
    group_context_t rg = GBgetContext(reorder);

    HREassert(ARC_IN  == 0);
    HREassert(ARC_OUT == 1);
    uint32_t inout[2][nplace];
    uint32_t values[nplace * 2];
    int      copy[nplace * 2];

    int NVAL = 1<<7;           //nr of values to consider (max tokens)
    int MAXT = 10;
    MDD Temp[MAXT];
    for (int i = 0; i < MAXT; i++) lddmc_protect(&Temp[i]);
    MDD Trans = lddmc_true;
    lddmc_protect(&Trans);
    MDD Rel = lddmc_false;
    lddmc_protect(&Rel);

    // Loop over transitions
    for (int g = 0; g < nGrps; g++) {

        Trans = lddmc_false;

        int                 begin = rg->transbegin[g];
        int                 end = rg->transbegin[g + 1];
        for (int *t = &rg->transmap[begin]; t != &rg->transmap[end]; t++) {

            // convert transition to vector addition system
            memset(inout[0], 0, sizeof(uint32_t[nplace]));
            memset(inout[1], 0, sizeof(uint32_t[nplace]));
            int start = pn->transitions[*t].start;
            for (arc_t *arc = pn->arcs + start; arc->transition == *t; arc++) {
                int place = rg->statemap[arc->place];
                switch(arc->type) {
                    case ARC_IN :  inout[ARC_IN ][place] += arc->num; break;
                    case ARC_OUT:  inout[ARC_OUT][place] += arc->num; break;
                    case ARC_LAST: break;
                }
            }

            for (int v = 0; v < NVAL; v++) {
                int iv = 0;
                for (int *p = ci_begin(l_projs[g]); p != ci_end(l_projs[g]); p++) {   // produced from reorder layer!
                    int in  = inout[ARC_IN ][*p];
                    int out = inout[ARC_OUT][*p];
                    if (in == 0 && out == 0) {
                        values[iv  ] = 0;
                        copy  [iv++] = 1;
                    } else if (in == out) {
                        values[iv  ] = v + in;  // min read (guard)
                        copy  [iv++] = 0;
                        values[iv  ] = 0;
                        copy  [iv++] = 1;
                    } else {
                        values[iv  ] = v + in;  // min read (guard)
                        copy  [iv++] = 0;
                        values[iv  ] = v + out;
                        copy  [iv++] = 0;
                    }
                }
                Trans = lddmc_union_cube_copy(Trans, values, copy, iv);
            }

            //Rel = lddmc_union(Rel, Trans);
        }

        ((uint64_t *)group_next[g])[3] = Trans;  // please God, forgive me.
    }

    for (int i = 0; i < MAXT; i++) lddmc_unprotect(&Temp[i]);
    lddmc_unprotect(&Trans);
    lddmc_unprotect(&Rel);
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

            if (inhibit_matrix != NULL) {
                inhibit_class_count = dm_nrows(inhibit_matrix);
                class_enabled = (vset_t*)RTmalloc(inhibit_class_count * sizeof(vset_t));
                for(int i=0; i<inhibit_class_count; i++) {
                    class_enabled[i] = vset_create(domain, -1, NULL);
                }
            }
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

//int actual_main(int argc, char *argv[]){
//    HREinitBegin(argv[0]);
//    HREaddOptions(options, "Tool for genering transition relations for petrinets."
//                           "\n\nOptions");
//    //lts_lib_setup();
//    HREinitStart(&argc,&argv,1,-1,files,"<arguments> <file>");

VOID_TASK_1(actual_main, void*, arg)
{
    int argc = ((struct args_t*)arg)->argc;
    char **argv = ((struct args_t*)arg)->argv;

    /* initialize HRE */
    HREinitBegin(argv[0]);
    HREaddOptions(options,"Tool for genering transition relations for petrinets.\n\nOptions");
    //lts_lib_setup(); // add options for LTS library
    HREinitStart(&argc,&argv,2,2,files,"<arguments> <file>");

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
    if (model == model1) {
        N = lts_type_get_state_length(GBgetLTStype(model));
        nGrps = dm_nrows(GBgetDMInfo(model));
        int *order = RTmalloc(sizeof(int[max(N,nGrps)]));
        for(int i = 0; i < nGrps; i++) order[i] = i;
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
    GBgetInitialState(model, src);
    vset_add(initial, src);
    Print(infoShort, "got initial state");

    init_rels (model, model1);

    HREassert(0 == strncmp(".ldd", files[1] + strlen(files[1]) - 4, 4), "Use .ldd file to write to.");
    do_dd_output(files[1]);

    HREexit(EXIT_SUCCESS);
}


int
main (int argc, char *argv[])
{
    struct args_t args = (struct args_t){argc, argv};
    poptContext optCon = poptGetContext(NULL, argc, (const char**)argv, lace_options, 0);
    while(poptGetNextOpt(optCon) != -1 ) { /* ignore errors */ }
    poptFreeContext(optCon);

    lace_init(lace_n_workers, lace_dqsize);
    lace_startup(lace_stacksize, TASK(actual_main), (void*)&args);

    return 0;
}
