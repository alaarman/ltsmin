// -*- tab-width:4 ; indent-tabs-mode:nil -*-
#include <hre/config.h>

extern "C" {
#include <pins-lib/pins.h>
}

#include <sylvan_obj.hpp>
#include <bvec_sylvan.h>
#include <pins2lts-sym/aux/options.h>
#include <pins-lib/modules/pnml-pins.h>
#include <sylvan.h>

using namespace std;
using namespace sylvan;


extern "C" {
#include <assert.h>
#include <ctype.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>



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

void
init_rels_bdd (model_t reorder, model_t orig, int xstatebits)
{
    pn_context_t *pn = (pn_context_t *) GBgetContext(orig);
    size_t ntrans = pn->num_transitions;
    size_t nplace = lts_type_get_state_length(ltstype);
    //HREassert(ntrans == nGrps);
    group_context_t rg = (group_context_t) GBgetContext(reorder);

    assert(ARC_IN  == 0);
    assert(ARC_OUT == 1);
    uint32_t inout[2][nplace];
    uint32_t values[nplace * 2];
    int      copy[nplace * 2];

    Bdd Trans;
    Bdd Rel;

    vector<Bvec>            Bits[2];
    Bits[0].resize(N);
    Bits[1].resize(N);
    uint32_t var = 0;
    for (int p = 0; p < N; p++) {
        for (int i = 0; i < xstatebits; i++) {
            Bits[0][p].push_back(Bdd(var++));    // even
            Bits[1][p].push_back(Bdd(var++));    // odd
        }
    }

    // Loop over transitions
    for (int g = 0; g < nGrps; g++) {

        int                 begin = rg->transbegin[g];
        int                 end = rg->transbegin[g + 1];

        Rel = sylvan_false;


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

            Trans = sylvan_true;

            for (int *p = ci_begin(l_projs[g]); p != ci_end(l_projs[g]); p++) {   // produced from reorder layer!
                int in  = inout[ARC_IN ][*p];
                int out = inout[ARC_OUT][*p];

                Bvec In(xstatebits, in);
                Trans = Trans & (Bits[0][*p] >= In);
                Bvec Diff(xstatebits, out - in);
                Trans = Trans & (Bits[1][*p] == (Bits[0][*p] + Diff));

//                // TODO: Check carry bit?
//                Bdd Carry;
//                Bvec::bvec_add(&Carry, Bits[0][*p], Diff);
//                Trans &= !Carry;
            }

            Rel |= Trans;
        }

        ((uint64_t *)group_next[g])[3] = Rel.GetBDD();  // please God, forgive me.
    }
}


}
