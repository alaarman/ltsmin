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
    Bvec Action;
    for (int i = 0; i < xstatebits; i++) {
        Action.push_back(Bdd(var++));
    }

    // Loop over transitions
    for (int g = 0; g < nGrps; g++) {

        Rel = sylvan_false;
        int                 begin = rg->transbegin[g];
        int                 end = rg->transbegin[g + 1];
        for (int *t = &rg->transmap[begin]; t != &rg->transmap[end]; t++) {

            // convert transition to vector addition system
            memset(inout[0], 0, sizeof(uint32_t[nplace]));
            memset(inout[1], 0, sizeof(uint32_t[nplace]));
            int start = pn->transitions[*t].start;

//            Printf1(info,  "%3d:    ", g);
            for (arc_t *arc = pn->arcs + start; arc->transition == *t; arc++) {
                int place = rg->statemap[arc->place];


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

            Bvec Zero(xstatebits, 0);
            Trans = Action == Zero;

            for (int *p = ci_end(l_projs[g]) - 1; p >= ci_begin(l_projs[g]); p--) {   // produced from reorder layer!

                int in  = inout[ARC_IN ][*p];
                int out = inout[ARC_OUT][*p];
                if (1) {
                    Bvec In(xstatebits, in);
                    Bvec Out(xstatebits, out);
                    if (in) {
                        Trans &= (Bits[0][*p] >= In);
                        Trans &= (Bits[1][*p] == (Bits[0][*p] - In));
                    } else if (out) {
                        Trans &= (Bits[1][*p] == (Bits[0][*p] + Out));
                    } else {
                        Trans &= (Bits[1][*p] ==  Bits[0][*p]);
                    }
//                    Trans &= (Bits[1][*p] == ((Bits[0][*p] + Out) - In));


//                    Bvec One(xstatebits, 1);
//                    Trans = Trans & (Bits[0][*p] <= One);
//                    Trans = Trans & (Bits[1][*p] == Bits[0][*p] + One);

//                    Bvec In(xstatebits, in);
//                    Bvec Out(xstatebits, out);
//                    Bdd Carry;
//                    Bvec Res = Bvec::bvec_add(&Carry, Bits[0][*p], Out);
//                    Res = Bvec::bvec_sub(&Carry, Res, In);
//                    Trans = Trans & (Bits[1][*p] == Res);
//                    Trans = Trans & (Bits[0][*p] >= In) & !Carry;
//                } else if (out) {
//                    Bvec Out(xstatebits, out);
//                    Trans = Trans & (Bits[1][*p] == (Bits[0][*p] + Out));
//                } else {
//                    Trans = Trans & (Bits[1][*p] == Bits[0][*p]);
                }
            }
            Rel |= Trans;
        }
        ((uint64_t *)group_next[g])[3] = Rel.GetBDD();  // please God, forgive me.
    }
}


}






