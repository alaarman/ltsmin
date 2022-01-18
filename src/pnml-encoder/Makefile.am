AM_CPPFLAGS += -I$(top_srcdir)/lib -I$(top_builddir)/lib

SYM_CPP_FLAGS = $(AM_CPPFLAGS) $(PROFILER_CPPFLAGS)
SYM_LD_FLAGS = $(AM_LDFLAGS) $(PROFILER_LDFLAGS)
SYM_C_FLAGS = $(AM_CFLAGS) $(PROFILER_CFLAGS)

LIBZZZ  = libpins2lts_sym.la
LIBZZZ += ../pins-lib/libpins.la
LIBZZZ += ../vset-lib/libvset.la
LIBZZZ += ../pins2lts-sym/maxsum/libmaxsum.la
LIBZZZ += ../spg-lib/libspg.la
LIBZZZ += ../mc-lib/libmc.la
LIBZZZ += $(top_builddir)/lib/libgnu.la

if HAVE_SYLVAN
LIBZZZ += $(SYLVAN_LIBS)
SYM_C_FLAGS += $(SYLVAN_CFLAGS)
endif



noinst_LTLIBRARIES  = libpins2lts_sym.la

# libpins2lts_sym.la
libpins2lts_sym_la_SOURCES  =  ../pins2lts-sym/aux/options.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/aux.c ../pins2lts-sym/alg/aux.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/bfs.c ../pins2lts-sym/alg/bfs.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/chain.c ../pins2lts-sym/alg/chain.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/pg.c ../pins2lts-sym/alg/pg.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/mu.c ../pins2lts-sym/alg/mu.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/reach.c ../pins2lts-sym/alg/reach.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/alg/sat.c ../pins2lts-sym/alg/sat.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/aux/output.c ../pins2lts-sym/aux/output.h
libpins2lts_sym_la_SOURCES  += ../pins2lts-sym/aux/prop.c ../pins2lts-sym/aux/prop.h
#libpins2lts_sym_la_SOURCES  += bitvec.cpp bitvec.h
#libpins2lts_sym_la_SOURCES  += bvec_sylvan.cpp bvec_sylvan.h
libpins2lts_sym_la_CPPFLAGS = $(SYM_CPP_FLAGS)
libpins2lts_sym_la_CFLAGS   = $(SYM_C_FLAGS)
libpins2lts_sym_la_LDFLAGS  = $(SYM_LD_FLAGS)



bin_PROGRAMS  = pnml-encode

# pnml-encode
pnml_encode_SOURCES   = pnml-encode.c rel-bdd.cpp rel-bdd.h ../pins2lts-sym/aux/options.c  bitvec.cpp bitvec.h bvec_sylvan.cpp bvec_sylvan.h
pnml_encode_SOURCES  += ../pins-lib/modules/pnml-pins.c ../pins-lib/modules/pnml-pins.h
pnml_encode_LDADD     = $(PNML_LIBS) $(LIBZZZ) ../andl-lib/libandl.la
pnml_encode_CPPFLAGS  = -DPNML $(SYM_CPP_FLAGS)
pnml_encode_CXXFLAGS  = -std=gnu++11
pnml_encode_LDFLAGS   = $(SYM_LD_FLAGS)
pnml_encode_CFLAGS    = $(SYM_C_FLAGS) $(PNML_CFLAGS)
nodist_EXTRA_pnml_encode_SOURCES = automake-force-linker.cxx # req. by vset



















