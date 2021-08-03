#serial 3
# Author: Lieuwe Vinkhuijzen <l.t.vinkhuijzen@liacs.leidenuniv.nl>
#
# SYNOPSIS
#
#   ACX_SDD([ACTION-IF-FOUND[, ACTION-IF-NOT-FOUND]])
#
AC_DEFUN([ACX_SDD], [

AC_ARG_WITH([libsdd],
  [AS_HELP_STRING([--with-libsdd=<prefix>],[libSDD prefix directory])])

case "$with_libsdd" in
  '') CHECK_DIR="/usr/local /usr /opt/local /opt/install" ;;
  no) CHECK_DIR="" ;;
   *) CHECK_DIR="$with_libsdd" ;;
esac

  
acx_libsdd=no
dnl where should we look for sdd? I found something in usr/local/lib/libsdd.a on my computer, is that it?
dnl libddd should be used via #include <ddd/DDD.h>, but this does not work
dnl currently because internal libddd header files expect the "ddd" directory
dnl in the include path.  Hence, some hoops to autodetect where libddd is
dnl installed.
for f in $CHECK_DIR; do
    if test -f "${f}/include/sdd/SDD.h"; then
        LIBDDD_INCLUDE="${f}"
        AC_SUBST([SDD_CPPFLAGS],["-I${f}/include/sdd"])
        AC_SUBST([LIBSDD],["${f}"])
        AC_SUBST([SDD_LDFLAGS],["-L${f}/lib"])
        acx_libsdd=yes
        break
    fi
done
            
if test x"$acx_libsdd"=xyes; then
    AC_SUBST([SDD_LIBS],[-lSDD])
    AC_LANG_PUSH([C++])
    AX_LET([CPPFLAGS], ["${SDD_CPPFLAGS} $CPPFLAGS"],
           [LDFLAGS], ["$SDD_LDFLAGS $LDFLAGS"],
           [LIBS], ["$SDD_LIBS $LIBS"], [
        AC_CHECK_HEADERS([SDD.h],acx_libsdd=yes,acx_libsdd=no)
        if test x"$acx_libsdd" = xyes; then
            AX_CXX_CHECK_LIB([SDD],[GSDD::size() const], acx_libsdd=yes, acx_libsdd=no)
        fi
    ])
    AC_LANG_POP([C++])
    AC_SUBST(CPPFLAGS, ["${SDD_CPPFLAGS} $CPPFLAGS"])
    AC_SUBST(LDFLAGS,  ["${SDD_LDFLAGS} $LDFLAGS"])
    $1
else
    $2
    AC_SUBST([LIBSDD],[""])
fi
])
