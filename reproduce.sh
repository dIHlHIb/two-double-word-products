#!/bin/sh
# From the directory containing the sources. No external data required.
set -eu
export LC_ALL=C
mkdir -p build
export TMPDIR="$PWD/build"
compile() {
    "${CC:-cc}" -std=c11 -Wall -Wextra -Werror -O2 -ffp-contract=off "$1.c" -lm -o "build/$1"
}
case "${1:-all}" in
    all) compile grid
         compile native
         compile exhaust ;;
    check) test -x build/grid && test -x build/native && test -x build/exhaust ;;
    grid|native|exhaust) exec "${CC:-cc}" -std=c11 -Wall -Wextra -Werror -O2 -ffp-contract=off "$1.c" -lm -o "build/$1" ;;
    *) exit 2 ;;
esac
python3 -B check.py
python3 -B certificate.py
python3 -B stress.py
build/grid
build/exhaust 6
python3 -B check.py --native >build/trace.txt
build/native <build/trace.txt
echo "All checks passed."
