#!/bin/bash
# all tests of NOTE-7; every line: list, letters, copies, words, ranks, failures
ulimit -v 4000000; cd "$(dirname "$0")"
t() { timeout 900 python3 "$@" 2>&1 | tail -4; }
for l in 0,n n,0 0,0; do t testlim.py 7 8 $l limits; done
for l in 0,0,n 0,n,0 n,0,n 0,n,n n,n,0 n,0,0; do t testlim.py 6 7 $l limits; done
for l in 0,0,0 n,n,n 0,n,0,n n,0,0,n 0,0,n,0 0,n,n,0 n,0,n,0 0,n,0,0; do t testlim.py 5 6 $l limits; done
for m in 0 1 2 3; do t testlim.py 8 9 $m limlast; done
for l in n,1 n,2; do t testlim.py 7 8 $l limlast; done
for l in 0,n,1 n,n,1 0,n,2 n,n,2; do t testlim.py 6 7 $l limlast; done
t testlim.py 5 6 n,0,n,1 limlast
t testlim.py 7 8 1,n limfirst
for m in 1 2 3; do t deep.py 0,2,4,6,8 5 7 $m limlast; done
for m in 2 3; do t deep.py 0,2,4,6,8,10,12 4 7 $m limlast; done
t deep.py 0,3,6,9 4 6 n,1 limlast; t deep.py 0,3,6,9,12 4 6 n,2 limlast; t deep.py 0,3,5,8 4 6 1,n limfirst; t deep.py 0,3,5,7,10 4 6 1,n limfirst
for l in 0,n 0,0,n 0,n,0 n,0,n 0,n,n 1 2 3 4 n,1 n,2 0,n,1 0,n,2; do t pairslim.py 14 5000 31 $l limlast; done
t pairslim.py 14 20000 32 1,n limfirst
echo "unfinished:"; t testlim.py 6 7 1,n limmid; t testlim.py 6 7 2,n limmid; t testlim.py 6 7 3,n limmid
