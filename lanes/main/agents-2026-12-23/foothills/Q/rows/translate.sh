# bash translate.sh > results/translate.txt
ulimit -v 4000000
for l in 1 0; do python3 translate.py 7 $l; done
for l in 1,1 1,0 0,1 0,0 n,1 n,0 1,1,1 0,1,1 1,0,1 1,1,0 0,0,1 0,1,0 1,0,0 0,0,0 n,1,1 n,1,0 n,0,1 n,0,0 n,n,1 n,n,0; do python3 translate.py 6 $l; done
for l in 1,1,1,1 1,0,1,0 n,1,0,1 n,n,1,0 n,n,n,1; do python3 translate.py 5 $l; done
for l in 1 1,1 1,0 0,1 n,1 n,1,0 1,1,1 n,n,1; do python3 translate.py random 10 2000 61 $l; done
echo finished
