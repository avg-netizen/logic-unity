# all tests of the eighth climb; bash small.sh > results/small.txt
ulimit -v 4000000
for l in 1,1 1,0 0,1 0,0; do python3 testlim.py 7 8 $l limsmall; done
for l in 1 0; do python3 testlim.py 8 9 $l limsmall; done
for l in 1,1,1 0,1,1 1,0,1 1,1,0 0,0,1 0,1,0 1,0,0 0,0,0; do python3 testlim.py 6 7 $l limsmall; done
for l in 1,1,1,1 1,0,1,0 0,1,0,1 1,0,0,1 0,1,1,0; do python3 testlim.py 5 6 $l limsmall; done
for l in 1 1,1 1,0 0,1 0,0 1,1,1 1,1,0 1,0,1 0,1,1 1,0,0 0,1,0 0,0,1 0,0,0; do python3 smallonto.py $l 9; done
for l in 1 1,1 1,0 0,1 0,0; do python3 smallgreedy.py $l 8; done
for l in 1,1,1 1,1,0 1,0,1 0,1,1; do python3 smallgreedy.py $l 6; done
echo finished
