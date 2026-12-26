# lists none ... none, then 0 and 1; bash top.sh > results/top.txt
ulimit -v 4000000
for l in n,1 n,0; do python3 testlim.py 7 8 $l limtop; done
for l in n,1,1 n,1,0 n,0,1 n,0,0 n,n,1 n,n,0 1,1,1; do python3 testlim.py 6 7 $l limtop; done
for l in n,1,1,1 n,1,0,1 n,0,1,0 n,n,1,1 n,n,1,0 n,n,0,1 n,n,n,1; do python3 testlim.py 5 6 $l limtop; done
for l in n,1 n,0 n,1,1 n,n,1 n,1,0; do python3 pairslim.py 13 3000 51 $l limtop; done
for l in n,1 n,1,1 n,1,0; do python3 deep.py 0,4,8,12 3 6 $l,0 limtop; done
python3 deep.py 0,3,6,9 4 6 n,1 limtop; python3 deep.py 0,3,5,8 4 6 n,1 limtop; python3 deep.py 0,4,8,12 4 6 n,1,1 limtop; python3 deep.py 0,3,7,11 4 6 n,1,1 limtop
python3 topsize.py 6 1,1 0,2,4,6,6; python3 topsize.py 6 1,0 0,2,4,6,4,6; python3 topsize.py 6 n,1 0,3,6,9; python3 topsize.py 6 n,0 0,3,6; python3 topsize.py 6 n,1,1 0,3,6,9,9; python3 topsize.py 6 n,1,0 0,3,6,9,6,9; python3 topsize.py 5 n,n,1 0,4,8,12
echo finished
