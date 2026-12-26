# long words; bash small2.sh > results/small2.txt
ulimit -v 4000000
for l in 1,1 1,0 0,1 0,0; do python3 pairslim.py 14 5000 41 $l limsmall; done
for l in 1,1,1 1,0,1 0,1,0; do python3 pairslim.py 12 3000 42 $l limsmall; done
python3 deep.py 0,3,6,9 4 6 1,1 limsmall; python3 deep.py 0,2,5,8 4 6 1,1 limsmall; python3 deep.py 0,3,5,8 4 6 1,1 limsmall; python3 deep.py 0,3,6,8 4 6 1,1 limsmall
python3 deep.py 0,3,6,9 4 6 1,0 limsmall; python3 deep.py 0,3,6,9 4 6 0,1 limsmall; python3 deep.py 0,2,5,8 4 6 1,0 limsmall; python3 deep.py 0,3,5,8 4 6 0,1 limsmall
echo finished
