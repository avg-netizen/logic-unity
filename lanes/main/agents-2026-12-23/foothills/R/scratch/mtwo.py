# m = 2: does lane B's value fall along the calls?  python3 mtwo.py
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import ladder, ladder2
from ladder import step, cmp, show
def test(w,m,k,val):
    v=val(w,m); r=[]
    for n in range(1,k+1):
        y=step(w,n,m); r.append((n,len(y),cmp(val(y,m),v)))
    return r
if __name__=="__main__":
    for name,val in (("round 6",lambda w,m: ladder.arg(ladder.forest(w),m)),("round 7",ladder2.value)):
        for w in ((0,2,4,6,8,6),(0,2,4,6,8,5),(0,2,4,6,8,7),(0,2,4,6,8,10),(0,2,4,6,8,8)):
            for m in (1,2,3):
                print(name,w,"m",m,"value",show(val(w,m))[:90],"calls (n, length, comparison with the word, -1 = falls)",test(w,m,3,val))
