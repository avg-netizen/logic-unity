# run3.py: the runs of the three open tapes over S(2,3,4,5) until a limit tape (rule 4), then its first entries.
from rules import *
def srt(P): return show(P)[len(show(S))+1:]
T5=[((0,1,3,5,6),2),((0,1,4,5,6),2),((2,5,6),1)]
if __name__=='__main__':
    for t in T5+[((2,3,4,5,6),2)]:
        P=S+[((2,3,4,5),1),t]; print('=== stable',stable(P)); 
        for k in range(16):
            print(k,'rule',rule(P),'stable',stable(P),'|',srt(P))
            if rule(P)==4:
                for w in (0,):
                    for m in (1,2,4):
                        a=P[-1][0][3]; Q=P[:-1]
                        for _ in range(m): n=len(Q); Q=copied(Q+[((a,n+1,n+2),1)])
                        print('   entry',m,srt(Q)[:600])
                break
            P=call(P)
