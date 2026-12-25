"""upper.py seed by seed, with a time limit for each seed; seeds over the limit are counted and named, not dropped silently."""
import sys, multiprocessing as mp, time
import upper as U
KIND={'random terms':(None,None),'terms of canonical codes':(U.codes,None),'terms where tails matter':(U.tails,None),'control nocut':(U.tails,'nocut'),'control nodepth':(U.tails,'nodepth')}
def job(kind,seed,q):
    src,ctl=KIND[kind]; U.CTL=ctl; q.put(U.testV(1,seed,4,src)[1::2])
def main(first,n,limit,par):
    todo=[(k,s) for k in KIND for s in range(first,first+n)]; run=[]; res={k:[] for k in KIND}; out={k:[] for k in KIND}; err={k:[] for k in KIND}
    while todo or run:
        while todo and len(run)<par:
            k,s=todo.pop(0); q=mp.Queue(); p=mp.Process(target=job,args=(k,s,q)); p.start(); run.append((k,s,q,p,time.time()))
        time.sleep(.1); rest=[]
        for k,s,q,p,t in run:
            if not p.is_alive():
                p.join()
                if p.exitcode==0: res[k].append(q.get())
                else: err[k].append(s)
            elif time.time()-t>limit: p.terminate(); p.join(); out[k].append(s)
            else: rest.append((k,s,q,p,t))
        run=rest
    for k in KIND:
        v=[sum(x) for x in zip(*res[k])] or [0]*5
        print(k+':','seeds finished',len(res[k]),'| steps',v[0],'not down',v[1],'outside M_l',v[2],'allowed',v[3],'lost',v[4],'| over the time limit',out[k],'| error',err[k],flush=True)
if __name__=='__main__': main(*map(int,sys.argv[1:5]))
