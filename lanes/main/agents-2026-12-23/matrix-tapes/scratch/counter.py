"""for each earlier candidate: the smallest A < B whose images are certainly in the wrong order (equal after rules 2 and 5, or f(B) reached from f(A) by calls)"""
import itertools; import maps,near,near2,rep; from tp import *
st=sorted({A for n in range(1,5) for A in standard(2,n)})
def first(f,name):
    im={A:f(A) for A in st}; best=None; n=0
    prs=sorted(((max(len(a),len(b)),len(a)+len(b),a,b) for a,b in itertools.combinations(st,2)),key=lambda x:x)
    for _,_,a,b in prs:
        if im[a] is None or im[b] is None: continue
        x,y=im[a],im[b]; n+=1
        if norm(x)[0]==norm(y)[0] or maps.member(y,x,2,400):
            print(name,':',ms(a),'<',ms(b),'but',sh(x),' >= ',sh(y)); return
    print(name,': none among',n,'pairs')
for k in('flat','lev','lab','node','dep'): first(lambda A:maps.build(A,k),k)
for o in itertools.product(('last','adr'),('last','adr'),(0,1)): first(lambda A:near.build(A,*o),str(o))
first(rep.build,'f')
