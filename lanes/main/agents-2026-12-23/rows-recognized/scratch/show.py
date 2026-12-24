import sys,star
for k in map(int,sys.argv[2:]):
    q=eval(open(sys.argv[1]).read().split('\n')[k].split(' ',1)[1],{'s':'s'});print(k,q,star.comp(q,0))
    o,_,_=star.star(star.rows(0,q));d=[]
    for i,p,l,_ in o:
        d.append(0 if p<0 else d[p]+1)
        if l in('ANk','ANkc','Nc') or d[-1]>1 and l=='N': print('   ',i,' '*2*d[-1],l)
