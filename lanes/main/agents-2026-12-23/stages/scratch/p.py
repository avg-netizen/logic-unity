import json,sys
I=json.load(open('idx.json'))
for a in sys.argv[1:]:
    m,_,ns=a.partition(':'); ns=ns.split(',') if ns else None
    print('########',m)
    for x in I:
        if x[0]==m and (x[2] in('theorem','def','structure','abbrev','inductive') if ns else x[2]=='theorem') and (ns is None or x[3] in ns or x[3].split('.')[-1] in ns): print(f'-- {x[1]} {x[4][:200]}\n{x[5][:1300]}')
