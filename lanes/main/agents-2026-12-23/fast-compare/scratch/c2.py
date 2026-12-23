import re
r=[];cur=None
for l in open('batch.out'):
    if l.startswith('=='):r.append('?')
    elif l.startswith('rank:'):r[-1]=l[5:].strip().replace('   (below e_0)','')
    elif 'name of' in l:r[-1]='NAME '+l.strip()
K=[l.split(';')[0].strip() for l in open('batch.key')]
for i in range(0,len(r),3):print(K[i],'|',r[i],'|',r[i+1],'|',r[i+2])
