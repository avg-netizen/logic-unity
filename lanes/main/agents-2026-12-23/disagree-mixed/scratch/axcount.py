import re
t=re.sub(r'\n\s+',' ',open('AxL.log').read())
n=0;bad=[];none=0
for l in t.split('\n'):
    if 'depends on axioms' in l:
        n+=1; a=set(re.findall(r'\[(.*)\]',l)[0].replace(' ','').split(','))
        if not a<= {'propext','Classical.choice','Quot.sound'}: bad.append(l)
    elif 'does not depend' in l: n+=1;none+=1
    elif l.strip(): bad.append(l[:300])
print('declarations',n,'without axioms',none,'other',bad[:10])
