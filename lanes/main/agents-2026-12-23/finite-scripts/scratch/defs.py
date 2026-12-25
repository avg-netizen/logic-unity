import re,sys
for f in sys.argv[1:]:
    s=open(f).read().split('\n'); print('=====',f); i=0
    while i<len(s):
        if re.match(r'^(@\[[^\]]*\] )?(noncomputable |private )?(def|structure|class|abbrev|inductive|instance|macro|variable|elab|syntax)\b',s[i]):
            j=i-1; c=[]
            if j>=0 and s[j].endswith('-/') and not s[j].startswith('/-!'):
                while j>=0 and not s[j].startswith('/--'): c.append(s[j]); j-=1
                c.append(s[j]); print(' '.join(reversed(c))[:300])
            print(i+1,s[i][:420]); i+=1
            while i<len(s) and s[i].startswith(' '): print('   ',s[i][:420]); i+=1
        else: i+=1
