"""How many modules have to be built after corrections.py apply: python3 affected.py graph2.txt"""
import subprocess,sys
U={}
for l in open(sys.argv[1]):
    a=[x.strip() for x in l.split(' | ')]
    for x in a[2].split(): U.setdefault(x,set()).add(a[0])
s=subprocess.run(['python3','corrections.py','modules'],capture_output=True,text=True).stdout.split()
seen=set(s);t=list(s)
while t:
    for y in U.get(t.pop(),()):
        if y not in seen: seen.add(y);t.append(y)
print(len(s),'to change,',len(seen),'to build')
