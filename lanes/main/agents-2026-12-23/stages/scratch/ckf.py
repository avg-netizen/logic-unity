import sys,re,subprocess
n=sys.argv[1]; s=sys.argv[2] if len(sys.argv)>2 else None
if s: subprocess.run(['python3','gen.py',s+'.txt',n])
subprocess.run(['bash','checkfull.sh',n,'400'],stdout=subprocess.DEVNULL)
t=open(n+'.log').read(); L=open(n+'.lean').read().split('\n')
M=re.split(r'(?=^/home/other[^\n]*?\.lean:\d+:\d+: )',t,flags=re.M)
e=[m for m in M if re.match(r'^/home[^\n]*: error',m)]
print(len(e),'errors; W',len(re.findall(r'\bW \S+',t)))
for m in e[:int(sys.argv[3]) if len(sys.argv)>3 else 14]:
    m=re.sub(r'^/home\S*/','',m); k=int(re.search(r':(\d+):',m).group(1)); 
    nm=next((L[i] for i in range(k-1,-1,-1) if re.match(r'(theorem|noncomputable def) ',L[i])),'')[:60]
    print('*',nm,'|',m[:420].strip())
if s: subprocess.run(['python3','gen.py',s+'.txt',n,'-w'])
