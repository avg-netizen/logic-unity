"""Each old text of NOTE.md, section 8 (section 5 was checked before its texts were entered), occurs exactly once in the committed file."""
import re,subprocess
t=open('../NOTE.md').read().split('## 8.')[1]
f=None
for m in re.finditer(r'\*\*([\w/.-]+\.md)\.?\*\*|Old:\n\n> (.*)',t):
    if m[1]: f=m[1].rstrip('.')
    else: print(f,subprocess.run(['git','show','HEAD:'+f],capture_output=True,text=True,cwd='../../../../..').stdout.count(m[2]),m[2][:60])
