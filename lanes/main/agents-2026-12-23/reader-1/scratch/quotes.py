"""Each old text of NOTE.md, section 16 (the earlier ones were checked before their texts were entered), occurs exactly once in the committed file (table rows: after the daggers are deleted)."""
import re,subprocess
t=open('../NOTE.md').read().split('\n## 16.')[1]
f=None
for m in re.finditer(r'\*\*([\w/.-]+\.md)\.?\*\*|Old:\n\n> (.*)',t):
    if m[1]: f=m[1].rstrip('.')
    else: print(f,subprocess.run(['git','show','HEAD:'+f],capture_output=True,text=True,cwd='../../../../..').stdout.replace(' †','' if m[2][:8]=='| yes, `' else ' †').count(m[2]),m[2][:60])
