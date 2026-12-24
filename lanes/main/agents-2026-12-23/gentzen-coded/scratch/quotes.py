# checks that each old text of NOTE.md, section 8, occurs exactly once in its file
import re,os
os.chdir(os.path.dirname(os.path.abspath(__file__))); root='../../../../../'
t=open('../NOTE.md').read().split('## 8. Suggested text')[1]
for f,old in re.findall(r"\*\*([\w/.-]+\.md)\*\*[^\n]*Old:\n\n> ([^\n]*)\n",t):
    print(f, open(root+f).read().count(old))
