import re,glob,subprocess
t=open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md').read()
c={x for b in re.findall(r'\[([^\]]*`[^\]]*)\]',t) for x in re.findall(r'`([^`]+)`',b)}
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
src=''.join(open(f).read() for f in glob.glob(L+'RoadCrossRoot*.lean'))
d=set(re.findall(r'(?:theorem|def|inductive|structure|abbrev)\s+([^\s:({\[]+)',src)); last={x.split('.')[-1] for x in d}
miss=[x for x in sorted(c) if x.split('.')[-1] not in last]
plain=set()
for f in glob.glob(L+'RoadCrossRootPlain*.lean'): plain|={x for x in re.findall(r'(?:theorem|def|inductive|structure|abbrev)\s+([^\s:({\[]+)',open(f).read())}
print(len(c),'cited; not in RoadCrossRoot*:',miss); print('Plain missing',[x for x in c if x.startswith('Plain.') and x[6:] not in plain])
