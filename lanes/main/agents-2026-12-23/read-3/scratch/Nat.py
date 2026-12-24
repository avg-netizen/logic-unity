# makes Uses.lean: imports all RoadWeakBase modules with an olean
import glob,os
B='/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean/LogicUnity/CrossRepo/'
S='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
ms=sorted(os.path.basename(p)[:-6] for p in glob.glob(B+'RoadWeakBase*.olean') if os.path.exists(S+os.path.basename(p)[:-6]+'.lean'))
all_=sorted(os.path.basename(p)[:-5] for p in glob.glob(S+'RoadWeakBase*.lean'))
print('without olean:',[m for m in all_ if m not in ms])
body=open('uses_body.txt').read()
open('Uses.lean','w').write(''.join('import LogicUnity.CrossRepo.%s\n'%m for m in ms)+'import LogicUnity.CrossRepo.RoadCrossRootLeastFour\n'+body)
