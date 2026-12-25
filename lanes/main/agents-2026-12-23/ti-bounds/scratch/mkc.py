# RoadWeakBaseTibC{Code,Tree}.lean from RoadWeakBaseTib{Code,Tree}.lean: S + TI along canonical codes (RoadWeakBaseRac*)
import re,sys
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
for m in sys.argv[1:]:
    s=open(L+'RoadWeakBaseTib%s.lean'%m).read()
    s=s.replace('RoadWeakBaseTib','RoadWeakBaseTibC').replace('RoadWeakBaseRam','RoadWeakBaseRac').replace('WeakBase.Ram','WeakBase.Rac').replace('Ram.','Rac.')
    s=s.replace('Vn n','Kn n').replace('Vn N','Kn N').replace('sig_vn','sig_kn')
    s=s.replace('the system S + TI','the system S + TI along canonical codes').replace('below φ(1,0,0,0)','(canonical codes)')
    if m=='Code':
        i=s.index('/-!\n'); j=s.index('-/',i)
        s=s[:i]+'/-!\n# WEAK BASE, the system S + TI along canonical codes: sizes of codes, in every model of RCA₀\n\n`RoadWeakBaseTibCode` for the system of `RoadWeakBaseRacDrv`, with the same names, in the namespace `Rac.Tib`.\n'+s[j:]
    open(L+'RoadWeakBaseTibC%s.lean'%m,'w').write(s)
