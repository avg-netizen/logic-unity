# RoadWeakBaseTibC{Dv,Emb,Cod,Val}.lean: the calculus on codes and the false formulas for the system of RoadWeakBaseRac*
# from RoadWeakBaseRamDv, RoadWeakBaseRamEmb, RoadWeakBaseUnpTiCode (with ins_id of RoadWeakBaseRamHilDrv), RoadWeakBaseTibVal
import re,sys
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
N='LogicUnity.CrossRepo.WeakBase.'
def rd(m): return open(L+'RoadWeakBase%s.lean'%m).read()
def hdr(s,t):
    i=s.index('/-!\n'); j=s.index('-/',i)
    return s[:i]+'/-!\n'+t+'\n'+s[j:]
def com(s):
    s=s.replace('_root_.'+N+'Ram.','_root_.'+N+'Rac.Tib.')
    s=re.sub(r'(?m)^(namespace|end) '+re.escape(N)+r'Ram\b',r'\1 '+N+'Rac.Tib',s)
    s=s.replace('import LogicUnity.CrossRepo.RoadWeakBaseRamDrv','import LogicUnity.CrossRepo.RoadWeakBaseRacRed')
    s=s.replace('Vn N','Kn N').replace('below φ(1,0,0,0)','(a canonical code)')
    return re.sub(r'(?<![\w.])Ram\.','Rac.',s)
H='In every model of RCA₀, for the system S + TI along canonical codes of `RoadWeakBaseRacDrv`. Made by a script from `%s`, with the same names, in the namespace `Rac.Tib`.'
s=com(rd('RamDv')); s=hdr(s,'# WEAK BASE, the system S + TI along canonical codes: rules for its derivations\n\n'+H%'RoadWeakBaseRamDv')
open(L+'RoadWeakBaseTibCDv.lean','w').write(s)
s=com(rd('RamEmb')).replace('RoadWeakBaseRamDv','RoadWeakBaseTibCDv'); s=hdr(s,'# WEAK BASE: S is a part of S + TI along canonical codes\n\n'+H%'RoadWeakBaseRamEmb')
open(L+'RoadWeakBaseTibCEmb.lean','w').write(s)
s=com(rd('UnpTiCode')).replace('RoadWeakBaseRamEmb','RoadWeakBaseTibCEmb').replace('import LogicUnity.CrossRepo.RoadWeakBaseRamHilDrv\n','')
s=hdr(s,'# WEAK BASE: codes of formulas in the system S + TI along canonical codes\n\n'+H%'RoadWeakBaseUnpTiCode')
h=rd('RamHilDrv'); i=h.index('theorem ins_idT'); j=h.index('\n/--',h.index('theorem ins_id {v'))
i=h.rindex('\n/--',0,i) if h.rindex('\n/--',0,i)>h.rindex('\ntheorem',0,i) else i
b=com(h[i:j])
k=s.index('variable')
s=s[:s.index('namespace '+N)]+'namespace '+N+'Rac.Tib.Hil\nopen '+N[:-1]+' '+N+'Gtz '+N+'Rac RCA0\nvariable {𝔐 : Model.{u}} [RCA0 𝔐] {i j k t A F K J : 𝔐.N}\nset_option autoImplicit false\n/-- A term does not change when something is put for a set variable. -/\ntheorem ins_tm {Y : 𝔐.N} (h : Tm K t) : ins true Y j t = t := so_tm (hG := fn_insG) (lc_ins true) h\n'+b+'\nend '+N+'Rac.Tib.Hil\n\n'+s[s.index('namespace '+N):]
open(L+'RoadWeakBaseTibCCod.lean','w').write(s)
if 'Val' in sys.argv:
    s=com(rd('TibVal')).replace('RoadWeakBaseTibPath','RoadWeakBaseTibCPath').replace('RoadWeakBaseUnpTiCode','RoadWeakBaseTibCCod').replace(N+'Rac.Tib.Tib',N+'Rac.Tib')
    s=s.replace('open '+N+'Ram.Unp','open '+N+'Rac.Tib.Unp')
    s=hdr(s,'# WEAK BASE, the system S + TI along canonical codes: sets of false formulas\n\n'+H%'RoadWeakBaseTibVal')
    open(L+'RoadWeakBaseTibCVal.lean','w').write(s)
