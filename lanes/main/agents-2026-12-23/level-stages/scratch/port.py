import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitLit'
def rd(m): return open(L+m+'.lean').read()
def cut(t,a,b):
    i=t.index(a); j=t.index(b,i); return t[i:j]
def conv(t,N):
    t=re.sub(r"variable \{θ : Cardinal\.\{u\}\} \(r : θ\.IsRegular\) \(h : ℵ₀ < θ\) \(small : \(inner \S+ m\)\.size < θ\)\n",'variable {I : Type u} [LinearOrder I]\n',t)
    t=re.sub(r"variable \{θ : Cardinal\.\{u\}\} \(r : θ\.IsRegular\) \(h : ℵ₀ < θ\) \(small : \(inner \(hE\.limC \(pos_type c\)\) m\)\.size < θ\)\n",'variable {I : Type u} [LinearOrder I]\n',t)
    t=t.replace("include r h small in\n","").replace("include r h small g","include g").replace("include h small in\n","").replace("include hV r h small in","include hV in")
    t=t.replace(" r h small","").replace("(Stage θ)","I").replace("Stage θ","I").replace("cls (clubs θ)","cls (stN hδ m I)").replace("(clubs θ)","(stN hδ m I)").replace("clubs θ","stN hδ m I").replace("(θ := θ)","(I := I)")
    t=t.replace(" m θ "," m I ")
    t=re.sub(r'\(g\.star (hδ|\(hE\.limC \(pos_type c\)\)) m\)',r'(star \1 m (I := I) g)',t).replace('theorem Rdy.star','theorem star')
    t=re.sub(r'\b(jc|jc_lt|jc_nm|at_jc|exists_jc|closed_jc|limC_jc) (hδ|\(hE\.limC \(pos_type c\)\)) m _',r'\1 \2 m I',t).replace('move_jc hδ m uni','move_jc hδ m (I := I) uni')
    if N: t=t.replace("stN hδ m I",N)
    return t
los=rd('Los'); lon=rd('Long'); bi=rd('Bin'); kap=rd('Kap'); st=rd('Set')
a=cut(los,"include r h small in\n/-- **The theorem of Łoś between levels.**","/-! ### Constants -/")
b=cut(los,"include r h small in\n/-- **Closed places stay closed.**","/-- A limit of closed ordinals is closed. -/")
c=cut(los,"include r h small in\n/-- **The length of the iterate is a closed limit","/-- Statement about constants")
d=cut(los,"/-- Statement about constants","end Move").replace(" (r : θ.IsRegular) (h : ℵ₀ < θ)\n    (small : (inner hδ m).size < θ)","")
e=cut(bi,"include r h small in\n/-- Limits of closed ordinals stay so. -/","/-- The element d of A in the iterate, as an ordinal. -/")
f=cut(bi,"/-- The element d of A in the iterate, as an ordinal. -/","variable {t d o : A}").replace("(θ : Cardinal.{u}) [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))]","(I : Type u) [LinearOrder I] [WellFoundedLT ((innerShort hδ m).Iter I)]")
g=cut(bi,"variable {t d o : A}","end Move")
h=cut(kap,"/-- **Inclusion.** -/","end Move")
i=cut(lon,"/-- **The length of the iterate of an ample δ is ample.** -/","/-- **The sets of the iterate are")
head=open('head.txt').read()
out=head+conv(a+b+c+d+e+f+g+h,'')+"end Move\n\nsection Iterate\nvariable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}\nvariable (hA : Ample (typeLT A)) (m : IsMeasure c U)\nvariable {I : Type u} [LinearOrder I] [WellFoundedLT ((innerShort (hA.limC (pos_type c)) m).Iter I)]\n\n"+conv(i,'')+"end Iterate\nend Stg\nend LogicUnity.CrossRepo.MainCoitPart\n"
open('MainCoitStageMove.lean','w').write(out)
dd=cut(st,"section Den","include hV r h small in\n/-- **The predicate V becomes")
dd=dd.replace("cls (clubs θ)","cls (stN (hE.limC (pos_type c)) m I)").replace("nam (clubs θ)","nam (stN (hE.limC (pos_type c)) m I)")
dd=re.sub(r"/-- Membership or equality, of any two sets\. -/\ndef Bn.*?\n\n","",dd,flags=re.S)
open('den.txt','w').write(conv(dd,''))
