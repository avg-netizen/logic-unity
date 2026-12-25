"""RoadWeakBaseSepK*: the modules RoadWeakBaseSepH* one step higher: M_l for M in the rule, M_Gamma for M_l in the heights."""
import re,sys
C='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBaseSep'
O=__file__.rsplit('/',1)[0]+'/RoadWeakBaseSep'
W=lambda a:r'(?<![\w`])'+a+r'(?!\w)'
def ren(s):
    # heights
    for a,b in [('Cml.Mls','Ntg.Mgs'),('Cml.Ml','Ntg.Mg'),('Cml.mo_top','Ntg.ml_top'),('con_of_ml','con_of_mg'),('con_ml_prv','con_mg_prv'),('ml_uS','mg_uS'),('mls_sg','mgs_sg'),('mlSent','mgSent'),('M_ℓ','M_Γ')]: s=s.replace(a,b)
    # rule
    for a,b in [('Swo.Mo','Cml.Ml'),('MSep.pMo','pMl'),('TMo','TMl'),('tmo_','tml_'),('sox_tmo','sox_tml'),('moSent','mlSent'),('along the system M','along the system M_ℓ'),('in the system M ','in the system M_ℓ '),('no sequence in M descends','no sequence in M_ℓ descends'),('not in M ','not in M_ℓ '),('not a member of M ','not a member of M_ℓ '),('RoadWeakBaseSepMOrd','RoadWeakBaseSepKOrd')]: s=s.replace(a,b)
    return s.replace('SepHG','SepKG').replace('SepH','SepK')
def rep(s,a,b,n=1):
    assert s.count(a)==n,(s.count(a),a); return s.replace(a,b)
def put(n,s):
    open(O+n+'.lean','w').write(s)
src=lambda n:open(C+n+'.lean').read()
# the order
m=src('MOrd'); i=m.index('open Classical in\n/-- `Mo` and `Ms`'); j=m.index('/-! ### The notations of N(M) -/')
d=m[i:j]
for a,b in [('Mo','Ml'),('Ms','Mls')]: d=re.sub(r'\b'+a+r'\b',b,d)
d=d.replace('dMos','dMls').replace('pMo','pMl').replace('sig_mo','sig_ml').replace('sig_ms','sig_mls').replace('mo_iff','ml_iff').replace('ms_iff','mls_iff').replace('is in M.','is in M_ℓ.')
d=rep(d,'t1 u = 0 ∧ t2 u = 0','t1 u = 0 ∧ ¬ cE (t2 u) ell = .gt'); d=rep(d,'pfr [PfO.app2 dST]','simp only [ell]; pfr [PfO.app2 dST, PfO.app2 dcE]')
put('KOrd','''import LogicUnity.CrossRepo.RoadWeakBaseSepOrd
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysDef

/-!
# WEAK BASE, transfinite induction along the system M_ℓ, part 1: membership in M_ℓ is given by formulas ∃x θ, θ bounded

* `pMl`: "u is in M_ℓ" (`Cml.Ml`) in the class `Pf` of `RoadWeakBasePitArr`: one formula ∃x θ, θ bounded, for all models of RCA₀, and one for the negation. Made from `MSep.pMo`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepK
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase.Sep (dcE dST)
open LogicUnity.CrossRepo.WeakBase.Cml

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
'''+d.rstrip()+'''
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepK
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepK.pMl
''')
put('KDrv',rep(ren(src('HDrv')),'pMl.ap1','pMl.ap1'))
# heights
s=src('HSum')
s=rep(s,'import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen','import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys')
s=rep(s,'open LogicUnity.CrossRepo.WeakBase.Swo (Mo sig_mo)\nopen LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls Om ell ml_mv mls_iff ml_seed mls_nil sig_mls mo_ml mo_top)','open LogicUnity.CrossRepo.WeakBase.CCC (Mo sig_mo)\nopen LogicUnity.CrossRepo.WeakBase.Ntg (Ml Mls kap mg_kap ml_mv mls_iff ml_seed mls_nil sig_mls mo_ml mo_top ml_kap)')
i=s.index('noncomputable def KK'); j=s.index('/-- **The member n of M')
s=s[:i]+'noncomputable def KK : 𝔐.N := sg kap\ntheorem vn_KK : Vn (KK : 𝔐.N) := vn_sg mg_kap\n'+s[j:]
s=rep(s,'exacts [mo_top h (mv_ne _ _ _ _), seed_mv _ _ _ _]','exacts [ml_kap h, seed_mv _ _ _ _]')
s=rep(s,'`KK`: the atom ⟨2; 0, G([]); 0⟩, above all of M (`Cml.mo_top`)','`KK`: the atom κ = ⟨2; 0, G([ℓ,0]); 0⟩ (`Ntg.kap`), above all of M_l (`Ntg.ml_kap`)')
s=s.replace('(Ml Mls kap mg_kap ml_mv mls_iff ml_seed mls_nil sig_mls mo_ml mo_top ml_kap)','(Mg Mgs @@)')
for a,b in [('mls_sg','mgs_sg'),('ml_uS','mg_uS'),('mls_nil','mgs_nil'),('mls_iff','mgs_iff'),('sig_mls','sig_mgs'),('ml_mv','mg_mv'),('ml_seed','mg_seed'),('Mls','Mgs'),('Ml','Mg'),('mo_ml','ml_mg'),('M_ℓ','M_Γ'),('Cml','Ntg')]: s=re.sub(r'(?<!\w)'+a+r'\b',b,s)
s=re.sub(r'\bMo\b','Ml',s).replace('sig_mo','sig_ml').replace('pos_mo','pos_ml').replace('WeakBase.CCC','WeakBase.Cml').replace('@@','kap mg_kap mg_mv mgs_iff mg_seed mgs_nil sig_mgs ml_mg ml_kap').replace('M_l','M_ℓ')
s=s.replace('since M is a part','since M_ℓ is a part').replace('member n of M ','member n of M_ℓ ').replace('the members of M ','the members of M_ℓ ').replace('A height above all of M.','A height above all of M_ℓ.').replace('n is not in M.','n is not in M_ℓ.')
put('KSum',s.replace('SepHG','SepKG').replace('SepH','SepK'))
for n in ['Tre','Fal','Red','GPi']: put('K'+n,ren(src('H'+n)))
put('KRed',rep(open(O+'KRed.lean').read(),'Uni.tru_mgSent','Uni.tru_mgSent',open(O+'KRed.lean').read().count('Uni.tru_mgSent')))
# the theory
s=ren(src('HGThy'))
s=rep(s,'import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen','import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen')
s=s.replace('tml_mo','tml_ml')
s=rep(s,'Uni.mlSent_nat','Std.mlSent_nat')
s=rep(s,' So also `foSent` and `swSent` (`tml_fo`).',' So also `moSent` (`tml_mo`).')
i=s.index('/-- From an equivalence that RCA₀ derives. -/'); j=s.index('end\nend LogicUnity')
s=s[:i]+'''/-- So also that no sequence in M descends. -/
theorem tml_mo : Prv TMl Uni.moSent := tml_mp Uni.ml_mo_prv tml_ml
'''+s[j:]
put('KGThy',s)
s=ren(src('HGMain')); s=s.replace('tml_mo','tml_ml')
i=s.index('* **`full_red`**'); j=s.index('\n',i)
s=s[:i]+'* `tml_not`: with it, what is needed for the separation (`RoadWeakBaseSepKEnd`).'+s[j:]
s=rep(s,'import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen\n','')
i=s.index('/-! ### The implications -/')
s=s[:i].rstrip()+'\nend LogicUnity.CrossRepo.WeakBase.Gts.SepKG\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.condTC\n#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.tml_not\n'
s=rep(s,' `tml_not`: nor a sentence from which RCA₀ derives `tcPi1`.\n* `tml_not`: with it, what is needed for the separation (`RoadWeakBaseSepKEnd`).',' **`tml_not`**: nor a sentence from which RCA₀ derives `tcPi1`. The separation is in `RoadWeakBaseSepKEnd`.')
put('KGMain',s)
put('KEnd','''import LogicUnity.CrossRepo.RoadWeakBaseSepKGMain
import LogicUnity.CrossRepo.RoadWeakBaseSepKRed
import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap

/-!
# WEAK BASE: Kruskal's theorem for the terms behind all recognized tapes is not derivable from the well-order of M_ℓ, in ACA₀ with induction for all formulas

* **`con_mg_prv`**: RCA₀ derives: if no sequence in M_Γ descends, then S with transfinite induction along the system M_ℓ has no derivation of the empty sequent.
* **`tml_mg`**: `TMl` (ACA₀, induction for all formulas, transfinite induction along M_ℓ for all formulas) derives `mlSent` and not `mgSent`.
* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `mlSent` to `mgSent`, `ntSent`, `covSent` (the covering of all recognized tapes), `fuSent`, `ktSent`. No hypothesis.
* **`full_covc`**: if RCA₀ derives `mlSent` ⟹ `covcSent`, then the same holds with `covcSent`, the covering of the canonical codes, in place of `mlSent`. **The hypothesis is not proved here.**

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepKG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **RCA₀ derives the consistency of the coded system from the well-order of M_Γ.** -/
theorem con_mg_prv : Prv RCA (Uni.mgSent ⟹ SepK.Pit.tcPi1) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (SepK.Pit.tru_tcPi1 𝔐).mpr (SepK.con_of_mg ((Uni.tru_mgSent 𝔐).mp w))
/-- **Transfinite induction along M_ℓ for all formulas gives its well-order, and not that of M_Γ.** -/
theorem tml_mg : Prv TMl Uni.mlSent ∧ ¬ Prv TMl Uni.mgSent := ⟨tml_ml, tml_not con_mg_prv⟩
/-- From all terms over c, g, h, k, f to those of `ntSent`. -/
theorem fu_nt_prv : Prv RCA (Uni.fuSent ⟹ Uni.ntSent) :=
  rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (Uni.tru_ntSent 𝔐).mpr (Uni.good_sub ((Uni.tru_fuSent 𝔐).mp w) fun _ => Ktc.nt_fu)
/-- `TMl` derives none of the sentences above `mgSent`. -/
theorem tml_none {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv TMl ψ := fun p => by
  have nt (q : Prv TMl Uni.ntSent) : False := tml_mg.2 (tml_mp Uni.nt_mg q)
  have fu (q : Prv TMl Uni.fuSent) : False := nt (tml_mp fu_nt_prv q)
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · exact tml_mg.2 p
  · exact nt p
  · exact nt (prv_iff.{0}.mpr fun 𝔐 M => (sat_iff.mp ((of_rca Uni.cov_nt_prv).sound 𝔐 M)).mp (p.sound 𝔐 M))
  · exact fu p
  · exact fu (tml_mp Uni.kt_fu_prv p)
/-- What `TMl` derives does not imply them in ACA₀ with induction for all formulas. -/
theorem not_of {φ ψ : Sentence} (a : Prv TMl φ) (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := fun p =>
  tml_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tml p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas derives none of these five implications from the well-order of M_ℓ.** -/
theorem full {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.mlSent ⟹ ψ) := not_of tml_ml hψ
/-- **The same from the covering of the canonical codes**, with the hypothesis that RCA₀ derives `mlSent` ⟹ `covcSent`. -/
theorem full_covc (k : Prv RCA (Uni.mlSent ⟹ Uni.covcSent)) {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.covcSent ⟹ ψ) :=
  not_of (tml_mp k tml_ml) hψ
end LogicUnity.CrossRepo.WeakBase.Gts.SepKG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.con_mg_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.tml_mg
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.full
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepKG.full_covc
''')
