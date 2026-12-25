import os,re
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'; O=os.path.dirname(os.path.abspath(__file__))+'/'
n=open(R+'RoadWeakBaseCovUpName.lean').read()
i=n.index('theorem mls_cons'); j=n.index('theorem ml_F'); m=n[i:j]
m=m.replace('Cml.mls','mgs').replace('Cml.ml','mg').replace('Cml.Mls','Mgs').replace('Cml.Ml','Mg').replace('mls_','mgs_').replace('ml_','mg_').replace('mgs_cons','mgs_co').replace('Cml.sig_mls','sig_mgs')
s='''import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndVal

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the values and Γ

For `nt-order/PROOF.md`, section 4: what `RoadWeakBaseCovUpEndVal` does for ℓ and M_ℓ, here for Γ and M_Γ. In every model of RCA₀.
* `gam_low`: Γ is below each expression of a stage above 0. `qm_gam`, `qp_gam`: G([l]) and G([l, seed]) are below Γ if l is.
* `mgs_I`: one more atom in a sum. `mg_V0`, `mg_V1`, `mg_V2`: the values of the kinds 0, 1, 2 are in M_Γ. `mg_qm`, `mg_qp`: so are G([l]) and G([l, seed]).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d l n p q r s u x : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob hiding V A V_def V_ne fn_V
open Cup (F I bd_I F_pos)
open Cue (V0 V1 V2 qm qp less mem_lt)
open Ntg

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Γ is below each expression of a stage above 0**, so below the values of the kinds 1 and 2. -/
theorem gam_low (h : 0 < hd u) : cE (gam : 𝔐.N) u = .lt := by
  have u0 : u ≠ 0 := by rintro rfl; rw [show hd (0 : 𝔐.N) = 0 from le_antisymm (hd_le _) _root_.zero_le] at h; exact lt_irrefl _ h
  exact less u0 h (less u0 h (cE_seed u0) (cE_seed u0) (bd_nil _)) (cE_seed u0) (bd_nil _)
theorem vf_gam : Cue.Vf (gam : 𝔐.N) := ⟨gam_ne, .inr ⟨hd_gam, by rw [t1_gam]; exact mv_ne _ _ _ _⟩⟩
theorem qm_gam (h : cE l gam = .lt) : cE (qm l) gam = .lt := (mem_lt vf_gam).mpr (bd_I.mpr ⟨h, bd_nil _⟩)
theorem qp_gam (h : cE l gam = .lt) : cE (qp l) gam = .lt := (mem_lt vf_gam).mpr (bd_I.mpr ⟨h, bd_I.mpr ⟨cE_seed gam_ne, bd_nil _⟩⟩)

/-! ### The values are in M_Γ -/

'''+m+'''theorem mg_gE (h : Mgs s) : Mg (gE s) := mg_mv.mpr ⟨.inl rfl, mg_seed, mg_seed, h⟩
theorem mg_V0 (h : Mgs a) (k : Mgs b) (m : Mgs r) : Mg (V0 a b r) := mg_mv.mpr ⟨.inl rfl, mg_gE h, mg_gE k, m⟩
theorem mg_V1 (k : Mgs b) (m : Mgs r) : Mg (V1 b r) := mg_mv.mpr ⟨.inr (.inl ⟨rfl, rfl⟩), mg_seed, mg_gE k, m⟩
theorem mg_V2 (h : Mg q) (k : cE q gam ≠ .gt) (m : Mgs r) : Mg (V2 q r) := mg_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, k⟩), mg_seed, h, m⟩
theorem mg_qm (h : Mg l) : Mg (qm l) := mg_gE (mgs_I h mgs_nil)
theorem mg_qp (h : Mg l) : Mg (qp l) := mg_gE (mgs_I h (mgs_I mg_seed mgs_nil))

end LogicUnity.CrossRepo.WeakBase.Gup
'''
open(O+'RoadWeakBaseGamUpVal.lean','w').write(s)
# End
e=open(R+'RoadWeakBaseCovUpEnd.lean').read()
def r(a,b,n=1):
    global e
    assert e.count(a)==n,(e.count(a),a[:80]); e=e.replace(a,b)
i=e.index('namespace LogicUnity.CrossRepo.WeakBase.Cue')
e='''import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the end, from an abstract system of names

After `nt-order/PROOF.md`, section 4, "End", and section 5. In every model of RCA₀. Made from `RoadWeakBaseCovUpEnd`.
* **`UpSys 𝔐`**: what the hand proof has to supply. Names, "t is in the set W" (`In t W`), the start W₀, the quotient W/t (`quo t W`), the good names `Nm` with values `val W` in M_Γ; that nothing is lost (`mem_quo`), and Lemma 5 (`first`, `down`). W₀ itself need not be good: only the quotients W₀/t are.
* **`good_of_sys`**: if there is such a system and no sequence in M_Γ descends, then each sequence of terms of `ntSent` has a good pair.
* **`mg_nt_of_sys`, `nt_iff_mg_of_sys`**: if each model of RCA₀ has such a system, then RCA₀ derives `mgSent ⟹ ntSent`, and so `ntSent ⟺ mgSent`.

**The existence of a system is not proved here**; the theorems have it as a hypothesis.
-/

'''+e[i:]
r('namespace LogicUnity.CrossRepo.WeakBase.Cue','namespace LogicUnity.CrossRepo.WeakBase.Gup')
r('open Cml (Ml)','open Ntg (Mg)')
i=e.index('/-- **A system of names'); j=e.index('  /-- the good names -/')
e=e[:i]+'''/-- **A system of names for the terms of `ntSent`, with values in M_Γ.** -/
structure UpSys (𝔐 : Model.{0}) [RCA0 𝔐] where
'''+e[j:]
r('val_ml : ∀ W, Nm W → Ml (val W)','val_mg : ∀ W, Nm W → Mg (val W)')
r('/-- Lemma 5 -/','/-- nothing is lost in a quotient -/'); r('/-- Lemma 6 at the start -/','/-- Lemma 5 at the start -/'); r('/-- Lemma 6 -/','/-- Lemma 5 -/')
r('in_W0 : ∀ t, T t →','in_W0 : ∀ t, Nt t →'); r('W = W0 ∨ Nm W → T s → T t →','W = W0 ∨ Nm W → Nt s → Nt t →'); r('¬ le t s','¬ Emb t s')
r('first : ∀ t, T t → t ≠ c','first : ∀ t, Nt t → t ≠ cc'); r('down : ∀ t W, T t → t ≠ c','down : ∀ t W, Nt t → t ≠ cc')
r('end LogicUnity.CrossRepo.WeakBase.Cue','end LogicUnity.CrossRepo.WeakBase.Gup')
i=e.index('/-- **With a system of names'); j=e.index('end LogicUnity.CrossRepo.WeakBase.Gup')
e=e[:i]+'''end LogicUnity.CrossRepo.WeakBase.Gup

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc RCA0
set_option autoImplicit false
/-- **If each model of RCA₀ has a system of names, then RCA₀ derives: if no sequence in M_Γ descends, then Kruskal's theorem holds for the terms of `ntSent`.** -/
theorem mg_nt_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Nonempty (Gup.UpSys 𝔐)) : Prv RCA (mgSent ⟹ ntSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  obtain ⟨s⟩ := S 𝔐
  exact sat_imp.mpr fun c => (tru_ntSent 𝔐).mpr (Gup.good_of_sys s ((tru_mgSent 𝔐).mp c))
/-- With `nt_mg`: both directions. -/
theorem nt_iff_mg_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Nonempty (Gup.UpSys 𝔐)) : Prv RCA (ntSent ⟺ mgSent) := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_iff.mpr ⟨sat_imp.mp (prv_iff.{0}.mp nt_mg 𝔐 M), sat_imp.mp (prv_iff.{0}.mp (mg_nt_of_sys S) 𝔐 M)⟩
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_iff_mg_of_sys
'''
e=e.replace('Ml (f.val n)','Mg (f.val n)').replace('M_ℓ','M_Γ')
r('GoodPairs {t : 𝔐.N | S.T t} S.le','GoodPairs {t : 𝔐.N | Nt t} Emb')
r('∀ n, S.T (g.val n)','∀ n, Nt (g.val n)'); r('¬ S.le (g','¬ Emb (g'); r('≠ S.c := fun','≠ cc := fun'); r('exact S.c_le _ (dom _))','exact c_emb sig_all sig_lab (dom _))'); r('S.val_ml','S.val_mg')
open(O+'RoadWeakBaseGamUpEnd.lean','w').write(e)
