import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseFiniteEqArith.lean').read()
b=s[s.index('/-! ### Notations -/'):s.index('def dcLtA')]
b=b[:b.rindex('/--')]
b=re.sub(r'\bAf([FO]?)\b',r'Pf\1',b); b=re.sub(r'\bafr\b','pfr',b).replace('dCodA','dCod')
b=re.sub(r'\baf(Om|Ex|Co|Re)\b',r'pf\1',b)
b=b.replace('(fun _ _ a b => a + b) (fun _ _ a b => a + b) (fun _ _ => by rdd) (fun _ _ => by rdd)','(fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))')
b=b.replace('(fun _ _ => .var 2) (fun _ _ => by rdd)','(.var 2) (.add (.add (.var 0) (.add (.var 1) .one)) (.var 2))')
b=b.replace('(fun _ _ => .add (.var 0) (.const _))','(.add (.var 0) .one)')
b=re.sub(r'\(fun _ _ => (\.var \d|\.add \(\.var 0\) \(\.var 1\))\)',r'(\1)',b)
H='''import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseFosCan
import LogicUnity.CrossRepo.RoadWeakBaseNextEpsSen
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCons

/-!
# WEAK BASE, the separation: the order of N₀ as ∃z θ with θ bounded

* `dcE`, `dcp`, `dcan`, **`dCod`**: the comparison of notations, the expression of a source, the canonical source, "U is a canonical code", in the class `Pf` of `RoadWeakBasePitArr`: in all models of RCA₀ one formula ∃z θ, θ bounded, and one for the negation. Made from `RoadWeakBaseFiniteEqArith` by a script (`port.py`).
* `pcW`, `pNFW`: the comparison of the notations of `RoadWeakBaseNextEpsNot`, and "a is a notation in normal form".
* **`Lm`**: the formula "y and x are in N₀ and y is before x", y the variable 0, x the variable 1. It has the form ∃z θ, θ bounded, and no set variable (`Lm_shape`, `ar_Lm`). **`sat_Lm`**: what it says in every model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.SepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

'''
T='''
/-! ### The notations with K -/

section
open LogicUnity.CrossRepo.WeakBase.NxE
open Classical in
def pfEe : PfF (n := 1) (k := 0) fun _ _ v _ => ee (v 0) := by unfold ee; pfr
open Classical in
def pfRr : PfF (n := 1) (k := 0) fun _ _ v _ => rr (v 0) := by unfold rr; pfr
def pfVA : PfF (n := 1) (k := 0) fun _ _ v _ => vA (v 0) := by unfold vA; exact dcp.app2 .zero (dfSrcT.app1 (.pd (.var 0)))
open Classical in
def pcAt : PfO (n := 2) (k := 0) fun _ _ v _ => cAt (v 0) (v 1) := by unfold cAt; pfr [PfO.app2 dcE, pfVA.app1]
/-- **The comparison of notations**, by its clauses. -/
def pcW : PfO (n := 2) (k := 0) fun _ _ v _ => cW (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cW a b)) (fun _ _ G a b => onum (CW (fun a b => ofnum (G a b)) a b))
    (by simp only [CW]; pfr [PfO.app2 pcAt, pfEe.app1, pfRr.app1]) (fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd [ofn_cW.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cW_def])
    (fun _ _ G G' a b h => congrArg onum (CW_congr fun x y l => by rw [h _ _ l (le_self_add.trans l.le) (le_add_self.trans l.le)])))
/-- "a is before b." -/
def pwLt : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => NxE.nLt (v 0 : 𝔐.N) (v 1) := by unfold NxE.nLt; pfr [PfO.app2 pcW]
/-- **"a is a notation in normal form."** -/
def pNFW : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => NFW (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R a => a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Cod (pd (tl a)))) ∨
      (hd a ≠ 0 ∧ a = NxE.sm (ee a) (rr a) ∧ (R (ee a) ∧ R (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ ¬ cW (ee (rr a)) (ee a) = .gt)))
    (by simp only [aA, NxE.sm, ne_eq]; pfr [PfO.app2 pcW, pfEe.app1, pfRr.app1, dCod.ap1])
    (fun _ _ => sig_nfw) (fun _ _ _ => nfw_def) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      by_cases k : hd x = 0
      · simp [k]
      · rw [h _ (ee_lt e k), h _ (rr_lt e)]
/-- "a is a notation below K." -/
def pN0 : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => N0 (v 0 : 𝔐.N) := by unfold N0 aA; pfr [pNFW.ap1, pwLt.ap2]
/-- "y and x are in N₀ and y is before x." -/
def Bef {𝔐 : Model.{0}} [RCA0 𝔐] (y x : 𝔐.N) : Prop := (N0 y ∧ N0 x) ∧ NxE.nLt y x
def pBef : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Bef (v 0 : 𝔐.N) (v 1) := by unfold Bef; pfr [pN0.ap1, pwLt.ap2]
end
/-- **The order of N₀ as a formula**: y, the variable 0, and x, the variable 1, are in N₀, and y is before x. -/
def Lm : Fml Tm 2 0 := pBef.pos.θ.ex
theorem Lm_shape : ∃ θ : Fml Tm 3 0, Bdd θ ∧ Lm = θ.ex := ⟨_, pBef.pos.b, rfl⟩
theorem ar_Lm : Gtz.Ar Lm = true := show Gtz.Ar pBef.pos.θ = true from ar_bdd pBef.pos.b rfl
/-- **What it says in every model of RCA₀.** -/
theorem sat_Lm (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Sat Lm v V ↔ Bef (v 0) (v 1) := sat_ex.trans (pBef.pos.sat 𝔐 v V).symm
end
end LogicUnity.CrossRepo.WeakBase.SepG
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.sat_Lm
'''
open('RoadWeakBaseSepGOrd.lean','w').write(H+b+T)
