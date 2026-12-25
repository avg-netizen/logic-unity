import LogicUnity.CrossRepo.RoadWeakBaseSepOrd
import LogicUnity.CrossRepo.RoadWeakBaseCovOrdNot

/-!
# WEAK BASE, transfinite induction below K, over the system M, part 1: the order N₀(M) is given by formulas ∃x θ, θ bounded

N(M), N₀(M): the notations N, N₀ with the system M (`Mo`, `RoadWeakBaseSwapOrdNot`) in place of the canonical codes (`RoadWeakBaseCovOrdNot`).
* `pMo`, `pMn`: "u is in M", "and no smaller code in M is ≡ u".
* `pcW`, `pwLt`, `pNFW`, `pN0`, **`pLam`**: as in `RoadWeakBaseSepOrd`, made from that file.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase.Sep (dcE dST)
open LogicUnity.CrossRepo.WeakBase.Swo

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The system M -/

open Classical in
/-- `Mo` and `Ms` together, as one function with values 0, 1. -/
def dMos : PfF (n := 1) (k := 0) fun _ _ v _ => pair (if Mo (v 0) then 1 else 0) (if Ms (v 0) then 1 else 0) :=
  .rec1 (F := fun 𝔐 _ u => pair (if Mo u then 1 else 0) (if Ms u then 1 else 0))
    (fun _ _ G u => pair (if u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ (hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0)) ∧ fst (G (t1 u)) = 1 ∧ fst (G (t2 u)) = 1 ∧ snd (G (t3 u)) = 1 then 1 else 0)
      (if u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ fst (G (ato u)) = 1 ∧ snd (G (tl u)) = 1 then 1 else 0))
    (by pfr [PfO.app2 dST]) (fun _ _ x => x) (fun _ _ x => x) (.var 0) (.var 0) (fun 𝔐 _ => .pair (.ite sig_mo (.const _) (.const _)) (.ite sig_ms (.const _) (.const _)))
    (fun 𝔐 _ u => by
      have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
      simp only [fst_pair, snd_pair, key]
      exact congrArg₂ pair (if_congr mo_iff rfl rfl) (if_congr ms_iff rfl rfl))
    fun _ _ G G' u h => by
      by_cases e : u = 0
      · simp [e]
      · simp only [h _ (t1_lt e) (t1_lt e), h _ (t2_lt e) (t2_lt e), h _ (t3_lt e) (t3_lt e), h _ (ato_lt e) (ato_lt e), h _ (tl_lt e) (tl_lt e)]
/-- **"u is in M."** -/
def pMo : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Mo (v 0 : 𝔐.N) :=
  (Pf.eqF dMos.fst .one).cast fun 𝔐 _ v _ => by classical rw [fst_pair]; split_ifs with h <;> simp [h, one_ne.symm]

/-! ### The notations of N(M) -/

section
open LogicUnity.CrossRepo.WeakBase.NxE hiding CW CW_congr N0 NFW NoK cAt cAt_K cAt_T3 cAt_swap cW cW_T3 cW_at cW_atom cW_def cW_ex cW_left cW_ne cW_refl cW_right cW_swap cW_zero cW_zero_le ee_below ee_sum eq_of_cW less_nLt n0_iff n0_lin nLt nfw_K nfw_cases nfw_def nfw_ex nfw_lin nfw_sm nfw_zero nk_ex noK_aA noK_def noK_sm noK_zero ofn_cAt ofn_cW rr_below sig_n0 sig_nLt sig_nfw sig_noK
open NxE.Cvo
/-- "u is in M and no smaller code in M is ≡ u." -/
def pMn : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Mn (v 0 : 𝔐.N) := 
  pMo.and ((Pf.ball (B := fun 𝔐 _ w _ => w 0) (R := fun 𝔐 _ w x _ => Mo x → ¬ cE x (w 0) = .eq) (.var 0) (by pfr [pMo.ap1, PfO.app2 dcE])))
open Classical in
def pEe : PfF (n := 1) (k := 0) fun _ _ v _ => ee (v 0) := by unfold ee; pfr
open Classical in
def pRr : PfF (n := 1) (k := 0) fun _ _ v _ => rr (v 0) := by unfold rr; pfr
open Classical in
def pcAt : PfO (n := 2) (k := 0) fun _ _ v _ => cAt (v 0) (v 1) := by unfold cAt; pfr [PfO.app2 dcE]
/-- **The comparison of notations**, by its clauses. -/
def pcW : PfO (n := 2) (k := 0) fun _ _ v _ => cW (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cW a b)) (fun _ _ G a b => onum (CW (fun a b => ofnum (G a b)) a b))
    (by simp only [CW]; pfr [PfO.app2 pcAt, pEe.app1, pRr.app1]) (fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd [ofn_cW.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cW_def])
    (fun _ _ G G' a b h => congrArg onum (CW_congr fun x y l => by rw [h _ _ l (le_self_add.trans l.le) (le_add_self.trans l.le)])))
/-- "a is before b." -/
def pwLt : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => NxE.Cvo.nLt (v 0 : 𝔐.N) (v 1) := by unfold NxE.Cvo.nLt; pfr [PfO.app2 pcW]
/-- **"a is a notation in normal form."** -/
def pNFW : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => NFW (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R a => a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Mn (pd (tl a)))) ∨
      (hd a ≠ 0 ∧ a = NxE.sm (ee a) (rr a) ∧ (R (ee a) ∧ R (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ ¬ cW (ee (rr a)) (ee a) = .gt)))
    (by simp only [aA, NxE.sm, ne_eq]; pfr [PfO.app2 pcW, pEe.app1, pRr.app1, pMn.ap1])
    (fun _ _ => sig_nfw) (fun _ _ _ => nfw_def) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      by_cases k : hd x = 0
      · simp [k]
      · rw [h _ (ee_lt e k), h _ (rr_lt e)]
/-- "a is a notation below K." -/
def pN0 : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => N0 (v 0 : 𝔐.N) := by unfold N0 aA; pfr [pNFW.ap1, pwLt.ap2]
/-- **"y and x are notations below K and y is before x."** -/
def Lam {𝔐 : Model} [RCA0 𝔐] (y x : 𝔐.N) : Prop := N0 y ∧ N0 x ∧ NxE.Cvo.nLt y x
def pLam : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Lam (v 0 : 𝔐.N) (v 1) := by unfold Lam; pfr [pN0.ap1, pwLt.ap2]
end
end
end LogicUnity.CrossRepo.WeakBase.MSep
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.pLam
