import LogicUnity.CrossRepo.RoadWeakBaseFosList
import LogicUnity.CrossRepo.RoadWeakBaseFinSum

/-!
# WEAK BASE: one formula for all models: notations, the comparator, the operations on sums

For each function F of `RoadWeakBaseFin{Nota,Cmp,Script}` a member `dF` of the class `DfF` (or `DfO`, for values <, ≡, >) of `RoadWeakBaseLinDfn`: one formula that defines F in every model of RCA₀.
Each recursion is given by its clause (`cl`), the fact that F is a function of the model (`fn`), and the fact that the clause uses F only at smaller codes (`loc`). The value of F is fixed by the clause, so it does not matter that F is
chosen from an existence theorem.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false

noncomputable section

/-! ### Notations -/

open Classical in
def dcO : DfO (n := 2) (k := 0) fun _ _ v _ => cO (v 0) (v 1) := by unfold cO; dfr
open Classical in
def dcN : DfO (n := 2) (k := 0) fun _ _ v _ => cN (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cN a b)) (fun _ _ G a b => onum (if a = 0 then (if b = 0 then .eq else .lt) else if b = 0 then .gt else
      sel (ofnum (G (hd a) (hd b))) .lt (sel (cO (hd (tl a)) (hd (tl b))) .lt (ofnum (G (tl (tl a)) (tl (tl b)))) .gt) .gt))
    (by dfr [DfO.app2 dcO]) (fun _ _ a b => a + b) (fun _ _ => by rdd) (fun _ _ => by odd [ofn_cN.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cN_def])
    (fun _ _ G G' a b h => by
      split_ifs with a0 b0 b0
      · rfl
      · rfl
      · rfl
      · rw [h _ _ (add_lt_add (hd_lt a0) (hd_lt b0)), h _ _ (add_lt_add ((tl_le _).trans_lt (tl_lt a0)) ((tl_le _).trans_lt (tl_lt b0)))]))

def DfF.om {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => WeakBase.om (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  .cons h (.cons (.add l .one) m)
def DfF.ex' {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.ex (F 𝔐 v V) := h.hd
def DfF.co {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.co (F 𝔐 v V) := h.tl.hd.pd
def DfF.re {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.re (F 𝔐 v V) := h.tl.tl

open Classical in
def dins : DfF (n := 3) (k := 0) fun _ _ v _ => ins (v 0) (v 1) (v 2) := by unfold ins; dfr [DfF.om, DfF.ex', DfF.co, DfF.re, DfO.app2 dcN]
open Classical in
def dad : DfF (n := 2) (k := 0) fun _ _ v _ => ad (v 0) (v 1) :=
  .rec2 (F := fun _ _ a b => ad a b) (fun _ _ G a b => if a = 0 then b else ins (ex a) (co a) (G (re a) b)) (by dfr [DfF.app3 dins, DfF.ex', DfF.co, DfF.re]) (fun _ _ a _ => a) (fun _ _ => .var 0) (fun _ _ => fn_ad)
    (fun _ _ => ad_ex.choose_spec.2) fun _ _ G G' a b h => by
      split_ifs with a0
      · rfl
      · rw [h _ _ (re_lt a0)]
open Classical in
def dmp : DfF (n := 2) (k := 0) fun _ _ v _ => mp (v 0) (v 1) := by unfold mp; dfr [DfF.om, DfF.ex', DfF.app2 dad]

/-! ### The comparator -/

open Classical in
/-- Both comparisons as one function. -/
def dcEC : DfF (n := 2) (k := 0) fun _ _ v _ => pair (onum (cE (v 0) (v 1))) (onum (cC (v 0) (v 1))) :=
  .rec2 (F := fun _ _ u v => pair (onum (cE u v)) (onum (cC u v)))
    (fun _ _ G u v => pair (onum (SE (fun a b => ofnum (fst (G a b))) (fun a b => ofnum (snd (G a b))) u v)) (onum (SC (fun a b => ofnum (fst (G a b))) (fun a b => ofnum (snd (G a b))) u v)))
    (by simp only [SE, SC, ST, S1, S2, S3]; dfr [DfO.app2 dcN]) (fun _ _ a b => a + b) (fun _ _ => by rdd) (fun _ _ => by odd [ofn_cE.app2, ofn_cC.app2])
    (fun _ _ u v => by simp only [fst_pair, snd_pair, ofnum_onum]; rw [← cE_def, ← cC_def])
    fun _ _ G G' u v h => by
      have := S_congr (E := fun a b => ofnum (fst (G a b))) (E' := fun a b => ofnum (fst (G' a b))) (C := fun a b => ofnum (snd (G a b))) (C' := fun a b => ofnum (snd (G' a b))) (u := u) (v := v)
        (fun a b l => by simp only [h a b l]) (fun a b l => by simp only [h a b l])
      rw [this.1, this.2]
open Classical in
def dcE : DfO (n := 2) (k := 0) fun _ _ v _ => cE (v 0) (v 1) := .ofF (dcEC.fst.cast fun _ _ _ _ => fst_pair _ _)
open Classical in
def dcC : DfO (n := 2) (k := 0) fun _ _ v _ => cC (v 0) (v 1) := .ofF (dcEC.snd.cast fun _ _ _ _ => snd_pair _ _)

/-! ### The operations on sums -/

open Classical in
def dST : DfO (n := 2) (k := 0) fun _ _ v _ => ST cE (v 0) (v 1) := by unfold ST; dfr [DfO.app2 dcE, DfO.app2 dcN]
open Classical in
def dson : DfF (n := 2) (k := 0) fun _ _ v _ => son (v 0) (v 1) :=
  .rec2 (F := fun _ _ x y => son x y) (fun _ _ G x y => if x = 0 then y else sel (ST cE x y) y (cons (hd x) (G (tl x) y)) (cons (hd x) (G (tl x) y))) (by dfr [DfO.app2 dST]) (fun _ _ x _ => x) (fun _ _ => .var 0) (fun _ _ => fn_son)
    (fun _ _ => son_ex.choose_spec.2) fun _ _ G G' l k h => by
    split_ifs with l0
    · rfl
    · rw [h _ _ (tl_lt l0)]
open Classical in
def dsadd : DfF (n := 2) (k := 0) fun _ _ v _ => sadd (v 0) (v 1) := by unfold sadd; dfr [DfF.app2 dson]
open Classical in
def dsmul : DfF (n := 2) (k := 0) fun _ _ v _ => smul (v 0) (v 1) := by unfold smul; dfr [DfF.app2 dad]

end
end LogicUnity.CrossRepo.WeakBase.Uni
