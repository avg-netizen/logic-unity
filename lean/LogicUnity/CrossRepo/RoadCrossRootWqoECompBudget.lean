import LogicUnity.CrossRepo.RoadCrossRootWqoEOrd
import LogicUnity.CrossRepo.RoadWeakBaseOrdACov
/-!
# CROSS-ROOT: one budget for each tape, and the answers of `covE` and `covA`

`covEF_halts` says only that the test with one common budget has an answer from some budget on. The answer need not be that of `covE`, for the reader can find another term with a larger budget.

* **`budget_mattersE`**: two tapes where `covE` says yes and `covEF k` says no for all k from 3 on.
* `low`: the first answer of a search with a budget; it does not change when the budget grows (`low_stable`).
* **`covEL_eq`**: the test `covEL`, which searches each tape separately and takes the first term, gives the answer of `covE` for all large budgets, and `covEL_only`: on `OrdE` it gives no other answer for any budget.
  So one relation is a well-quasi-order, monotone for the rank, and given by a test.
* `covAL_eq`, `covAL_only`: the same for the relation `covA` of `GeminiCrossRootRowOrderMonotone` (there the test `covAF` has the same defect: `RoadWeakBaseOrdACov.fuel_matters`, whose tapes are used here).
* `treeE_early`, **`covE_iff_covA`**: if the reader of `covE` finds nothing before the reader of `covA`, the term is one leaf, the tree of `covA`; for two such tapes both relations agree. `covE_cone`: this is so on the chain cones.
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoE
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide (OrdA valWF)
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone (ATree parseA parseALeaf parseA_sound parseA_complete treeA covA)
open OutsideFour (OrdE)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide (selfT_outW)
open LogicUnity.CrossRepo.RoadWeakBaseOrdACov (sd sd_rec sd_cone sd_rank rec_in parse_rec parse_cone tree_cone covA_cone)
open Alexander313.Carlson (coreBound)

/-! ## The first answer -/

/-- The first answer among the budgets below `k`. -/
def low {α : Type} (p : ℕ → Option α) (k : ℕ) : Option α := firstSome p k
theorem low_none {α : Type} {p : ℕ → Option α} : ∀ {k : ℕ}, (∀ i, i < k → p i = none) → low p k = none
  | 0, _ => rfl
  | k+1, h => by
    have a := low_none (p:=p) (k:=k) fun i l => h i (by omega)
    unfold low at a ⊢
    rw [firstSome,a,h k (by omega)]; rfl
theorem low_eq {α : Type} {p : ℕ → Option α} {n : ℕ} {a : α} (h : p n = some a) (m : ∀ i, i < n → p i = none) : ∀ {k : ℕ}, n < k → low p k = some a
  | k+1, l => by
    unfold low
    rw [firstSome]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · have := low_eq h m l
      unfold low at this
      rw [this]; rfl
    · have := low_none m
      unfold low at this
      rw [this,h]; rfl
theorem low_stable {α : Type} {p : ℕ → Option α} {k : ℕ} {a : α} (h : low p k = some a) {l : ℕ} (e : k ≤ l) : low p l = some a := by
  induction l, e using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    unfold low at ih ⊢
    rw [firstSome,ih]; rfl

/-! ## The test for `covE` -/

/-- The first term of a tape among the budgets below `k`. -/
def prsL (k : ℕ) (P : Pat) : Option Tr := low (fun i => prsE i P) k
theorem prsL_eq {P : Pat} (p : OrdE P) : ∃ N, ∀ k, N ≤ k → prsL k P = some (treeE P p) := by
  refine ⟨Nat.find (prsE_ex p)+1,fun k l => low_eq (n:=Nat.find (prsE_ex p)) (Option.some_get _).symm (fun i h => ?_) (by omega)⟩
  simpa using Nat.find_min (prsE_ex p) h
theorem prsL_only {P : Pat} (p : OrdE P) {k : ℕ} {t : Tr} (h : prsL k P = some t) : t = treeE P p := by
  obtain ⟨N,a⟩ := prsL_eq p
  have := low_stable h (le_max_left k N)
  exact Option.some.inj (this.symm.trans (a _ (le_max_right _ _)))
/-- The test: each tape by itself, the first term found. -/
def covEL (k : ℕ) (P Q : Pat) : Option Bool := (prsL k P).bind fun s => (prsL k Q).map fun t => tl Lf.le s t
/-- **From some budget on the test gives the answer of `covE`.** -/
theorem covEL_eq {P Q : Pat} (p : OrdE P) (q : OrdE Q) : ∃ N, ∀ k, N ≤ k → covEL k P Q = some (covE P Q p q) := by
  obtain ⟨N,a⟩ := prsL_eq p
  obtain ⟨M,b⟩ := prsL_eq q
  exact ⟨max N M,fun k l => by unfold covEL; rw [a k (by omega),b k (by omega)]; rfl⟩
/-- On `OrdE` there is no other answer, whatever the budget. -/
theorem covEL_only {P Q : Pat} (p : OrdE P) (q : OrdE Q) {k : ℕ} {b : Bool} (h : covEL k P Q = some b) : b = covE P Q p q := by
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [prsL_only p hs,prsL_only q ht]; rfl

/-! ## The test for `covA` -/

theorem parseA_ex {P : Pat} (p : OrdA P) : ∃ k, (parseA k P).isSome = true := let ⟨N,a⟩ := parseA_complete p; ⟨N,a N le_rfl⟩
/-- `treeA` is the tree at the least budget. -/
theorem treeA_at {P : Pat} (p : OrdA P) : parseA (Nat.find (parseA_ex p)) P = some (treeA P p) := (Option.some_get _).symm
theorem treeA_low {P : Pat} (p : OrdA P) {i : ℕ} (h : i < Nat.find (parseA_ex p)) : parseA i P = none := by simpa using Nat.find_min (parseA_ex p) h
def parL (k : ℕ) (P : Pat) : Option ATree := low (fun i => parseA i P) k
theorem parL_eq {P : Pat} (p : OrdA P) : ∃ N, ∀ k, N ≤ k → parL k P = some (treeA P p) :=
  ⟨Nat.find (parseA_ex p)+1,fun _ l => low_eq (treeA_at p) (fun _ h => treeA_low p h) (by omega)⟩
theorem parL_only {P : Pat} (p : OrdA P) {k : ℕ} {t : ATree} (h : parL k P = some t) : t = treeA P p := by
  obtain ⟨N,a⟩ := parL_eq p
  have := low_stable h (le_max_left k N)
  exact Option.some.inj (this.symm.trans (a _ (le_max_right _ _)))
def covAL (k : ℕ) (P Q : Pat) : Option Bool := (parL k P).bind fun s => (parL k Q).map fun t => ATree.le s t
/-- **From some budget on the test `covAL` gives the answer of `covA`.** -/
theorem covAL_eq {P Q : Pat} (p : OrdA P) (q : OrdA Q) : ∃ N, ∀ k, N ≤ k → covAL k P Q = some (covA P Q p q) := by
  obtain ⟨N,a⟩ := parL_eq p
  obtain ⟨M,b⟩ := parL_eq q
  exact ⟨max N M,fun k l => by unfold covAL; rw [a k (by omega),b k (by omega)]; rfl⟩
theorem covAL_only {P Q : Pat} (p : OrdA P) (q : OrdA Q) {k : ℕ} {b : Bool} (h : covAL k P Q = some b) : b = covA P Q p q := by
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [parL_only p hs,parL_only q ht]; rfl

/-! ## Where both read the same -/

theorem rdA_of {k : ℕ} {P : Pat} {t : ATree} (h : parseA k P = some t) : ∃ a, rdA k P = some a ∧ a.1 = t := by
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp (rdA_done (by rw [h]; rfl : (parseA k P).isSome = true))
  exact ⟨a,e,Option.some.inj ((rdA_some e).symm.trans h)⟩
/-- One budget more, and the reader of `covE` has the tree of the reader of `covA` as one leaf. -/
theorem prsE_of {k : ℕ} {P : Pat} {t : ATree} (h : parseA k P = some t) : ∃ a, prsE (k+1) P = some (.leaf a) ∧ a.1 = t := by
  obtain ⟨a,e,g⟩ := rdA_of h
  refine ⟨a,?_,g⟩
  rw [prsE,if_pos (valid_iff_syntax.mp (rdA_rank e).1),e]; rfl
theorem ordA_ordE {P : Pat} (p : OrdA P) : OrdE P := by
  induction p with
  | mixed r => exact .mixed r
  | path r => exact .path r
  | pure v q => exact .pure v q
  | block p => exact .block p
  | extra v k => rcases k with k|⟨U,e,h⟩
                 · exact .extra v (.inl k)
                 · exact .extra v (.inr ⟨U,e,.leaf h⟩)
  | add _ _ s d i j => exact .add i j s d
  | times _ s d l i => exact .times i s d l
  | back _ v w i => exact .back i v w
/-- **If nothing is read before, the term of the tape is one leaf, the tree of `covA`.** -/
theorem treeE_early {P : Pat} (p : OrdA P) (h : ∀ i, i ≤ Nat.find (parseA_ex p) → prsE i P = none) : ∃ a, treeE P (ordA_ordE p) = .leaf a ∧ a.1 = treeA P p := by
  obtain ⟨a,e,g⟩ := prsE_of (treeA_at p)
  obtain ⟨N,l⟩ := prsL_eq (ordA_ordE p)
  have := low_eq (p:=fun i => prsE i P) e (fun i j => h i (by omega)) (k:=max N (Nat.find (parseA_ex p)+2)) (by omega)
  exact ⟨a,Option.some.inj ((l _ (le_max_left _ _)).symm.trans this),g⟩
/-- **For two such tapes `covE` and `covA` are the same.** -/
theorem covE_iff_covA {P Q : Pat} (p : OrdA P) (q : OrdA Q) (h : ∀ i, i ≤ Nat.find (parseA_ex p) → prsE i P = none) (k : ∀ i, i ≤ Nat.find (parseA_ex q) → prsE i Q = none) :
    covE P Q (ordA_ordE p) (ordA_ordE q) = covA P Q p q := by
  obtain ⟨a,e,g⟩ := treeE_early p h
  obtain ⟨b,f,g'⟩ := treeE_early q k
  unfold covE covA
  rw [e,f,← g,← g']
  simp [tl,Lf.le]
theorem prsE_one (P : Pat) : prsE 1 P = none := by
  have o : overE (rd 0).1 P = none := by unfold overE; split <;> rfl
  have w : omegaE (prsE 0) P = none := by unfold omegaE; dsimp only; split <;> rfl
  have s : firstSome (sumE (prsE 0) P) P.length = none := low_none (p:=sumE (prsE 0) P) fun i _ => by unfold sumE; dsimp only; split <;> rfl
  have b : backE (prsE 0) P = none := by unfold backE; cases LogicUnity.CrossRepo.RoadCrossRoot.Compose.childOf P <;> rfl
  have r : rdA 0 P = none := by
    cases h : rdA 0 P with
    | none => rfl
    | some a => have := rdA_some h; cases this
  rw [prsE,o,w,s,b,r]
  split <;> rfl
theorem cone_early {P : Pat} (c : InCh P) (p : OrdA P) : ∀ i, i ≤ Nat.find (parseA_ex p) → prsE i P = none := by
  have a : parseA 1 P = some (.leaf (.cone P)) := by
    have e : parseALeaf 0 P = some (.leaf (.cone P)) := by
      unfold parseALeaf
      rw [show valWF 0 P = none from rfl,if_pos (pathK.mpr c)]; rfl
    unfold parseA
    rw [if_pos (valid_iff_syntax.mp p.valid),e]; rfl
  have := Nat.find_min' (parseA_ex p) (by rw [a]; rfl)
  intro i l
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · exact prsE_one P
/-- On the chain cones `covE` is the linear order of the calls, as `covA`. -/
theorem covE_cone {P Q : Pat} (cP : InCh P) (cQ : InCh Q) (p : OrdA P) (q : OrdA Q) : covE P Q (ordA_ordE p) (ordA_ordE q) = true ↔ ¬ Dl Q P := by
  rw [covE_iff_covA p q (cone_early cP p) (cone_early cQ q)]
  exact covA_cone cP cQ p q

/-! ## The common budget gives another answer -/

/-- **The answer of `covEF` is not that of `covE`**: for these two tapes `covE` says yes and `covEF k` says no for all k from 3 on. -/
theorem budget_mattersE : ∃ P Q, ∃ (p : OrdE P) (q : OrdE Q), covE P Q p q = true ∧ ∀ k, covEF (k+3) P Q = some false := by
  have c : InCh (selfT 0) := ⟨0,self_reach 0⟩
  refine ⟨sd,selfT 0,ordA_ordE (.mixed sd_rec),ordA_ordE (.path (self_reach 0)),(covE_cone sd_cone c (.mixed sd_rec) (.path (self_reach 0))).mpr fun d => ?_,fun k => ?_⟩
  · exact (dl_rank sd_cone c sd_rank self_rank d).not_gt core_lt_zr
  · obtain ⟨a,e,g⟩ := prsE_of (parse_rec sd_rec (rec_in sd_rec) k)
    obtain ⟨b,f,g'⟩ := prsE_of (parse_cone c selfT_outW.2 (k+1))
    unfold covEF
    rw [e,f]
    have : Lf.le a b = false := by unfold Lf.le; rw [g,g']; rfl
    simp [tl,this]

end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.budget_mattersE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covEL_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covEL_only
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covAL_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covE_iff_covA
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covE_cone
