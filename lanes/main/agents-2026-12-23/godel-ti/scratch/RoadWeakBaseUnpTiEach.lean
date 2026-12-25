import LogicUnity.CrossRepo.RoadWeakBaseUnpTiMain

/-!
# WEAK BASE: each fixed part of the notations is well-ordered in TIx, all of them together are not

* `lsN N`: "every set that contains a notation below N has an element x such that no element of the set is before x". **`tix_each`**: `TIx` derives `lsN N` for each fixed notation N below φ(1,0,0,0), from the axiom of transfinite induction for the formula x ∉ X.
* **`tix_each_all`**: so `TIx` derives the well-order below each fixed N, and it does not derive `phiSent`, that no sequence of these notations descends.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (L)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

set_option autoImplicit false

noncomputable section
/-- x ∈ X, with room for more variables. -/
def inX {n : ℕ} (i : Fin n) : Fml Syn.Tm n 1 := .mem (.var i) 0
/-- **Every set that contains a notation below N has a minimal element.** -/
def lsN (N : ℕ) : Sentence := .allS (.ex (inX 0 ⋏ la (.var 0) (nu N)) ⟹ .ex (inX 0 ⋏ .all (inX 0 ⟹ ∼(la (.var 0) (.var 1)))))
theorem tru_lsN {𝔐 : Model.{0}} [RCA0 𝔐] (N : ℕ) : Syn.Tru 𝔐 (lsN N) ↔ ∀ X ∈ 𝔐.sets, (∃ x ∈ X, chi x (L N) = 1) → ∃ x ∈ X, ∀ y ∈ X, chi y x ≠ 1 := by
  refine (sat_allS (T := Syn.Tm)).trans (Subtype.forall.trans (forall_congr' fun X => forall_congr' fun h => ?_))
  simp only [sat_imp, sat_ex, sat_and, sat_all, sat_not, sat_la, val_nu]; rfl
/-- **`TIx` derives this for each fixed notation N below φ(1,0,0,0).** -/
theorem tix_each {N : ℕ} (hN : NFV (𝔐 := standard) N) : Prv TIx (lsN N) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI : RCA0 𝔐 := rca_iff.mp fun φ h => M φ (.inl (.inl (.inl h)))
  refine (tru_lsN N).mpr fun X hX ⟨x, hx, l⟩ => ?_
  by_contra g
  push Not at g
  exact (tru_tiAx N (m := 0) (k := 1) (∼(inX 0))).mp (M _ (.inr ⟨N, hN, 0, 1, _, rfl⟩)) (fun _ => ⟨X, hX⟩) nil (fun x h hx => by
    obtain ⟨y, hy, l⟩ := g x hx
    exact h y l hy) x l hx
/-- **Each fixed part, but not the whole.** -/
theorem tix_each_all : (∀ N : ℕ, NFV (𝔐 := standard) N → Prv TIx (lsN N)) ∧ ¬ Prv TIx Uni.phiSent := ⟨fun _ h => tix_each h, tix_nd.2.1⟩
end
end LogicUnity.CrossRepo.WeakBase.Ram.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.tix_each_all
