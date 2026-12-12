import Mathlib.Data.Set.Function

/-!
# Pairwise support gluing for intrinsic I-1

The measure argument supplies canonized coordinate supports and finite filling.
This module proves the pairwise reconstruction step independently of how
those hypotheses are obtained.
-/

namespace LogicUnity.TrackA.PairReconstruction

variable {S J A B : Type*} [Preorder J] [Preorder A]
variable (good starred : Set (J → A)) (allowed : J → A → Prop)
variable (f : S → (J → A) → B) (support : S → Set J)

def Covered (p : J) : Prop := ∃ i, p ∈ support i

/-- Each output's equality test on the chart is just equality of its support. -/
def Canonical : Prop :=
  ∀ i ⦃x y⦄, x ∈ good → y ∈ good →
    (f i x = f i y ↔ Set.EqOn x y (support i))

/-- Every correctly colored increasing partial tuple on the covered inputs
extends to a tuple in the original chart. -/
def Fills : Prop :=
  ∀ u : {p // Covered support p} → A,
    (∀ p, allowed p.1 (u p)) →
    (∀ p q, p.1 < q.1 → u p < u q) →
    ∃ x ∈ good, ∀ p, x p.1 = u p

theorem reconstruct_of_pairs
    (hsub : starred ⊆ good) (hallowed : ∀ x ∈ starred, ∀ p, allowed p (x p))
    (hmono : ∀ x ∈ starred, StrictMono x)
    (hcanonical : Canonical good f support)
    (hfill : Fills good allowed support)
    (y : S → B)
    (hpairs : ∀ i j, ∃ x ∈ starred, f i x = y i ∧ f j x = y j) :
    ∃ x ∈ good, ∀ i, f i x = y i := by
  classical
  choose w hw hwi hwj using hpairs
  let P := {p // Covered support p}
  let owner (p : P) : S := Classical.choose p.property
  have howner (p : P) : p.1 ∈ support (owner p) := Classical.choose_spec p.property
  let u (p : P) : A := w (owner p) (owner p) p.1
  have hleft (p : P) (j : S) : u p = w (owner p) j p.1 := by
    exact (hcanonical (owner p) (hsub (hw _ _)) (hsub (hw _ _))).mp
      ((hwi _ _).trans (hwi _ _).symm) (howner p)
  have hright (p : P) (j : S) : u p = w j (owner p) p.1 := by
    exact (hcanonical (owner p) (hsub (hw _ _)) (hsub (hw _ _))).mp
      ((hwi _ _).trans (hwj _ _).symm) (howner p)
  obtain ⟨x, hx, hxu⟩ := hfill u
    (fun p => hallowed _ (hw _ _) p.1)
    (fun p q hpq => by
      rw [hleft p (owner q), hright q (owner p)]
      exact hmono _ (hw _ _) hpq)
  refine ⟨x, hx, fun i => ?_⟩
  suffices heq : Set.EqOn x (w i i) (support i) from
    ((hcanonical i hx (hsub (hw i i))).mpr heq).trans (hwi i i)
  intro p hp
  let q : P := ⟨p, i, hp⟩
  calc
    x p = u q := hxu q
    _ = w (owner q) i p := hleft q i
    _ = w i i p := (hcanonical i (hsub (hw _ _)) (hsub (hw _ _))).mp
      ((hwj _ _).trans (hwi _ _).symm) hp

/-- Off-diagonal pair tests suffice when each output has a distinct partner. -/
theorem reconstruct_of_distinct_pairs [Nontrivial S]
    (hsub : starred ⊆ good) (hallowed : ∀ x ∈ starred, ∀ p, allowed p (x p))
    (hmono : ∀ x ∈ starred, StrictMono x)
    (hcanonical : Canonical good f support)
    (hfill : Fills good allowed support)
    (y : S → B)
    (hpairs : ∀ i j, i ≠ j → ∃ x ∈ starred, f i x = y i ∧ f j x = y j) :
    ∃ x ∈ good, ∀ i, f i x = y i := by
  apply reconstruct_of_pairs good starred allowed f support hsub hallowed hmono
    hcanonical hfill y
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x, hx, hi, _⟩ := hpairs i j hj.symm
    exact ⟨x, hx, hi, hi⟩
  · exact hpairs i j hij

end LogicUnity.TrackA.PairReconstruction
