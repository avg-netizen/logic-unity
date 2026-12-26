-- Origin: logic-unity, module LogicUnity.CrossRepo.DoubleTreeQiDiagrams; 97 of 600 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Rank
import LogicUnity.TrackA.RawTransfer

/-! # DoubleTreeQiDiagrams

15 of the 56 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DoubleTreeQiDiagrams:
`IsForest`, `IsIncreasing`, `IsConvex`, `Respects`, `IsOrderedDoubleForest`, `CopyStep`, `CopyStep.parent`,
`CopyHistory`, `histParent`, `histParent_lt`, `CopyAnc`, `copyAnc_isIncreasing`, `copyAnc_isForest`.
-/

namespace LogicUnity.CrossRepo.DoubleTreeQiDiagrams

open LogicUnity.TrackA.Raw

/-- Reflexive, transitive, antisymmetric, backward-linear partial order (a forest). -/
structure IsForest {α : Type*} (R : α → α → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  antisymm : ∀ {a b}, R a b → R b a → a = b
  bwd_linear : ∀ {a b c}, R a c → R b c → R a b ∨ R b a

/-- Every edge goes forward in the natural order on `ℕ`. -/
def IsIncreasing (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {a b}, R a b → a ≤ b

/-- Order-convexity (interval closure): if `a ≤ b ≤ c` and `R a c`, then `R a b`. -/
def IsConvex (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {a b c}, a ≤ b → b ≤ c → R a c → R a b

/-- Carlson's respect axiom: `R₂` respects `R₁` downwards along `R₁`-chains. -/
def Respects {α : Type*} (R₁ R₂ : α → α → Prop) : Prop :=
  ∀ {a b c}, R₁ a b → R₁ b c → R₂ a c → R₂ a b

/-- Full ordered double-forest package on `ℕ`. -/
structure IsOrderedDoubleForest (R₁ R₂ : ℕ → ℕ → Prop) : Prop where
  forest₁ : IsForest R₁
  forest₂ : IsForest R₂
  sub : ∀ {a b}, R₂ a b → R₁ a b
  respects : Respects R₁ R₂
  inc₁ : IsIncreasing R₁
  convex₁ : IsConvex R₁

/-- A single copy transition copying pins `a + 1 .. N` to fresh pins `N + 1 .. 2*N - a`,
matching `AppMixedSuffix.seam E θ h a N j := if j ≤ N then θ j else E.act h (θ (j - (N - a)))`. -/
structure CopyStep where
  a : ℕ
  N : ℕ
  hlt : a < N

/-- The unique copy-parent assigned by a single `CopyStep` to a freshly created pin. -/
def CopyStep.parent (s : CopyStep) (j : ℕ) : Option ℕ :=
  if s.N < j ∧ j ≤ 2 * s.N - s.a then some (j - (s.N - s.a)) else none

/-- For every fresh pin `j`, its copy-parent is strictly smaller than `j`. -/
theorem CopyStep.parent_lt {s : CopyStep} {j p : ℕ} (h : s.parent j = some p) : p < j := by
  unfold CopyStep.parent at h
  split_ifs at h with hj
  · injection h with hp
    subst hp
    have := s.hlt
    omega

/-- A finite history of copy transitions (newest step at the head). -/
abbrev CopyHistory := List CopyStep

/-- Partial parent map induced by a history of copy steps (newest matching step wins). -/
def histParent : CopyHistory → ℕ → Option ℕ
  | [], _ => none
  | s :: h, j =>
    match s.parent j with
    | some p => some p
    | none => histParent h j

/-- Every copy-parent link strictly decreases the pin index. -/
theorem histParent_lt {h : CopyHistory} {j p : ℕ} (hp : histParent h j = some p) : p < j := by
  induction h with
  | nil => simp [histParent] at hp
  | cons s h ih =>
    simp only [histParent] at hp
    cases hs : s.parent j with
    | some q =>
      rw [hs] at hp
      injection hp with hqp
      subst hqp
      exact CopyStep.parent_lt hs
    | none =>
      rw [hs] at hp
      exact ih hp

/-- Reflexive-transitive copy ancestry induced by a `CopyHistory`. -/
def CopyAnc (h : CopyHistory) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun p j => histParent h j = some p)

/-- Copy ancestry is strictly increasing in the pin index. -/
theorem copyAnc_isIncreasing (h : CopyHistory) : IsIncreasing (CopyAnc h) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (histParent_lt hstep))

/-- Every node's ancestry chain is uniquely determined: a single step from `a` to `c`
forces `CopyAnc h a b` for any strict ancestor `b` of `c`. -/
theorem copyAnc_bwd_linear_aux {h : CopyHistory} {a b c : ℕ}
    (ha : CopyAnc h a c) (hb : CopyAnc h b c) : CopyAnc h a b ∨ CopyAnc h b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail x y hax hxy ih =>
    cases hb.cases_tail with
    | inl hby =>
      subst hby
      exact Or.inl (Relation.ReflTransGen.tail hax hxy)
    | inr hstep =>
      obtain ⟨z, hbz, hzy⟩ := hstep
      have hxz : x = z := by
        rw [hxy] at hzy
        exact Option.some.inj hzy
      subst hxz
      exact ih hbz

/-- **Copy ancestry from any finite history of Qi copy transitions is a genuine forest.** -/
theorem copyAnc_isForest (h : CopyHistory) : IsForest (CopyAnc h) where
  refl _ := Relation.ReflTransGen.refl
  trans h1 h2 := Relation.ReflTransGen.trans h1 h2
  antisymm h1 h2 := le_antisymm (copyAnc_isIncreasing h h1) (copyAnc_isIncreasing h h2)
  bwd_linear h1 h2 := copyAnc_bwd_linear_aux h1 h2

end LogicUnity.CrossRepo.DoubleTreeQiDiagrams
