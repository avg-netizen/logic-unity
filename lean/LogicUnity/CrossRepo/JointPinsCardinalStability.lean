import LogicUnity.CrossRepo.JointPinsCardinalAnchor

/-!
# Assembling eventual agreement over all slices

For each finite piece the bounds can vary with the first coordinate.
The first-gap cofinality bounds them jointly modulo the measure.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)
namespace Traces
variable {H : Set Ω} {F Y : Set (IterUlt M)} {G : Ω → IterUlt M → IterUlt M}

structure Stable (M : NormalMeasure Ω) (H : Set Ω) (Y : Set (IterUlt M))
    (G : Ω → IterUlt M → IterUlt M) : Prop where
  fm : ∀ (φ : Fm) (x : ℕ → IterUlt M), (∀ i, x i ∈ Y) →
    ∃ c, ∀ b ∈ H, c < b → (Sat φ x ↔ Sat φ (G b ∘ x))
  row : ∀ (n : ℕ) (x y : ℕ → IterUlt M), (∀ i, x i ∈ Y) → (∀ i, y i ∈ Y) →
    ∃ c, ∀ b ∈ H, c < b → (E n x y ↔ E n (G b ∘ x) (G b ∘ y))

theorem listed_mem (o : s 0 ∈ Y) {A : Set I} (sub : A ⊆ Y) (L : List A) (i : ℕ) :
    listed L i ∈ Y := by
  unfold listed
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases L[i]? with
  | none => exact o
  | some p => exact sub p.property

theorem Stable.finite (v : Stable M H Y G) (o : s 0 ∈ Y) (B : Finset I)
    (m : (B : Set I) ⊆ Y) :
    ∃ c, ∀ b ∈ H, c < b → DiagramOn (B : Set I) (G b) := by
  let A := (B : Set I)
  let Q : Tests A → Ω → Prop
    | .inl (L,φ), b => Sat φ (listed L) ↔ Sat φ (G b ∘ listed L)
    | .inr (L,K,n), b => E n (listed L) (listed K) ↔ E n (G b ∘ listed L) (G b ∘ listed K)
  have w : ∀ i, ∃ c, ∀ b ∈ H, c < b → Q i b := by
    rintro (⟨L,φ⟩|⟨L,K,n⟩)
    · exact v.fm _ _ (listed_mem o m L)
    exact v.row _ _ _ (listed_mem o m L) (listed_mem o m K)
  choose d u using w
  haveI : Finite A := Finite.of_injective (fun z : A => (⟨z.val,z.property⟩ : B))
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h))
  obtain ⟨c,t⟩ := M.U.nonempty_of_mem (all_countable (M:=M)
    (fun i => Set.Ioi (d i)) (fun _ => M.tail _))
  refine ⟨c,fun b h l => ?_⟩
  have p (i) := u i b h (lt_trans (show d i < c from t i) l)
  constructor
  · intro φ x r
    obtain ⟨L,e⟩ := segment (H:=A) r
    have q : Sat φ (listed L) ↔ Sat φ (G b ∘ listed L) := p (.inl (L,φ))
    exact (sat_congr _ e).symm.trans (q.trans (sat_congr _ fun i k => congrArg (G b) (e i k)))
  intro n x y r
  obtain ⟨L,e⟩ := segment (x:=x) (H:=A) (n:=n+1) (fun i l => (r i (Nat.le_of_lt_succ l)).1)
  obtain ⟨K,f⟩ := segment (x:=y) (H:=A) (n:=n+1) (fun i l => (r i (Nat.le_of_lt_succ l)).2)
  have q : E n (listed L) (listed K) ↔ E n (G b ∘ listed L) (G b ∘ listed K) :=
    p (.inr (L,K,n))
  have X (i) (k : i ≤ n) := e i (Nat.lt_succ_of_le k)
  have Z (i) (k : i ≤ n) := f i (Nat.lt_succ_of_le k)
  exact (row_congr X Z).symm.trans (q.trans (row_congr
    (fun i k => congrArg (G b) (X i k)) (fun i k => congrArg (G b) (Z i k))))

theorem Stable.retract (v : Stable M H Y G) (o : s 0 ∈ Y) (m : H ∈ M.U)
    (inv : ∀ a, Function.LeftInverse (G a) (up M)) (b : #F < Order.cof D)
    (sub : ∀ p ∈ F, {a | slice p a ∈ Y} ∈ M.U) :
    ∃ g, Function.LeftInverse g (kShift M) ∧ DiagramOn F g := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let X (B : Finset F) (a : Ω) := B.image (fun p => slice p.val a)
  have w (B : Finset F) (a) : ∃ c, ((X B a : Set I) ⊆ Y) →
      ∀ y ∈ H, c < y → DiagramOn (X B a : Set I) (G y) := by
    by_cases h : (X B a : Set I) ⊆ Y
    · obtain ⟨c,t⟩ := v.finite o _ h
      exact ⟨c,fun _ => t⟩
    exact ⟨d,fun z => (h z).elim⟩
  choose c q using w
  obtain ⟨f,u⟩ := unary_bound (piece_bound b) c
  choose r e l using fun a => M.above m (f a)
  refine by_columns (G:=fun _ => G) (fun _ => inv) r ?_
  intro B
  have p := all_countable (M:=M) (fun x : B => {a | slice x.val.val a ∈ Y})
    (fun x => sub _ x.val.property)
  let K := B.image (Subtype.val : F → I)
  refine Filter.mem_of_superset (M.U.inter_mem (slice_finite K)
    (M.U.inter_mem p (unary_lt.mp (u B)))) ?_
  rintro a ⟨h,j,t⟩
  have sA : (X B a : Set I) ⊆ Y := by
    intro z w
    obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp w
    exact j ⟨x,i⟩
  have a' : DiagramOn (Subtype.val '' (B : Set F)) (fun x => slice x a) := by
    simpa only [K,Finset.coe_image,Set.mem_setOf_eq] using h
  refine a'.comp (q B a sA (r a) (e a) (lt_trans t (l a))) ?_
  rintro _ ⟨x,v,rfl⟩
  exact Finset.mem_image.mpr ⟨x,v,rfl⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.listed_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Stable.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Stable.retract
