import LogicUnity.CrossRepo.JointPinsCardinalRamseyGap

/-!
# Signed formula and row traces for finite pieces

Each trace here records successful columns for a single formula or
row with prescribed sign. The sign and syntax are kept fixed when
comparing traces. The arbitrary output vectors outside the support
of a test play no role.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces
variable {H : Set Ω} {A : Set (IterUlt M)} {G : Ω → IterUlt M → IterUlt M}

theorem finite_tails [Finite A]
    (f : ∀ (φ : Fm) (x : ℕ → I), (∀ i < bd φ, x i ∈ A) →
      ∃ c, ∀ b ∈ H, c < b → (Sat φ x ↔ Sat φ (G b ∘ x)))
    (r : ∀ (n : ℕ) (x y : ℕ → I), (∀ i ≤ n, x i ∈ A ∧ y i ∈ A) →
      ∃ c, ∀ b ∈ H, c < b → (E n x y ↔ E n (G b ∘ x) (G b ∘ y))) :
    ∃ c, ∀ b ∈ H, c < b → DiagramOn A (G b) := by
  obtain ⟨a⟩ := nonempty_of_normalMeasure M
  let Q : Tests A → Ω → Prop
    | .inl (L,φ), b => (∀ i < bd φ, listed L i ∈ A) →
        (Sat φ (listed L) ↔ Sat φ (G b ∘ listed L))
    | .inr (L,K,n), b => (∀ i ≤ n, listed L i ∈ A ∧ listed K i ∈ A) →
        (E n (listed L) (listed K) ↔ E n (G b ∘ listed L) (G b ∘ listed K))
  have w : ∀ i, ∃ c, ∀ b ∈ H, c < b → Q i b := by
    rintro (⟨L,φ⟩|⟨L,K,n⟩)
    · by_cases h : ∀ i < bd φ, listed L i ∈ A
      · obtain ⟨c,d⟩ := f _ _ h
        exact ⟨c,fun b m l _ => d b m l⟩
      exact ⟨a,fun _ _ _ p => (h p).elim⟩
    by_cases h : ∀ i ≤ n, listed L i ∈ A ∧ listed K i ∈ A
    · obtain ⟨c,d⟩ := r _ _ _ h
      exact ⟨c,fun b m l _ => d b m l⟩
    exact ⟨a,fun _ _ _ p => (h p).elim⟩
  choose d u using w
  obtain ⟨c,t⟩ := M.U.nonempty_of_mem (all_countable (M:=M)
    (fun i => Set.Ioi (d i)) (fun _ => M.tail _))
  refine ⟨c,fun b h l => ?_⟩
  have p (i) := u i b h (lt_trans (show d i < c from t i) l)
  constructor
  · intro φ x r
    obtain ⟨L,e⟩ := segment (H:=A) r
    have q : Sat φ (listed L) ↔ Sat φ (G b ∘ listed L) :=
      p (.inl (L,φ)) (fun i k => (e i k).symm ▸ r i k)
    exact (sat_congr _ e).symm.trans (q.trans (sat_congr _ fun i k => congrArg (G b) (e i k)))
  intro n x y r
  obtain ⟨L,e⟩ := segment (x:=x) (H:=A) (n:=n+1) (fun i l => (r i (Nat.le_of_lt_succ l)).1)
  obtain ⟨K,f⟩ := segment (x:=y) (H:=A) (n:=n+1) (fun i l => (r i (Nat.le_of_lt_succ l)).2)
  have X (i) (k : i ≤ n) := e i (Nat.lt_succ_of_le k)
  have Z (i) (k : i ≤ n) := f i (Nat.lt_succ_of_le k)
  have q : E n (listed L) (listed K) ↔ E n (G b ∘ listed L) (G b ∘ listed K) :=
    p (.inr (L,K,n)) (fun i k => by rw [X i k,Z i k]; exact r i k)
  exact (row_congr X Z).symm.trans (q.trans (row_congr
    (fun i k => congrArg (G b) (X i k)) (fun i k => congrArg (G b) (Z i k))))

abbrev Syntax := (Fm ⊕ ℕ) × Bool

def sections (A : Set I) (G : Ω → I → I) : Syntax → Set (Set Ω)
  | (.inl φ,s) => {T | ∃ x : ℕ → I, (∀ i < bd φ, x i ∈ A) ∧ (Sat φ x ↔ s = true) ∧
      T = {b | Sat φ x ↔ Sat φ (G b ∘ x)}}
  | (.inr n,s) => {T | ∃ x y : ℕ → I, (∀ i ≤ n, x i ∈ A ∧ y i ∈ A) ∧ (E n x y ↔ s = true) ∧
      T = {b | E n x y ↔ E n (G b ∘ x) (G b ∘ y)}}

theorem sections_large (v : {b | DiagramOn A (G b)} ∈ M.U)
    (P : Syntax) (T : Set Ω) (w : T ∈ sections A G P) : T ∈ M.U := by
  rcases P with ⟨φ|n,s⟩
  · obtain ⟨x,h,_,rfl⟩ := w
    exact Filter.mem_of_superset v fun _ q => DiagramOn.formulas q φ x h
  obtain ⟨x,y,h,_,rfl⟩ := w
  exact Filter.mem_of_superset v fun _ q => DiagramOn.rows q n x y h

theorem sections_tame [Finite A] (v : {b | DiagramOn A (G b)} ∈ M.U)
    (h : ∀ P, Tame M (sections A G P) H) :
    ∃ c, ∀ b ∈ H, c < b → DiagramOn A (G b) := by
  classical
  have q (P : Syntax) (T) (w : T ∈ sections A G P) :
      ∃ c, ∀ b ∈ H, c < b → b ∈ T := by
    obtain ⟨c,d⟩ := h P T w
    exact ⟨c,fun _ m l => (d _ m l).mpr (sections_large v P T w)⟩
  apply finite_tails
  · intro φ x m
    exact q (.inl φ,decide (Sat φ x)) _ ⟨x,m,decide_eq_true_eq.symm.to_iff,rfl⟩
  intro n x y m
  exact q (.inr n,decide (E n x y)) _ ⟨x,y,m,decide_eq_true_eq.symm.to_iff,rfl⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.finite_tails
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.sections_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.sections_tame
