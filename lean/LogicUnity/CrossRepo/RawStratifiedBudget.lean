import LogicUnity.CrossRepo.RawOrdinalCover

/-! A family of finite-indexed ordinal strata gives an
ambient bound below the original closure ordinal. A
single lexicographic block of that size is unnecessary. -/
namespace LogicUnity.CrossRepo.RawStratifiedBudget

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrdinalCover RawCallOrder CheckedRawCallOrder OmegaLinedSeeds

universe u v

structure Stratification (R : Type u) where
  level : R→ℕ
  primary : R→Ordinal.{v}
  secondary : R→Ordinal.{v}
  ceiling : ℕ→Ordinal.{v}
  weight : ℕ→Ordinal.{v}
  coherent : ∀ a b,primary a≤primary b → level a≤level b
  belowCeiling : ∀ a,primary a<ceiling (level a)
  belowWeight : ∀ a,secondary a<weight (level a)

noncomputable def Stratification.offset {R : Type u} (S : Stratification.{u,v} R) :
    ℕ → Ordinal.{v}
  | 0 => 0
  | n+1 => S.offset n+S.weight n*S.ceiling n

noncomputable def Stratification.budget {R : Type u} (S : Stratification.{u,v} R) (a : R) : Ordinal.{v} :=
  S.offset (S.level a)+(S.weight (S.level a)*S.primary a+S.secondary a)

theorem Stratification.offset_mono {R : Type u} (S : Stratification.{u,v} R) :
    Monotone S.offset := by
  apply monotone_nat_of_le_succ
  intro n
  change S.offset n≤S.offset n+S.weight n*S.ceiling n
  exact le_add_right le_rfl

theorem Stratification.budget_lt_next {R : Type u} (S : Stratification.{u,v} R) (a : R) :
    S.budget a<S.offset (S.level a+1) := by
  change S.offset (S.level a)+(S.weight (S.level a)*S.primary a+S.secondary a)<
    S.offset (S.level a)+S.weight (S.level a)*S.ceiling (S.level a)
  apply add_lt_add_right
  simpa only [add_zero] using
    (lex_budget_lt (weight:=S.weight (S.level a)) (s:=S.secondary a) (t:=0)
      (S.belowWeight a) (Or.inl (S.belowCeiling a)))

theorem Stratification.descends {R : Type u} (S : Stratification.{u,v} R) {a b : R}
    (less : S.primary a<S.primary b ∨ (S.primary a=S.primary b ∧ S.secondary a<S.secondary b)) :
    S.budget a<S.budget b := by
  have levels : S.level a≤S.level b :=
    S.coherent a b (less.elim le_of_lt (fun h=>h.1.le))
  rcases eq_or_lt_of_le levels with e|strict
  · unfold Stratification.budget
    rw [e]
    exact add_lt_add_right (lex_budget_lt (e ▸ S.belowWeight a) less) _
  · exact (S.budget_lt_next a).trans_le <|
      (S.offset_mono (Nat.succ_le_of_lt strict)).trans (le_add_right le_rfl)

theorem Stratification.budget_below {R : Type u} (S : Stratification.{u,v} R) {cap : Ordinal.{v}}
    (positive : 0<cap) (add : ∀ a b,a<cap→b<cap→a+b<cap)
    (mul : ∀ a b,a<cap→b<cap→a*b<cap)
    (weights : ∀ n,S.weight n<cap) (ceilings : ∀ n,S.ceiling n<cap) (a : R) :
    S.budget a<cap := by
  have below : ∀ n,S.offset n<cap := by
    intro n
    induction n with
    | zero => exact positive
    | succ n h => exact add _ _ h (mul _ _ (weights n) (ceilings n))
  exact (S.budget_lt_next a).trans (below _)

noncomputable def Stratification.cover {R : Type u} (S : Stratification.{u,v} R)
    (real : R→Pat→Prop)
    (step : ∀ x p,real x p → ∀ i,needs p i →
      ∃ y q,(S.primary y<S.primary x ∨ (S.primary y=S.primary x ∧ S.secondary y<S.secondary x)) ∧
        rawStep p i=some q ∧ real y q) : Cover.{u,v} R where
  budget := S.budget
  realizes := real
  refineBranch := by
    intro x p h i need
    obtain ⟨y,q,lt,move,good⟩ := step x p h i need
    exact ⟨y,q,S.descends lt,move,good⟩

theorem Stratification.rank_strict {R : Type u} (S : Stratification.{u,v} R)
    {cap : Ordinal.{v}} (positive : 0<cap)
    (add : ∀ a b,a<cap→b<cap→a+b<cap) (mul : ∀ a b,a<cap→b<cap→a*b<cap)
    (weights : ∀ n,S.weight n<cap) (ceilings : ∀ n,S.ceiling n<cap)
    (real : R→Pat→Prop)
    (step : ∀ x p,real x p → ∀ i,needs p i →
      ∃ y q,(S.primary y<S.primary x ∨ (S.primary y=S.primary x ∧ S.secondary y<S.secondary x)) ∧
        rawStep p i=some q ∧ real y q)
    (x : R) (p : Pat) (h : real x p) :
    ∃ α,HasRankRaw p α ∧ Ordinal.lift.{v} α<cap := by
  obtain ⟨α,hr,bd⟩ := (S.cover real step).rank_bounded x p h
  exact ⟨α,hr,bd.trans_lt (S.budget_below positive add mul weights ceilings x)⟩

end LogicUnity.CrossRepo.RawStratifiedBudget

#print axioms LogicUnity.CrossRepo.RawStratifiedBudget.Stratification.descends
#print axioms LogicUnity.CrossRepo.RawStratifiedBudget.Stratification.rank_strict
