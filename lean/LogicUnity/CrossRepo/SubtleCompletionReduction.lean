import LogicUnity.CrossRepo.SubtlePlainCalls

/-! Rank existence reduced to completion.  `CompletionStep` runs any number of plain
calls and then one genuine completion.  Given `n`-ineffable cardinals for every `n`, a
valid pattern has a rank exactly when it is accessible for `CompletionStep`. -/

namespace LogicUnity.CrossRepo.SubtleReflection

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient LogicUnity.Lanes.AstraA8

universe u

/-- An `M` call whose completion inserts rows. -/
def Genuine (Q P : Pat) : Prop :=
  Raw.case P = .M ∧ M P = some Q ∧ copied P ≠ some Q

/-- Plain calls from `P` to some `R`, then a genuine completion from `R` to `Q`. -/
def CompletionStep (Q P : Pat) : Prop :=
  ∃ R, Relation.ReflTransGen (fun A B => PlainStep B A) P R ∧ Genuine Q R

theorem genuine_step {P Q : Pat} (g : Genuine Q P) : StepR rawStep Q P :=
  ⟨0, by simp [rawStep, g.1, g.2.1]⟩

theorem plain_or_genuine {P Q : Pat} (go : StepR rawStep Q P) : PlainStep Q P ∨ Genuine Q P := by
  by_cases h : Raw.case P = .M → copied P = some Q
  · exact .inl ⟨go, h⟩
  · push Not at h
    obtain ⟨m, hm⟩ := go
    exact .inr ⟨h.1, (show m = 0 ∧ M P = some Q by simpa [rawStep, h.1] using hm).2, h.2⟩

theorem raw_acc_of_completion_acc (large : ∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n)
    {P : Pat} (a : Acc CompletionStep P) : Valid P → Acc (StepR rawStep) P := by
  induction a with
  | intro P _ outer =>
    intro v
    have inner : ∀ R, Acc PlainStep R →
        Relation.ReflTransGen (fun A B => PlainStep B A) P R → Valid R →
        Acc (StepR rawStep) R := by
      intro R b
      induction b with
      | intro R _ ih =>
        intro reach vR
        refine .intro R ?_
        intro Q go
        have vQ : Valid Q := by
          obtain ⟨m, hm⟩ := go
          exact raw_call_valid vR hm
        rcases plain_or_genuine go with pl | ge
        · exact ih Q pl (reach.tail pl) vQ
        · exact outer Q ⟨R, reach, ge⟩ vQ
    exact inner P (plain_acc large v) .refl v

theorem completion_acc_of_raw_acc {P : Pat} (a : Acc (StepR rawStep) P) :
    Acc CompletionStep P := by
  have t : Acc (Relation.TransGen (StepR rawStep)) P := a.transGen
  refine Subrelation.accessible (r := Relation.TransGen (StepR rawStep)) ?_ t
  rintro Q P ⟨R, reach, ge⟩
  have back : Relation.ReflTransGen (StepR rawStep) R P := by
    clear ge
    induction reach with
    | refl => exact .refl
    | tail _ s ih => exact .head s.1 ih
  exact Relation.TransGen.head' (genuine_step ge) back

/-- **Rank existence is exactly well-foundedness of completion**, given `n`-ineffable
cardinals for every `n`. -/
theorem ranked_iff_completion_acc (large : ∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n)
    {P : Pat} (v : Valid P) : Ranked P ↔ Acc CompletionStep P :=
  (ranked_iff_acc v).trans
    ⟨completion_acc_of_raw_acc, fun a => raw_acc_of_completion_acc large a v⟩

end LogicUnity.CrossRepo.SubtleReflection

#print axioms LogicUnity.CrossRepo.SubtleReflection.ranked_iff_completion_acc
