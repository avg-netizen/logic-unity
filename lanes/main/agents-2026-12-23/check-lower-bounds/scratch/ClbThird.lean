import LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
import LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete
/-! Check of Gemini's reports on lower bounds: what the statements are, and what the family of tapes without a flat end says about `ThirdOn`. -/
namespace LogicUnity.CrossRepo.ClbThird
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.GeminiCrossRootThirdJoint LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete
open Alexander313.Carlson (coreBound)
open scoped Ordinal
open BOPath.Above.Product PointerCover.Stack

/-- What is left according to `thirdJoint_of_back`. -/
def Left : Prop := ∀ f : NONote, Att (.low f) → 8 ≤ wN eC f.1 → ∀ P Q, Valid P → Relation.ReflTransGen Calc.Unary P Q →
  OrdZHead Q → ¬ (OrdZNoBack Q ∧ FlatTape Q) → HasRankRaw P (ε_ f.repr) → 6 + wN eC f.1 + 16 ≤ 3 * P.length

/-- Joint class is closed under unary calls backwards. -/
theorem back_all {P Q : Pat} (h : Relation.ReflTransGen Calc.Unary P Q) (v : Valid P) (q : OrdZ Q) : OrdZ P := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact q
  | head u _ ih => exact .back (ih (raw_call_valid v (Joint.unary_step u))) v u

/-- The reduction is exact: Gemini proves one direction, the other is immediate. -/
theorem left_iff : Open.ThirdJoint ↔ Left :=
  ⟨fun h f a b P _ v c q _ r => h f a b P (back_all c v q.toOrdZ) v r,thirdJoint_of_back⟩

/-- The theorems, with their types written out. -/
example : ThirdOn fun P => ∃ Q, Relation.ReflTransGen Calc.Unary P Q ∧ TreeIn Q ∧ FlatTape Q := third_calls_unstab
example : ThirdOn OrdZNoBack := third_noBack
example : ThirdOn OrdZFlat := third_ordZFlat

/-- All tapes `nfQ m` have one and the same rank. -/
theorem nf_same : ∃ x, coreBound ≤ x ∧ ∀ m, HasRankRaw (nfQ m) x := by
  refine ⟨_,?_,fun m => ((nfQTr m).reads (nfQTr_desc m)).block.rank⟩
  exact idx_ge (c := (cnfAdd [(some (.move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)]),0)]
    [(some (.move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)]),0)])) ((nfQTr 0).reads (nfQTr_desc 0)).ok.2.2

/-- So no tape `nfP m` has a rank that `ThirdOn` speaks of. -/
theorem nf_no (m : ℕ) (f : NONote) : ¬ HasRankRaw (nfP m) (ε_ f.repr) := fun r => by
  obtain ⟨x,l,h⟩ := nf_same
  have q := calls_rank (eps_not_succ _) (nf_two_calls m).2.2.2.2.2.2.2.2.2 r
  exact absurd (l.trans_eq (hasRankRaw_unique (h m) q)) (low_lt_core f).not_ge

#print axioms left_iff
#print axioms nf_no
#print axioms third_ordZFlat
#print axioms calls_third_unstable
#print axioms low_two_save
#print axioms low_two_beat_one
#print axioms not_factor_three_plus_const
end LogicUnity.CrossRepo.ClbThird
