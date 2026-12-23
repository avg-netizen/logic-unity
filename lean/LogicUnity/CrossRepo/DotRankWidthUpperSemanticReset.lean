import LogicUnity.CrossRepo.BOPathProjectionCalls
import LogicUnity.CrossRepo.BOPathProjectionFailures

namespace LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset

open Relation Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawCallOrder RawBLPWellFormed RawMacroLeaves
open BOPath.Projection
noncomputable section

private abbrev O := Ordinal.{0}

/-- Ignore a literal call whenever its actual pure shadow rank decreases,
whether or not the syntactic shadow-fit test succeeds. -/
def Drop (Q P : Pat) : Prop :=
  StepR rawStep Q P ∧ pointerRank Q<pointerRank P

def Reset (Q P : Pat) : Prop :=
  ∃ R,ReflTransGen Drop R P ∧ StepR rawStep Q R ∧ pointerRank R≤pointerRank Q

theorem reset_strict {P Q : Pat} (H : Reset Q P) :
    TransGen (StepR rawStep) Q P := by
  obtain ⟨R,T,S,_⟩ := H
  exact TransGen.head' S (T.mono fun _ _ h=>h.1)

theorem reset_is_failure {P Q : Pat} (V : Valid P) (H : Reset Q P) :
    ∃ R, ReflTransGen Drop R P ∧ Failed R ∧ StepR rawStep Q R := by
  obtain ⟨R,T,S,L⟩ := H
  have U : Valid R := valid_path V (T.mono (fun _ _ d=>d.1))
  refine ⟨R,T,?_,S⟩
  by_contra F
  obtain ⟨i,I⟩ := S
  exact (not_lt_of_ge L) (pointer_drop U I F)

theorem reset_prepend {P Q R : Pat} (D : Drop Q P) (H : Reset R Q) : Reset R P := by
  obtain ⟨X,T,S,L⟩ := H
  exact ⟨X,T.tail D,S,L⟩

theorem drop_acc {P Q : Pat} (A : Acc Reset P) (D : Drop Q P) : Acc Reset Q :=
  .intro Q (fun _ H=>A.inv (reset_prepend D H))

def height (P : Pat) : O := by
  classical
  exact if H : Acc Reset P then H.rank else 0

theorem height_eq {P : Pat} (A : Acc Reset P) : height P=A.rank := by
  classical
  unfold height
  rw [dif_pos A]

theorem height_lt {P Q : Pat} (A : Acc Reset P) (R : Reset Q P) : height Q<height P := by
  rw [height_eq A,height_eq (A.inv R)]
  exact A.rank_lt_of_rel R

theorem height_le {P Q : Pat} (A : Acc Reset P) (D : Drop Q P) : height Q≤height P := by
  rw [height_eq (drop_acc A D),(drop_acc A D).rank_eq]
  apply Ordinal.iSup_le
  intro R
  exact Order.succ_le_of_lt (by
    simpa only [height_eq ((drop_acc A D).inv R.property)] using
      height_lt A (reset_prepend D R.property))

def score (P : Pat) : O := ε₀*height P+pointerRank P

private theorem less_block {P Q : Pat} (V : Valid Q) (H : height Q<height P) :
    score Q<score P := by
  calc
    score Q = ε₀*height Q+pointerRank Q := rfl
    _ < ε₀*height Q+ε₀ := (isNormal_add_right _).strictMono (pointer_bound V)
    _ = ε₀*(height Q+1) := (mul_add_one ..).symm
    _ ≤ ε₀*height P := mul_le_mul_right (Order.add_one_le_of_lt H) _
    _ ≤ score P := le_self_add

theorem step_score {P Q : Pat} (V : Valid P) (A : Acc Reset P)
    (S : StepR rawStep Q P) : Acc Reset Q ∧ score Q<score P := by
  have W : Valid Q := by obtain ⟨i,I⟩ := S; exact raw_call_valid V I
  by_cases D : pointerRank Q<pointerRank P
  · have H : Drop Q P := ⟨S,D⟩
    refine ⟨drop_acc A H,?_⟩
    rcases (height_le A H).eq_or_lt with E|L
    · unfold score
      rw [E]
      exact (isNormal_add_right _).strictMono D
    · exact less_block W L
  · have H : Reset Q P := ⟨P,.refl,S,not_lt.mp D⟩
    exact ⟨A.inv H,less_block W (height_lt A H)⟩

/-- A quantitative upper invariant for the entire raw call tree, conditional
only on accessibility of the *semantic* reset relation. -/
theorem score_certificate (P : Pat) (V : Valid P) (A : Acc Reset P) :
    Acc (StepR rawStep) P ∧ calls P≤score P := by
  have wf : WellFounded (fun Q P=>score Q<score P) := InvImage.wf score Ordinal.lt_wf
  induction P using wf.induction with
  | h P IH =>
    have K : ∀ Q, StepR rawStep Q P →
        Acc (StepR rawStep) Q ∧ calls Q<score P := by
      intro Q S
      obtain ⟨B,D⟩ := step_score V A S
      have U : Valid Q := by obtain ⟨i,I⟩ := S; exact raw_call_valid V I
      have R := IH Q D U B
      exact ⟨R.1,R.2.trans_lt D⟩
    have R : Acc (StepR rawStep) P := .intro P (fun Q S=>(K Q S).1)
    exact ⟨R,calls_le R (fun Q S=>(K Q S).2)⟩

theorem ranked_iff_reset {P : Pat} (V : Valid P) : Ranked P ↔ Acc Reset P := by
  constructor
  · rintro ⟨a,A⟩
    exact Subrelation.accessible (fun H=>reset_strict H) (raw_calls_accessible A).transGen
  · intro A
    exact (ranked_iff_acc V).mpr (score_certificate P V A).1

theorem rank_semantic_bound {P : Pat} {a : O} (V : Valid P) (A : HasRankRaw P a) :
    a≤score P ∧ a<ε₀*(height P+1) := by
  have L := (rank_le_calls A).trans (score_certificate P V ((ranked_iff_reset V).mp ⟨a,A⟩)).2
  exact ⟨L,L.trans_lt (by rw [mul_add_one];exact (isNormal_add_right _).strictMono (pointer_bound V))⟩

#print axioms step_score
#print axioms score_certificate
#print axioms rank_semantic_bound

end
end LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset
