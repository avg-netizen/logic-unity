import LogicUnity.CrossRepo.CheckedRawCallOrder
import LogicUnity.CrossRepo.RawPaidHeight

/-! Accessibility can be established in two layers:
between first paid endpoints, and within each unpaid block.
The specialization keeps a missing required raw operation as
an unpaid fault loop, rather than silently omitting the edge. -/
namespace LogicUnity.CrossRepo.RawPaidSplit

open Relation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder CheckedRawCallOrder RawPaidHeight RawMacroLeaves

inductive FirstPaid {S : Type*} (paid unpaid : S→S→Prop) : S→S→Prop
  | finish {q p} : paid q p → FirstPaid paid unpaid q p
  | advance {q r p} : unpaid r p → FirstPaid paid unpaid q r → FirstPaid paid unpaid q p

def combined {S : Type*} (paid unpaid : S→S→Prop) (q p : S) : Prop :=
  paid q p ∨ unpaid q p

private theorem acc_path {S : Type*} {R : S→S→Prop} {q p : S}
    (path : ReflTransGen R q p) : Acc R p → Acc R q := by
  induction path with
  | refl => exact id
  | tail _ edge use => exact fun hp=>use (hp.inv edge)

theorem firstPaid_along {S : Type*} {paid unpaid : S→S→Prop} {q r p : S}
    (path : ReflTransGen unpaid r p) (final : FirstPaid paid unpaid q r) :
    FirstPaid paid unpaid q p := by
  induction path with
  | refl => exact final
  | tail _ e ih => exact .advance e ih

theorem combined_first_acc {S : Type*} {paid unpaid : S→S→Prop} {p : S}
    (acc : Acc (combined paid unpaid) p) : Acc (FirstPaid paid unpaid) p := by
  induction acc with
  | intro p edges ih =>
    refine .intro _ ?_
    intro q h
    cases h with
    | finish e => exact ih _ (Or.inl e)
    | advance u h => exact (ih _ (Or.inr u)).inv h

theorem combined_unpaid_acc {S : Type*} {paid unpaid : S→S→Prop} {p : S}
    (acc : Acc (combined paid unpaid) p) : Acc unpaid p := by
  induction acc with
  | intro p edges ih => exact .intro _ (fun q h=>ih q (Or.inr h))

private theorem lift_path {S : Type*} {paid unpaid : S→S→Prop} {q p : S}
    (path : ReflTransGen (FirstPaid paid unpaid) q p) :
    ReflTransGen (combined paid unpaid) q p := by
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    have edge {r s : S} (h : FirstPaid paid unpaid r s) :
        ReflTransGen (combined paid unpaid) r s := by
      induction h with
      | finish h => exact .single (Or.inl h)
      | advance h _ rest => exact rest.tail (Or.inr h)
    exact ih.trans (edge e)

theorem combined_acc_iff {S : Type*} (paid unpaid : S→S→Prop) (p : S) :
    Acc (combined paid unpaid) p ↔
      Acc (FirstPaid paid unpaid) p ∧
      ∀ s,ReflTransGen (FirstPaid paid unpaid) s p → Acc unpaid s := by
  constructor
  · intro hp
    exact ⟨combined_first_acc hp,fun s path=>combined_unpaid_acc (acc_path (lift_path path) hp)⟩
  · rintro ⟨hp,hu⟩
    induction hp with
    | intro s edges ih =>
      have localAcc (r : S) (hr : Acc unpaid r) :
          ReflTransGen unpaid r s → Acc (combined paid unpaid) r := by
        induction hr with
        | intro r step inner =>
          intro along
          refine .intro _ ?_
          rintro q (paidStep|unpaidStep)
          · have endStep := firstPaid_along along (FirstPaid.finish paidStep)
            exact ih q endStep (fun z path=>hu z (path.tail endStep))
          · exact inner _ unpaidStep ((ReflTransGen.single unpaidStep).trans along)
      exact localAcc s (hu s .refl) .refl

def successorSource (p : Option Pat) : Prop := ∃ q,p=some q ∧ case q=.successor

def paidChecked (q p : Option Pat) : Prop :=
  StepR checkedStep q p ∧ successorSource p

def unpaidChecked (q p : Option Pat) : Prop :=
  StepR checkedStep q p ∧ ¬successorSource p

abbrev PaidChecked := FirstPaid paidChecked unpaidChecked

theorem check_partition :
    combined paidChecked unpaidChecked=StepR checkedStep := by
  funext q p
  apply propext
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    by_cases s : successorSource p
    · exact Or.inl ⟨h,s⟩
    · exact Or.inr ⟨h,s⟩

theorem checked_unpaid_fault : unpaidChecked none none := by
  exact ⟨⟨0,by simp [checkedStep]⟩,by simp [successorSource]⟩

theorem rank_iff_paid_unpaid {p : Pat} :
    Ranked p ↔ Acc PaidChecked (some p) ∧
      ∀ s,ReflTransGen PaidChecked s (some p) → Acc unpaidChecked s := by
  have raw : Ranked p ↔ Acc (StepR checkedStep) (some p) :=
    ⟨fun ⟨_,h⟩=>rank_checked_accessible h,accessible_checked_rank⟩
  exact raw.trans (check_partition ▸ combined_acc_iff paidChecked unpaidChecked (some p))

private theorem checked_true_call {p q : Pat} (h : StepR checkedStep (some q) (some p)) :
    StepR rawStep q p := by
  obtain ⟨i,eq⟩ := h
  by_cases need : needs p i
  · exact ⟨i,by simpa [checkedStep,need] using eq⟩
  · simp [checkedStep,need] at eq

private theorem true_call_checked {p q : Pat} (h : StepR rawStep q p) :
    StepR checkedStep (some q) (some p) := by
  obtain ⟨i,eq⟩ := h
  have need : needs p i := by
    cases c : case p <;> simp [needs,rawStep,c] at eq ⊢
    all_goals exact eq.1
  exact ⟨i,by simp [checkedStep,need,eq]⟩

theorem paidChecked_inner {q p : Option Pat} (edge : PaidChecked q p) :
    ∃ r s : Pat,q=some r ∧ p=some s ∧ PaidEnd r s := by
  induction edge with
  | @finish p step =>
    obtain ⟨real,rfl,paid⟩ := step.2
    obtain ⟨i,eq⟩ := step.1
    by_cases z : i=0
    · have e : some real.dropLast=q := by simpa [checkedStep,needs,rawStep,paid,z] using eq
      exact ⟨real.dropLast,real,e.symm,rfl,PaidEnd.paid paid⟩
    · simp [checkedStep,needs,rawStep,paid,z] at eq
  | @advance r p step _ ih =>
    obtain ⟨q0,r0,rfl,rfl,edge⟩ := ih
    cases p with
    | none =>
      obtain ⟨i,eq⟩ := step.1
      by_cases z : i=0 <;> simp [checkedStep,z] at eq
    | some p0 =>
      exact ⟨q0,p0,rfl,rfl,.unpaid (fun bad=>step.2 ⟨p0,rfl,bad⟩)
        (checked_true_call step.1) edge⟩

theorem checked_paid_iff {q p : Pat} : PaidChecked (some q) (some p) ↔ PaidEnd q p := by
  constructor
  · intro h
    obtain ⟨a,b,eq1,eq2,edge⟩ := paidChecked_inner h
    simp only [Option.some.injEq] at eq1 eq2
    exact eq1.symm ▸ eq2.symm ▸ edge
  · intro h
    induction h with
    | @paid p s => exact .finish ⟨⟨0,by simp [checkedStep,needs,rawStep,s]⟩,⟨p,rfl,s⟩⟩
    | @unpaid p r q notSucc step _ ih =>
      refine .advance ⟨true_call_checked step,?_⟩ ih
      rintro ⟨old,e,h⟩
      cases e
      exact notSucc h

theorem rank_numeric_with_split {p : Pat} {α : Ordinal.{0}} :
    HasRankRaw p α ↔
      (Acc PaidChecked (some p) ∧
        ∀ s,ReflTransGen PaidChecked s (some p) → Acc unpaidChecked s) ∧ α=weighted p := by
  constructor
  · intro h
    exact ⟨rank_iff_paid_unpaid.mp ⟨α,h⟩,rank_weighted h⟩
  · rintro ⟨tests,eq⟩
    obtain ⟨β,h⟩ := rank_iff_paid_unpaid.mpr tests
    have same : β=α := (rank_weighted h).trans eq.symm
    exact same ▸ h

end LogicUnity.CrossRepo.RawPaidSplit

#print axioms LogicUnity.CrossRepo.RawPaidSplit.combined_acc_iff
#print axioms LogicUnity.CrossRepo.RawPaidSplit.rank_iff_paid_unpaid
#print axioms LogicUnity.CrossRepo.RawPaidSplit.rank_numeric_with_split
