import LogicUnity.CrossRepo.RawValidCompletion
import LogicUnity.CrossRepo.CheckedRawCallOrder

/-! On valid BLPs the fault-aware order and the ordinary
literal call order have the same accessibility criterion.
Required calls are defined, and every target is again valid.
Thus the general rank question is exactly a well-foundedness
question, not simultaneously a question about undefined calls. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy RawCallOrder CheckedRawCallOrder OmegaLinedSeeds RawNumericLeaves RawMacroLeaves

theorem stepAllowed_iff_numeric {n l : ℕ} (n3 : 3≤n) :
    StepAllowed n l ↔
      (if n%2=1 then l=(n-1)/2 else if n=4 then l=1 else l=n/2 ∨ l=n/2-1) := by
  unfold StepAllowed
  by_cases odd : n%2=1
  · rw [if_pos odd]
    omega
  · rw [if_neg odd]
    by_cases four : n=4
    · rw [if_pos four]
      omega
    · rw [if_neg four]
      omega

theorem rowSyntax_iff {i : ℕ} {r : Row×ℕ} : rowSyntax i r=true ↔ RowAt i r := by
  unfold rowSyntax
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨n,ord⟩,own,next⟩,step⟩
    have z : StepAllowed r.1.length r.2 := by
      apply (stepAllowed_iff_numeric n).mpr
      split at step <;> split
      all_goals simp_all
    exact ⟨ord,n,own,next,z⟩
  · intro h
    refine ⟨⟨⟨h.nontrivial,h.increasing⟩,h.own,h.next⟩,?_⟩
    have z := (stepAllowed_iff_numeric h.nontrivial).mp h.step
    split <;> split at z
    all_goals simp_all

theorem valid_iff_syntax {P : Pat} : Valid P ↔ patternSyntax P=true := by
  unfold patternSyntax
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range]
  constructor
  · intro v
    refine ⟨⟨v.base_len,?_⟩,?_⟩
    · obtain ⟨D,e⟩ := v.starts
      rw [←e,List.take_append]
      simp [base]
    · intro i hi
      rw [List.getD_eq_getElem _ _ hi,rowSyntax_iff]
      exact v.rows i hi
  · rintro ⟨⟨len,e⟩,rows⟩
    refine ⟨e ▸ List.take_prefix 2 P,?_⟩
    intro i hi
    have h := rows i hi
    rwa [List.getD_eq_getElem _ _ hi,rowSyntax_iff] at h

theorem case_nonzero_size {P : Pat} (v : Valid P) (nonzero : Raw.case P≠.zero) : 2<P.length := by
  have lo := v.base_len
  by_contra b
  have e : P.length=2 := by omega
  exact nonzero (by simp [Raw.case,e])

theorem M_exists {P : Pat} (c : Raw.case P=.M) : ∃ Q,M P=some Q := by
  have ok : copied P≠none := by
    intro h
    by_cases e : P.length=2 <;> simp [Raw.case,e,h] at c
  cases h : copied P with
  | none => contradiction
  | some Q => exact ⟨_,by unfold M; rw [h]; rfl⟩

theorem required_valid_call {P : Pat} (v : Valid P) {i : ℕ} (need : needs P i) :
    ∃ Q,rawStep P i=some Q ∧ Valid Q := by
  cases c : Raw.case P with
  | zero => simp [needs,c] at need
  | del =>
    have h : i=0 := by simpa [needs,c] using need
    exact ⟨P.dropLast,by simp [rawStep,c,h],v.dropLast (case_nonzero_size v (by simp [c]))⟩
  | successor =>
    have h : i=0 := by simpa [needs,c] using need
    exact ⟨P.dropLast,by simp [rawStep,c,h],v.dropLast (case_nonzero_size v (by simp [c]))⟩
  | M =>
    have h : i=0 := by simpa [needs,c] using need
    obtain ⟨Q,e⟩ := M_exists c
    exact ⟨Q,by simp [rawStep,c,h,e],M_valid v e⟩
  | limit =>
    obtain ⟨Q,e,vQ⟩ := limit_E_total v c (i+1)
    exact ⟨Q,by simpa only [rawStep,c] using e,vQ⟩

theorem successful_needs {P Q : Pat} {i : ℕ} (h : rawStep P i=some Q) : needs P i := by
  cases c : Raw.case P <;> simp [rawStep,needs,c] at h ⊢
  all_goals exact h.1

theorem raw_call_valid {P Q : Pat} (v : Valid P) {i : ℕ} (step : rawStep P i=some Q) : Valid Q := by
  obtain ⟨R,e,h⟩ := required_valid_call v (successful_needs step)
  exact (Option.some.inj (e.symm.trans step)) ▸ h

theorem valid_walk {P Q : Pat} (v : Valid P) (indices : List ℕ)
    (move : walk rawStep P indices=some Q) : Valid Q := by
  induction indices generalizing P with
  | nil => cases Option.some.inj move; exact v
  | cons i is ih =>
    obtain ⟨R,e,rest⟩ := Option.bind_eq_some_iff.mp move
    exact ih (raw_call_valid v e) rest

theorem acc_valid_checked {P : Pat} (acc : Acc (StepR rawStep) P) (v : Valid P) :
    Acc (StepR checkedStep) (some P) := by
  induction acc with
  | intro P _ ih =>
    refine .intro _ ?_
    rintro Q ⟨i,move⟩
    by_cases need : needs P i
    · obtain ⟨R,e,valid⟩ := required_valid_call v need
      have endAt : some R=Q := by simpa [checkedStep,need,e] using move
      rw [←endAt]
      exact ih R ⟨i,e⟩ valid
    · simp [checkedStep,need] at move

theorem ranked_iff_acc {P : Pat} (v : Valid P) : Ranked P ↔ Acc (StepR rawStep) P := by
  exact ⟨fun ⟨_,r⟩=>raw_calls_accessible r,
    fun acc=>accessible_checked_rank (acc_valid_checked acc v)⟩

theorem ranked_iff_literal_order {P : Pat} (v : Valid P) :
    Ranked P ↔ WellFounded (fun a b : {s : List ℕ // Live rawStep P s}=>KB a.1 b.1) :=
  (ranked_iff_acc v).trans ⟨kb_wellFounded,kb_forces_accessible⟩

theorem universal_literal_order_iff :
    WellFounded AddressLT ↔ ∀ P,Valid P→Ranked P := by
  constructor
  · intro h P v
    have acc : Acc (StepR universalStep) none := kb_forces_accessible h
    have en : startPattern (Encodable.encode P)=some P := by
      simp [startPattern,valid_iff_syntax.mp v]
    have sub : Acc (StepR universalStep) (some P) :=
      acc.inv ⟨Encodable.encode P,by simp [universalStep,rootStep,en]⟩
    exact (ranked_iff_acc v).mpr (root_descend sub)
  · intro all
    exact universal_wellFounded (fun P h=>all P (valid_iff_syntax.mpr h))

end LogicUnity.CrossRepo.RawBLPWellFormed
