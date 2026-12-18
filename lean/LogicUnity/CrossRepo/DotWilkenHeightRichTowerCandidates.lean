import LogicUnity.CrossRepo.DotWilkenHeightMaxMuTower
import LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment

namespace LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
open Ordinal Wilken2021
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
open Wilken2021W26PrincipalComponents (eval kappa_closed_upper kappa_fixes_upsilon)
open Wilken2021W89PrincipalGridRecognition (tracking_prefix_ts)
open Wilken2021W90CountablePrincipalAssignment (countable_principal_assignment)

private theorem Wrow_of_reference {s : List O} {z : O} (R : RefEnd 1 s z) : IsLamTS 0 s := by
  have RS : IsLamRS 0 s := by
    refine ⟨.inl rfl,0,s,by simp [segPrefix],.inr ⟨z,?_⟩⟩
    simpa [upsilon_zero] using R
  exact lamRS_to_TS RS R.ne_nil

private theorem reference_members_bounded {s : List O} {z : O} (R : RefEnd 1 s z) :
    ∀ x∈s,x<oneInf stdΩ := by
  intro x H
  rw [←infOp_one]
  exact (R.facts.2.2.2.2 x H).2

private theorem tower_row_prefix_lt_W {s : List O} (H : IsLamTS 0 s)
    (S : ∀ x∈s,x<oneInf stdΩ) (ne : s≠[]) : eval s<oneInf stdΩ := by
  have Wp : IsAddPrincipal (upsilon 1) := epsP₁₉ (by change ω^upsilon 1=upsilon 1; simpa only [zero_add] using upsilon_succ_eps 0)
  have Wt : IsExtTS [upsilon 1] :=
    ⟨0,.inl rfl,_,Wp,.inl ⟨rfl,(upsilon_strictMono zero_lt_one).le,by simp⟩⟩
  have Wel : eval [upsilon 1]=oneInf stdΩ := by
    have e := kappa_closed_upper (l:=0) (.inl rfl) 0
    rw [kappa_fixes_upsilon] at e
    simpa [segPrefix,upsilon_one_eq] using e
  have X : SeqLexLT s [upsilon 1] := by
    cases s with
    | nil => exact (ne rfl).elim
    | cons x p =>
      apply List.Lex.rel
      exact (S x (by simp)).trans_eq upsilon_one_eq.symm
  exact (((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0,H⟩ Wt).1 X).trans_eq Wel

theorem wilken_tower_candidate_vertices (n : ℕ) :
    ∃ s : List O, ∃ f : Fin n→O,
      s.length=n+1 ∧ StrictMono f ∧
      (∀ i, f i<oneInf stdΩ ∧ IsAddPrincipal (f i) ∧ tsExt (f i)=s.take (i.val+2)) := by
  obtain ⟨s,z,len,R⟩ := unbounded_wilken_mu_reference_families n
  have H := Wrow_of_reference R
  let f : Fin n→O := fun j=>eval (s.take (j.val+2))
  have jle (j : Fin n) : j.val+2≤s.length := by rw [len]; omega
  have jrow (j : Fin n) : IsLamTS 0 (s.take (j.val+2)) := tracking_prefix_ts H (by omega) (jle j)
  have jne (j : Fin n) : s.take (j.val+2)≠[] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_take,min_eq_left (jle j)]
    omega
  refine ⟨s,f,len,?_,?_⟩
  · intro i j ij
    have lt : i.val+2<j.val+2 := Nat.add_lt_add_right ij 2
    let xs := s.take (j.val+2)
    let p := xs.take (i.val+2)
    let d := xs.drop (i.val+2)
    have Ed : p++d=xs := List.take_append_drop _ _
    have Ep : p=s.take (i.val+2) := by simp [p,xs,List.take_take,Nat.min_eq_left lt.le]
    have dn : d≠[] := by
      apply List.ne_nil_of_length_pos
      simpa [d,xs,List.length_take,min_eq_left (jle j)] using lt
    change eval (s.take (i.val+2))<eval xs
    apply ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0,jrow i⟩ ⟨0,jrow j⟩).1
    change SeqLexLT (s.take (i.val+2)) xs
    rw [←Ep,←Ed]
    exact SeqLexLT.of_prefix _ dn
  · intro i
    have J := jrow i
    have A := reference_members_bounded R
    refine ⟨tower_row_prefix_lt_W J (fun x h=>A x (List.mem_of_mem_take h)) (jne i),?_,?_⟩
    · exact Wilken2021W25Evaluator.evalO_isAddPrincipal _
    · exact (Wilken2021W25Evaluator.repaired_thm336).2.1 _ ⟨0,J⟩

/-- The vertices have actual one-row arithmetic tracking assignments,
not just localization length. The native row-two comparison is not
asserted here. -/
theorem wilken_tower_candidate_tracking (n : ℕ) :
    ∃ s : List O, ∃ f : Fin n→O, StrictMono f ∧
      (∀ i, f i<oneInf stdΩ ∧ ∃ c : Wilken2021W48IndexSegmentation.IndexChain,
        c.rows=[s.take (i.val+2)] ∧ Wilken2021W52TrackingChain.Tracking c ∧
          Wilken2021W54TrackingEvaluation.value Wilken2021W86CanonicalTrackingOperators.countableOps c.rows=f i) := by
  obtain ⟨s,f,_,F,H⟩ := wilken_tower_candidate_vertices n
  refine ⟨s,f,F,?_⟩
  intro i
  obtain ⟨W,P,T⟩ := H i
  refine ⟨W,?_⟩
  obtain ⟨c,C,Q,E⟩ := countable_principal_assignment P (W.trans (oneInf_lt stdLadder) |>.trans_eq stdΩ_one)
  exact ⟨c,C.trans (congrArg (fun x=>[x]) T),Q,E⟩


/-- The only native clause needed by this Rich route is positive and
only about adjacent prefixes in the bounded, one-row µ-tower family. -/
def NativeTowerPrefixStep (R : OriginalProblems.Patterns.Rows) : Prop :=
  ∀ n (i : Fin n) (h : i.val+1<n),
  let s := muTowerReference 1 (n+1)
  R 2 (eval (s.take (i.val+2))) (eval (s.take (i.val+2+1)))

theorem native_rich_of_tower_prefix_steps {R : OriginalProblems.Patterns.Rows} (hR : OriginalProblems.Patterns.presents (·≤2) false R)
    (step : NativeTowerPrefixStep R) : RoadmapHeight.Rich R (oneInf stdΩ) := by
  intro n np
  let s := muTowerReference 1 (n+1)
  let f : Fin n→O := fun j=>eval (s.take (j.val+2))
  have len : s.length=n+1 := muTowerReference_length _ _
  obtain ⟨z,Rf⟩ := muTowerReference_valid 1 (.inl rfl) n
  have H := Wrow_of_reference Rf
  have jle (j : Fin n) : j.val+2≤s.length := by rw [len]; omega
  have jrow (j : Fin n) : IsLamTS 0 (s.take (j.val+2)) := tracking_prefix_ts H (by omega) (jle j)
  have jne (j : Fin n) : s.take (j.val+2)≠[] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_take,min_eq_left (jle j)]
    omega
  refine ⟨f,?_,?_,?_⟩
  · intro i j ij
    have lt : i.val+2<j.val+2 := Nat.add_lt_add_right ij 2
    let xs := s.take (j.val+2)
    let p := xs.take (i.val+2)
    let d := xs.drop (i.val+2)
    have Ed : p++d=xs := List.take_append_drop _ _
    have Ep : p=s.take (i.val+2) := by simp [p,xs,List.take_take,Nat.min_eq_left lt.le]
    have dn : d≠[] := by
      apply List.ne_nil_of_length_pos
      simpa [d,xs,List.length_take,min_eq_left (jle j)] using lt
    change eval (s.take (i.val+2))<eval xs
    apply ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0,jrow i⟩ ⟨0,jrow j⟩).1
    change SeqLexLT (s.take (i.val+2)) xs
    rw [←Ep,←Ed]
    exact SeqLexLT.of_prefix _ dn
  · intro i
    exact tower_row_prefix_lt_W (jrow i) (fun x h=>reference_members_bounded Rf x (List.mem_of_mem_take h)) (jne i)
  · have H (i : Fin n) : ∀ j : ℕ, ∀ h : j<n, i.val≤j → R 2 (f i) (f ⟨j,h⟩) := by
      intro j
      induction j with
      | zero =>
        intro h le
        have E : i=⟨0,h⟩ := Fin.ext (le_antisymm le zero_le)
        rw [E]
        exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
      | succ j ih =>
        intro hj le
        by_cases eq : i.val=j+1
        · have E : i=⟨j+1,hj⟩ := Fin.ext eq
          rw [E]
          exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
        · have ij : i.val≤j := by omega
          have jn : j<n := by omega
          exact Proofs.N61.presented_row_trans hR le_rfl (ih jn ij) (step n ⟨j,jn⟩ hj)
    intro i j ij
    exact H i j.val j.isLt ij

#print axioms wilken_tower_candidate_vertices
#print axioms wilken_tower_candidate_tracking
#print axioms native_rich_of_tower_prefix_steps
end LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
