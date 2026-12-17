import LogicUnity.CrossRepo.Wilken2021W52TrackingChain

namespace LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain

noncomputable section

def virtualRefs (r : Grid) (i : ℕ) : List O :=
  match (signature r).find? (fun m => m.1 == i) with
  | none => []
  | some m => segPrefix m.2.1 m.2.2

def rowRefs (r : Grid) (i j : ℕ) : List O := ((rowAt r i).take j).map tEnd

/-- One-based addresses. The rank guard is redundant at all real unit
addresses, by W49.unit_address_earlier. -/
def rs (r : Grid) (i j : ℕ) : List O :=
  match i with
  | 0 => []
  | i+1 =>
    let u := (unit r (i+1)).address
    let base := if u.2 = 0 then virtualRefs r u.1
      else if u.1 < i+1 then rs r u.1 u.2 else []
    base ++ rowRefs r (i+1) j
termination_by i
decreasing_by
  simp_wf
  rename_i _ hL
  change (unit r (i+1)).address.1 < i+1 at hL
  omega

theorem unit_column_pos_row_lt (r : Grid) {i : ℕ} (hi : 1≤ i)
    (h : (unit r i).address.2 ≠ 0) : (unit r i).address.1 < i := by
  have E := Prod.Lex.toLex_lt_toLex.1 (unit_address_earlier r i hi)
  cases E with
  | inl l => exact l
  | inr s =>
    have k : (unit r i).address.2 < 1 := s.2
    omega

theorem rs_named (r : Grid) {i : ℕ} (hi : 1≤ i) (j : ℕ)
    (h : (unit r i).address.2 ≠ 0) :
    rs r i j = rs r (unit r i).address.1 (unit r i).address.2 ++ rowRefs r i j := by
  cases i with
  | zero => omega
  | succ i =>
    rw [rs]
    rw [if_neg h,if_pos (unit_column_pos_row_lt r hi h)]

theorem rs_virtual (r : Grid) {i : ℕ} (hi : 1≤ i) (j : ℕ)
    (h : (unit r i).address.2 = 0) :
    rs r i j = virtualRefs r (unit r i).address.1 ++ rowRefs r i j := by
  cases i with
  | zero => omega
  | succ i =>
    rw [rs]
    rw [if_pos h]

/-- Def. 3.74(2). On a new row, recurse on the last address of the preceding
row; that means the reference, not the evaluation address itself. -/
def ref (r : Grid) : ℕ → ℕ → Pos
  | 0,_ => (1,0)
  | 1,j => (1,j-1)
  | i+2,j => if j≤1 then ref r (i+1) (rowAt r (i+1)).length else (i+2,j-1)

def ers (r : Grid) (i j : ℕ) : List O :=
  let p := ref r i j
  if p = (1,0) then [] else rs r p.1 p.2

theorem ref_row_le (r : Grid) {i : ℕ} (h : 1≤ i) (j : ℕ) : (ref r i j).1 ≤ i := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ k =>
      rw [ref]
      split
      · exact (ih (by omega) _).trans (by omega)
      · rfl

theorem ref_earlier (r : Grid) {i j : ℕ} (h : 1≤ i) (k : 1≤ j) :
    toLex (ref r i j) < toLex ((i,j) : Pos) := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      apply Prod.Lex.toLex_lt_toLex.2
      exact .inr ⟨rfl,by change j-1< j; omega⟩
    | succ i =>
      rw [ref]
      split
      · apply Prod.Lex.toLex_lt_toLex.2
        exact .inl ((ref_row_le r (i := i+1) (by omega) _).trans_lt (by omega))
      · apply Prod.Lex.toLex_lt_toLex.2
        exact .inr ⟨rfl,by omega⟩

theorem ref_skips_singleton (r : Grid) {i : ℕ}
    (w : (rowAt r (i+1)).length=1) :
    ref r (i+2) 1 = ref r (i+1) 1 := by rw [ref,if_pos le_rfl,w]

theorem ers_row_entry (r : Grid) {i j : ℕ} (hi : 1≤ i) (hj : 1≤ j) :
    ers r i (j+1) = rs r i j := by
  cases i with
  | zero => omega
  | succ i =>
    have ref_eq : ref r (i+1) (j+1) = (i+1,j) := by
      cases i with
      | zero => simp [ref]
      | succ i =>
        have hj' : ¬ j+1≤1 := by omega
        simp [ref,hj']
    have ne : ((i+1,j):Pos) ≠ (1,0) := by
      intro e
      have e' := congrArg Prod.snd e
      simp at e'
      omega
    rw [ers,ref_eq,if_neg ne]

private abbrev E : O := ε_ ω
private theorem Eend : tEnd E = E :=
  tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'
private theorem E1 : (1:O) < E := one_lt_omega0.trans (omega0_lt_epsilon ω)
private theorem Ei : E < infOp 1 :=
  LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl

theorem corrected_rs_root : rs correctedSample 1 1 = [E] := by
  have hI : (initialSegment correctedSample).1=0 := by
    change (upsilonSeg E).1=0
    rw [upsilonSeg_eq_zero_iff.2 (Ei.trans_eq upsilon_one.symm)]
  have h : ¬(candidates correctedSample 1).Nonempty := by
    rintro ⟨b,h⟩
    have q : toLex (ofLex b) ∈ candidates correctedSample 1 := h
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 q
    omega
  have u : (unit correctedSample 1).address.2=0 := by
    rw [unit_virtual h,core_fallback_unit hI]
  rw [rs_virtual _ le_rfl _ u]
  simp only [virtualRefs,core_no_segment_marks hI,List.find?_nil,List.nil_append]
  change [tEnd E]=[E]
  rw [Eend]

theorem corrected_ref_triplet :
    ers correctedSample 1 1=[] ∧
    ers correctedSample 1 2=[E] ∧
    ers correctedSample 2 1=[E] := by
  have R : ers correctedSample 1 2=[E] :=
    (ers_row_entry _ le_rfl le_rfl).trans corrected_rs_root
  have F : ref correctedSample 2 1=(1,1) := by
    change ref correctedSample 1 2=(1,1)
    rfl
  refine ⟨?_,R,?_⟩
  · rfl
  · rw [ers,F,if_neg (by decide : ((1,1):Pos)≠(1,0))]
    exact corrected_rs_root

theorem corrected_final_isRelativized : ers correctedSample 2 1≠[] := by
  rw [corrected_ref_triplet.2.2]
  simp

end
end LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences

open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
#print axioms unit_column_pos_row_lt
#print axioms rs_named
#print axioms rs_virtual
#print axioms ref_earlier
#print axioms ref_skips_singleton
#print axioms ers_row_entry
#print axioms corrected_rs_root
#print axioms corrected_ref_triplet
#print axioms corrected_final_isRelativized
