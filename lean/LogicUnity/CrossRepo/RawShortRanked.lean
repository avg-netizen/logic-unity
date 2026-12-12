import LogicUnity.Lanes.AstraA7.Moving

/-! A-R737 in canonical form. Every valid pattern whose rows have at most
four entries has a rank, as a corollary of `AstraA7.thin_ranked`; and one
arbitrary row may be placed on top of such a pattern, since each literal
call on the result returns a pattern whose rows again have at most four
entries. This module replaces the parallel encoding of `RawShortWords` and
`RawShortEncoding`, on which it does not depend. -/
namespace LogicUnity.CrossRepo.RawShortRanked

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy
open LogicUnity.CrossRepo.RawMacroLeaves RawTransientClosure RawAffineTransient
open LogicUnity.CrossRepo.RawCallOrder (rawStep StepR)
open LogicUnity.Lanes.AstraA7 (Short Thin thin_ranked)

/-- A valid row with at most four entries is a triple or a four-entry row of step 1. -/
theorem rowAt_short {i : ℕ} {r : Row×ℕ} (R : RowAt i r) (h : r.1.length≤ 4) : Short r := by
  obtain ⟨s,l⟩ := r
  have n : 3≤ s.length := R.nontrivial
  have st : StepAllowed s.length l := R.step
  change s.length≤ 4 at h
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,s⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at n h st <;> try omega
  · have l1 : l=1 := by unfold StepAllowed at st; omega
    exact .inl ⟨a,b,c,by rw [l1]⟩
  · have l1 : l=1 := by unfold StepAllowed at st; omega
    exact .inr ⟨a,b,c,d,by rw [l1]⟩

theorem valid_thin {P : Pat} (v : Valid P) (h : ∀ r∈P,r.1.length≤ 4) : Thin P := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  exact rowAt_short (v.rows i hi) (h _ hr)

/-- Canonical form of A-R737, derived from `AstraA7.thin_ranked`. -/
theorem short_patterns_ranked : ∀ P : Pat, Valid P → (∀ r ∈ P, r.1.length ≤ 4) → Ranked P :=
  fun _ v h=>thin_ranked v (valid_thin v h)

/-! ### Row lengths under the literal calls -/

theorem copies_rows {a n : ℕ} {B : Pat} (hB : ∀ r∈B,r.1.length≤ n) (k : ℕ) :
    ∀ r∈copies a B k,r.1.length≤ n := by
  induction k with
  | zero => intro r hr; simp [copies] at hr
  | succ k ih =>
    intro r hr
    rw [copies,List.mem_append] at hr
    rcases hr with hr|hr
    · exact ih r hr
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      simpa only [mapRow,List.length_map] using hB s hs

/-- The rows of `P.Copied` are no longer than the rows below the last row of `P`:
the copied interval ends at or before the last row, and `ap` keeps the length. -/
theorem copied_rows {P C : Pat} {n : ℕ} (v : Valid P) (hc : copied P=some C)
    (hP : ∀ r∈P.dropLast,r.1.length≤ n) : ∀ r∈C,r.1.length≤ n := by
  unfold copied at hc
  split at hc
  · contradiction
  rename_i len
  have size : 2<P.length := by have := v.base_len; omega
  have idx : P.length-1<P.length := by omega
  have e : P.getLast?=some P[P.length-1] := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem idx]
  have tag : RowAt P.length P[P.length-1] := by
    convert v.rows (P.length-1) idx using 1; omega
  rw [e] at hc
  generalize P[P.length-1]=r at tag hc
  change copiedWith P r.1 r.2=some C at hc
  have bound := cuts tag
  change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
    (optMap (remap r) (spanRows P r)).map (P.dropLast++·))=some C at hc
  split at hc
  · contradiction
  rename_i ok
  have pos : 0<cutLo r := by
    by_contra h
    exact ok (Or.inr (by omega))
  cases mapE : optMap (remap r) (spanRows P r) with
  | none => simp [mapE] at hc
  | some D =>
    have eq : P.dropLast++D=C := by simpa [mapE] using hc
    subst eq
    have rel := optMap_rel _ mapE
    have sl := span_length pos bound.2
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hP x hx
    · obtain ⟨k,kc,rfl⟩ := List.getElem_of_mem hx
      have ks : k<(spanRows P r).length := by rw [rel.length_eq]; exact kc
      obtain ⟨ki,se⟩ := span_get k ks
      have hm := rel.get ks kc
      change remap r (spanRows P r)[k]=some D[k] at hm
      rw [se] at hm
      have jd : cutLo r-1+k<P.dropLast.length := by rw [List.length_dropLast]; omega
      have src := hP _ (List.getElem_mem jd)
      rw [List.getElem_dropLast] at src
      unfold remap at hm
      cases img : ap P[cutLo r-1+k].1 r.1 r.2 with
      | none => simp [img] at hm
      | some s =>
        have eqR : (s,P[cutLo r-1+k].2)=D[k] := by simpa [img] using hm
        have same := ap_length img
        rw [←eqR]
        change s.length≤ n
        omega

theorem short_not_suitable {s : Row} (h : s.length≤ 4) : suitable s≠true := by
  intro su
  simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at su
  omega

/-- Every literal call on a valid pattern returns a pattern whose rows are no longer
than four entries, as soon as the rows below the last row are. -/
theorem call_rows {P Q : Pat} {m : ℕ} (v : Valid P) (h : ∀ r∈P.dropLast,r.1.length≤ 4)
    (step : rawStep P m=some Q) : ∀ r∈Q,r.1.length≤ 4 := by
  cases c : Raw.case P with
  | zero => exact (step_zero c step).elim
  | del => obtain rfl := step_del c step; exact h
  | successor => obtain rfl := step_succ c step; exact h
  | limit =>
    obtain ⟨Y,a,rfl,a3,aY⟩ := limit_node v c
    rw [List.dropLast_concat] at h
    have run := node_step v a3 aY m
    rw [step] at run
    obtain rfl := Option.some.inj run
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact h r (List.mem_of_mem_take hr)
    · exact copies_rows (fun s hs=>h s (List.mem_of_mem_drop hs)) _ r hr
  | M =>
    cases hc : copied P with
    | none =>
      by_cases e : P.length=2 <;> simp [Raw.case,e,hc] at c
    | some C =>
      have rows := copied_rows v hc h
      have hM : M P=some C :=
        M_of_triv hc (fun r hr su=>(short_not_suitable (rows r hr) su).elim)
      obtain rfl := step_M c hM step
      exact rows

/-- One arbitrary row on top of a short pattern. -/
theorem short_prefix_ranked : ∀ P : Pat, Valid P → (∀ r ∈ P.dropLast, r.1.length ≤ 4) → Ranked P := by
  intro P v h
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨m,step⟩
  have vQ : Valid Q := raw_call_valid v step
  exact (ranked_iff_acc vQ).mp (short_patterns_ranked Q vQ (call_rows v h step))

/-! ### Controls

Six two-row patterns from the census: a triple or a four-entry row over the base,
then one longer row. -/

theorem control_1 : Ranked (base++[([2,3,4],1),([0,1,3,4,5],2)]) :=
  short_prefix_ranked _ (valid_iff_syntax.mpr (by decide)) (by decide)

theorem control_2 : Ranked (base++[([2,3,4],1),([0,1,2,3,4,5],3)]) :=
  short_prefix_ranked _ (valid_iff_syntax.mpr (by decide)) (by decide)

theorem control_3 : Ranked (base++[([2,3,4],1),([0,1,2,3,4,5],2)]) :=
  short_prefix_ranked _ (valid_iff_syntax.mpr (by decide)) (by decide)

theorem control_4 : Ranked (base++[([0,1,3,4],1),([0,1,3,4,5],2)]) :=
  short_prefix_ranked _ (valid_iff_syntax.mpr (by decide)) (by decide)

theorem control_5 : Ranked (base++[([0,1,3,4],1),([0,1,2,3,4,5],3)]) :=
  short_prefix_ranked _ (valid_iff_syntax.mpr (by decide)) (by decide)

theorem control_6 : Ranked (base++[([0,1,3,4],1),([0,1,2,3,4,5],2)]) :=
  short_prefix_ranked _ (valid_iff_syntax.mpr (by decide)) (by decide)

end LogicUnity.CrossRepo.RawShortRanked

#print axioms LogicUnity.CrossRepo.RawShortRanked.short_patterns_ranked
#print axioms LogicUnity.CrossRepo.RawShortRanked.short_prefix_ranked
