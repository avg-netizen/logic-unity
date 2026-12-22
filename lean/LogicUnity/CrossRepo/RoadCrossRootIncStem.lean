import LogicUnity.CrossRepo.RoadCrossRootIncInner
import LogicUnity.CrossRepo.NormalizedCoverings
import LogicUnity.CrossRepo.RawStablePrefixAccess

/-!
# CROSS-ROOT: a valid ranked tape that does not start with the stem reaches a deletion

The first three rows of a tape are kept by every call as long as the tape has at least four
rows (the third row, unless it is the leaf row, is not suitable for completion, so no
completion touches it). Following any ranked tape down to three rows, the third row must be
the leaf row, or the three-row tape is a deletion case or a transient case that leads on to a
tape with another non-leaf third row.

* `third_row`, `three_tapes`: the seven valid third rows.
* `third_kept`: every call of a tape with at least four rows keeps its first three rows.
* `stem_or_del`: a valid ranked tape with at least three rows that does not start with the
  stem reaches a deletion case.
* `noDel_stem`, `third_shape_junk`: so a valid ranked tape without deletions starts with the
  stem, and every target in the third shape of `limit_split` reaches a deletion.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawStablePrefixAccess RawPersistentPrefix RawOrderedCopy
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The seven valid third rows. -/
def sevenRows : List (Row × ℕ) :=
  [([0,3,4],1),([1,3,4],1),([2,3,4],1),([0,1,3,4],1),([0,2,3,4],1),([1,2,3,4],1),
    ([0,1,2,3,4],2)]

theorem third_row {r : Row × ℕ} (v : Valid (base ++ [r])) : r ∈ sevenRows := by
  have row : RowAt 3 r := v.rows 2 (by simp [base])
  have inc : r.1.Pairwise (· < ·) := row.increasing
  have sub : r.1 ⊆ [0,1,2,3,4] := by
    intro x hx
    have le := row.entry_le hx
    have c : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl <;> simp
  have sl : List.Sublist r.1 [0,1,2,3,4] :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset inc.nodup sub) inc (by decide)
  have m1 : r.1 ∈ ([0,1,2,3,4] : List ℕ).sublists := List.mem_sublists.mpr sl
  have l5 : r.1.length ≤ 5 := sl.length_le
  have m2 : r.2 ∈ List.range 4 := List.mem_range.mpr (by
    have := row.step_fits
    omega)
  have key : ∀ t ∈ ([0,1,2,3,4] : List ℕ).sublists, ∀ l ∈ List.range 4,
      OmegaLinedSeeds.patternSyntax (base ++ [(t,l)]) = true → (t,l) ∈ sevenRows := by decide
  exact key r.1 m1 r.2 m2 (valid_iff_syntax.mp v)

theorem three_tapes {P : Pat} (v : Valid P) (l : P.length = 3) :
    ∃ r ∈ sevenRows, P = base ++ [r] := by
  obtain ⟨D,rfl⟩ := v.starts
  have dl : D.length = 1 := by
    rw [List.length_append] at l
    have : base.length = 2 := rfl
    omega
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp dl
  exact ⟨r,third_row v,rfl⟩

/-- The six three-row tapes other than the stem. -/
theorem six_facts : ∀ r ∈ sevenRows, r ≠ ([0,1,2,3,4],2) →
    Raw.case (base ++ [r]) ≠ .successor ∧ Raw.case (base ++ [r]) ≠ .limit ∧
    (M (base ++ [r])).all (fun Q => decide (¬ stem <+: Q) && decide (3 ≤ Q.length)) = true ∧
    (∀ x ∈ base ++ [r], suitable x.1 = false) := by decide

theorem not_stem_row {r : Row × ℕ} (ns : ¬ stem <+: base ++ [r]) : r ≠ ([0,1,2,3,4],2) := by
  rintro rfl
  exact ns (List.prefix_refl _)

theorem take_drop_prefix {P : Pat} (l : 4 ≤ P.length) : P.take 3 <+: P.dropLast :=
  List.prefix_of_prefix_length_le (List.take_prefix 3 P) (List.dropLast_prefix P) (by
    rw [List.length_take,List.length_dropLast]
    omega)

/-- **Every call of a tape with at least four rows keeps its first three rows**, when the
tape does not start with the stem. -/
theorem third_kept {P Q : Pat} {i : ℕ} (v : Valid P) (l : 4 ≤ P.length) (ns : ¬ stem <+: P)
    (st : rawStep P i = some Q) : P.take 3 <+: Q := by
  have td := take_drop_prefix l
  cases hc : Raw.case P with
  | zero => simp [rawStep,hc] at st
  | del =>
    simp only [rawStep,hc] at st
    split_ifs at st
    obtain rfl := Option.some.inj st
    exact td
  | successor =>
    simp only [rawStep,hc] at st
    split_ifs at st
    obtain rfl := Option.some.inj st
    exact td
  | limit =>
    simp only [rawStep,hc] at st
    exact td.trans (LogicUnity.CrossRepo.NormalizedCoverings.E_prefix st)
  | M =>
    simp only [rawStep,hc] at st
    split_ifs at st
    unfold M at st
    obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp st
    have keep : P.take 3 <+: C := td.trans (copied_preserves cp)
    have bp : base <+: P.take 3 :=
      List.prefix_of_prefix_length_le v.starts (List.take_prefix 3 P) (by
        rw [List.length_take]
        have : base.length = 2 := rfl
        omega)
    have v3 : Valid (P.take 3) := v.prefix bp (List.take_prefix 3 P)
    have l3 : (P.take 3).length = 3 := by
      rw [List.length_take]
      omega
    obtain ⟨r,mr,e3⟩ := three_tapes v3 l3
    have nr : r ≠ ([0,1,2,3,4],2) := by
      refine not_stem_row fun h => ns ?_
      rw [← e3] at h
      exact h.trans (List.take_prefix 3 P)
    have nosuit := (six_facts r mr nr).2.2.2
    rw [← e3] at nosuit
    have stU : Stable (P.take 3) := by
      intro tail x hx s
      rw [nosuit x hx] at s
      cases s
    refine protected_fold_prefix stU keep _ ?_
    intro j mem inside
    have c := List.mem_filter.mp mem
    have good : suitable (C.getD j ([],0)).1 = true := c.2
    have jd : j < C.length := inside.trans_le keep.length_le
    rw [List.getD_eq_getElem _ _ jd] at good
    have same : (P.take 3)[j] = C[j] := keep.getElem inside
    rw [List.getD_eq_getElem _ _ inside,same]
    exact good

/-- One step of the descent. -/
theorem descend {P Q : Pat} (v : Valid P) (l : 3 ≤ P.length) (ns : ¬ stem <+: P)
    (nd : Raw.case P ≠ .del) (st : rawStep P 0 = some Q)
    (hQ : Valid Q → 3 ≤ Q.length → ¬ stem <+: Q → ∃ Q', Reaches Q Q' ∧ Raw.case Q' = .del) :
    ∃ Q', Reaches P Q' ∧ Raw.case Q' = .del := by
  have vQ := raw_call_valid v st
  have facts : 3 ≤ Q.length ∧ ¬ stem <+: Q := by
    by_cases l4 : 4 ≤ P.length
    · have keep := third_kept v l4 ns st
      have l3 : (P.take 3).length = 3 := by
        rw [List.length_take]
        omega
      refine ⟨l3 ▸ keep.length_le,fun s => ns ?_⟩
      exact (List.prefix_of_prefix_length_le s keep (by rw [l3]; rfl)).trans
        (List.take_prefix 3 P)
    · obtain ⟨r,mr,rfl⟩ := three_tapes v (by omega)
      obtain ⟨f1,f2,f3,_⟩ := six_facts r mr (not_stem_row ns)
      cases hc : Raw.case (base ++ [r]) with
      | zero => simp [rawStep,hc] at st
      | del => exact absurd hc nd
      | successor => exact absurd hc f1
      | limit => exact absurd hc f2
      | M =>
        have st' : M (base ++ [r]) = some Q := by simpa [rawStep,hc] using st
        rw [st'] at f3
        have h : ¬ stem <+: Q ∧ 3 ≤ Q.length := by simpa using f3
        exact ⟨h.2,h.1⟩
  obtain ⟨Q',rq,cq⟩ := hQ vQ facts.1 facts.2
  exact ⟨Q',(Reaches.call ⟨0,st⟩).trans rq,cq⟩

/-- **A valid ranked tape with at least three rows that does not start with the stem reaches
a deletion case.** -/
theorem stem_or_del {P : Pat} {x : O} (r : HasRankRaw P x) :
    Valid P → 3 ≤ P.length → ¬ stem <+: P → ∃ Q, Reaches P Q ∧ Raw.case Q = .del := by
  induction r with
  | zero c =>
    intro _ l _
    have := LogicUnity.CrossRepo.NormalizedCoverings.case_zero_length c
    omega
  | del c _ _ => exact fun _ _ _ => ⟨_,.refl _,c⟩
  | succ c _ ih =>
    intro v l ns
    exact descend v l ns (by rw [c]; decide) (by simp [rawStep,c]) ih
  | lim f q c e _ ih =>
    intro v l ns
    exact descend v l ns (by rw [c]; decide) (by simp [rawStep,c,e 0]) (ih 0)
  | trans c m _ ih =>
    intro v l ns
    exact descend v l ns (by rw [c]; decide) (by simp [rawStep,c,m]) ih

/-- A valid ranked tape with no deletion in its cone starts with the stem. -/
theorem noDel_stem {P : Pat} (v : Valid P) (rk : Ranked P) (l : 3 ≤ P.length) (nd : NoDel P) :
    stem <+: P := by
  by_contra ns
  obtain ⟨x,r⟩ := rk
  obtain ⟨Q,rq,cq⟩ := stem_or_del r v l ns
  exact nd rq cq

/-- **The third shape of `limit_split` consists of tapes that reach a deletion.** A target
that does not start with the stem is not a root tape, hence the endpoint of no chain walk. -/
theorem third_shape_junk {P : Pat} {x : O} (tg : Target P x) (l : 3 ≤ P.length)
    (ns : ¬ stem <+: P) : (∃ Q, Reaches P Q ∧ Raw.case Q = .del) ∧ ¬ Root P := by
  have h := stem_or_del tg.2.1 tg.1 l ns
  refine ⟨h,fun rt => ?_⟩
  obtain ⟨Q,rq,cq⟩ := h
  exact rt.free rq cq

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.third_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.third_kept
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stem_or_del
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.noDel_stem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.third_shape_junk
