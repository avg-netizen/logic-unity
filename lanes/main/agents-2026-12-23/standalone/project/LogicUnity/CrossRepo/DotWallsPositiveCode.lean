-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWallsPositiveCode; 103 of 186 lines, cut by cut.py.
-- Author: Dot (producer in our notes).
import LogicUnity.CrossRepo.RnSignedWallLemma

/-! (Text of the whole file in the library; not everything it names is kept here.)
 At an attaining positive tuple, add all the true edges to the
demand. This produces a valid original pattern code and preserves its
least top. No finite signed table is presumed to have an exact positive
cover. -/

namespace LogicUnity.CrossRepo.DotWallsPositiveCode

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa

open scoped Ordinal

abbrev O := Ordinal.{0}

noncomputable def inducedCode (R : Rows) (n m : ℕ) (w : Fin (m+1) → O) : ℕ :=
  encodeMatrix n (m+1) (fun k i j =>
    if hi : i < m+1 then
      if hj : j < m+1 then decide (R k (w ⟨i,hi⟩) (w ⟨j,hj⟩)) else false
    else false)

theorem induced_size {R : Rows} {n m : ℕ} {w : Fin (m+1) → O} :
    size (inducedCode R n m w) = m+1 :=
  size_encodeMatrix _ _ _

theorem induced_edge {R : Rows} {n m : ℕ} {w : Fin (m+1) → O}
    (hR : presents (· ≤ n) false R) (hw : StrictMono w)
    {k : ℕ} (hk : k ≤ n) (i j : Fin (m+1)) :
    rel (inducedCode R n m w) k i j ↔ R k (w i) (w j) := by
  cases k with
  | zero =>
    rw [hR.1]
    simp only [rel, if_true]
    change i ≤ j ↔ w i ≤ w j
    exact (hw.le_iff_le (a:=i) (b:=j)).symm
  | succ k =>
    unfold inducedCode
    rw [rel_encodeMatrix _ _ _ (by omega) hk i.isLt j.isLt]
    simp only [dif_pos i.isLt, dif_pos j.isLt, decide_eq_true_eq]

theorem induced_pattern {R : Rows} {n m : ℕ} {w : Fin (m+1) → O}
    (hR : presents (· ≤ n) false R) (hw : StrictMono w) : pattern n (inducedCode R n m w) := by
  refine ⟨by rw [induced_size]; omega, ?_⟩
  intro k hk x hx y hy z hz
  rw [induced_size] at hx hy hz
  let i : Fin (m+1) := ⟨x,hx⟩
  let j : Fin (m+1) := ⟨y,hy⟩
  let l : Fin (m+1) := ⟨z,hz⟩
  have ks : k+1 ≤ n := by omega
  have kp : k ≤ n := by omega
  have hp : 1 ≤ k+1 := by omega
  have R := hR.2 (k+1) hp ks
  have e {r : ℕ} (hr : r ≤ n) (a b : Fin (m+1)) := induced_edge hR hw (k:=r) hr a b
  refine ⟨(e ks i i).2 (row_reflexive hR hp ks _), ?_, ?_, ?_⟩
  · intro hij
    have h := (e ks i j).1 hij
    apply (e kp i j).2
    by_cases k0 : k = 0
    · simpa only [k0, hR.1] using ((R _ _).1 h).1
    · exact presented_row_down hR kp ks (Nat.le_succ k) h
  · intro hij hjl
    have h1 := (R _ _).mp ((e ks i j).1 hij)
    have h2 := (R _ _).mp ((e ks j l).1 hjl)
    exact (e ks i l).2 ((R _ _).mpr ⟨h1.1.trans h2.1, fun blocks len t p hs v hv =>
      (h1.2 blocks len t p hs v hv).trans
        (h2.2 blocks len t p hs v (fun a ha => (hv a ha).trans_le h1.1))⟩)
  · intro hij hjl hil
    have h1 := (e kp i j).1 hij
    have h2 := (e kp j l).1 hjl
    have h3 := (e ks i l).1 hil
    apply (e ks i j).2
    by_cases k0 : k = 0
    · subst k
      rw [hR.1] at h1 h2
      exact rowOne_between hR (by omega) h1 h2 h3
    · exact R3FirstLaws.row_succ_respects hR (by omega) kp ks
        (presented_row_le hR kp h1) h3 h2

theorem posMinSet_subset_canonicalRange {R : Rows} {n : ℕ} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false R) :
    PosMinSet R n ⊆ canonicalRange n := by
  rintro H ⟨m,D,⟨w,hw,hTop⟩,hMin⟩
  let c := inducedCode R n m w
  have hsize : size c = m+1 := induced_size
  have hc : pattern n c := induced_pattern hR hw.1
  have hcv := canonicalValue_spec hc
  have hlim := canonicalValue_lt_coreBoundN hc
  let toTuple (g : Fin (size c) → O) (i : Fin (m+1)) : O := g ⟨i.val, hsize.symm ▸ i.isLt⟩
  let fromTuple (g : Fin (m+1) → O) (i : Fin (size c)) : O := g ⟨i.val, hsize ▸ i.isLt⟩
  obtain ⟨g,hg,gtop⟩ := hcv.1
  let g' := toTuple g
  have hSat : SatPos R n m D g' := by
    refine ⟨fun _ _ h => hg.1 h, ?_⟩
    intro i j r hD
    have e := (induced_edge hR hw.1 (k:=r.val+1) r.isLt i j).2 (hw.2 i j r hD)
    let i' : Fin (size c) := ⟨i.val,hsize.symm ▸ i.isLt⟩
    let j' : Fin (size c) := ⟨j.val,hsize.symm ▸ j.isLt⟩
    have v := (gtop.2 ⟨j',rfl⟩).trans_lt hlim
    exact (all_row_coreAgreement_N hR hn (fun _ _ h => h) (g j') v.le
      (r.val+1) r.isLt (g i')).2.2
      (hg.2 (r.val+1) r.isLt i' j' e)
  have hle : H ≤ canonicalValue n c :=
    (hMin g' hSat).trans (gtop.2 ⟨_,rfl⟩)
  have hbound : H < coreBoundN n := hle.trans_lt hlim
  have hcov : covers (canon (fun _ => True) false) n c (fromTuple w) := by
    refine ⟨fun _ _ h => hw.1 h, ?_⟩
    intro r hr i j he
    have v : fromTuple w j ≤ H := hTop ▸ hw.1.monotone (Fin.le_last _)
    exact (all_row_coreAgreement_N hR hn (fun _ _ h => h) (fromTuple w j) (v.trans hbound.le)
      r hr (fromTuple w i)).2.1
      ((induced_edge hR hw.1 hr ⟨i.val,hsize ▸ i.isLt⟩ ⟨j.val,hsize ▸ j.isLt⟩).1 he)
  have hgt : IsGreatest (Set.range (fromTuple w)) H := by
    refine ⟨⟨⟨m,by omega⟩, hTop⟩, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hTop ▸ hw.1.monotone (Fin.le_last _)
  exact ⟨c,hc,le_antisymm (hcv.2 ⟨_,hcov,hgt⟩) hle⟩

theorem posMinSet_eq_canonicalRange {R : Rows} {n : ℕ} (hn : 1 ≤ n)
    (hR : presents (· ≤ n) false R) :
    PosMinSet R n = canonicalRange n :=
  Set.Subset.antisymm (posMinSet_subset_canonicalRange hn hR)
    (canonicalRange_subset_posMinSet hn hR)

end LogicUnity.CrossRepo.DotWallsPositiveCode
