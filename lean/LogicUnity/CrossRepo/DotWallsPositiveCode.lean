import LogicUnity.CrossRepo.RnSignedWallLemma

/-! At an attaining positive tuple, add all the true edges to the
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

theorem walls_iff {n : ℕ} (hn : 1 ≤ n) :
    (∀ H < coreBoundN n, H ∈ SignedMinSet (canon (· ≤ n) false) n →
      H ∈ PosMinSet (canon (· ≤ n) false) n) ↔ HardWallConverseN n := by
  rw [posMinSet_eq_canonicalRange hn (presents_canon _ _)]
  exact (hardWallConverseN_iff_signedMinSet hn).symm

open RnSerialCalibration (HardWall)
open Alexander313.Carlson (coreBound)
open R3FirstBound (S2 S2_presents)
open R3FirstReduct (RowTargetsAbove lower_two_agreement_of_rowTargets)

/-- A signed-only debut cannot occur in the entire interval of agreement
up to the first proper third-row target. This uses the global row-one
source of pure R₂, not a census of signed tables. -/
theorem signed_positive_below_first_third {R : Rows} (hR : presents (· ≤ 3) false R)
    {T H : O} (hT : RowTargetsAbove R 3 T) (hHT : H < T)
    (h : H ∈ SignedMinSet R 3) : H ∈ PosMinSet R 3 := by
  have hWall : HardWall R H := signedMinSet_subset_hardWall hR (by decide) h
  have hsT : H + 1 ≤ T := Order.add_one_le_of_lt hHT
  have hs : H < H+1 := lt_add_one H
  have ag (x : O) := lower_two_agreement_of_rowTargets hR hT (H+1) hsT 1 (by decide) x
  have hsmall : H < coreBound := by
    by_contra! hh
    have he := RnBeyondCore.coreBound_rowOne_all S2_presents (hh.trans hs.le)
    exact hWall coreBound hh (H+1) hs ((ag _).2 he)
  have hS2 : HardWall S2 H := by
    intro x hx y hy r
    have b := rowOne_between S2_presents (by decide) (hx.trans hs.le)
      (Order.add_one_le_of_lt hy) r
    exact hWall x hx (H+1) hs ((ag _).2 b)
  have hcanonical : H ∈ canonicalRange 2 :=
    hardWallConverseN_two H (coreBoundN_two_eq_coreBound.symm ▸ hsmall) hS2
  exact canonicalRange_subset_posMinSet (by decide) hR
    (canonicalRange_subset_of_le (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hcanonical)

/-- The first actual third-row target itself is a positive minimum,
as witnessed by the single proper edge on two ordered positions. -/
theorem first_third_is_positive {R : Rows} {a T : O} (hT : RowTargetsAbove R 3 T)
    (ha : a < T) (r : R 3 a T) : T ∈ PosMinSet R 3 := by
  let D : PosDemand 3 1 := fun i j k => decide (i.val = 0 ∧ j.val = 1 ∧ k.val = 2)
  let w : Fin (1+1) → O := fun i => if i.val = 0 then a else T
  have hw : StrictMono w := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hh : i.val < j.val := hij
    change (if i.val = 0 then a else T) < (if j.val = 0 then a else T)
    rwa [if_pos (show i.val = 0 by omega), if_neg (show j.val ≠ 0 by omega)]
  refine ⟨1,D,⟨w,⟨hw,?_⟩,by simp [w]⟩,?_⟩
  · intro i j k hd
    simp only [D,decide_eq_true_eq] at hd
    change R (k.val + 1) (if i.val = 0 then a else T) (if j.val = 0 then a else T)
    rwa [hd.2.2, if_pos hd.1, if_neg (show j.val ≠ 0 by omega)]
  · intro v hv
    have he := hv.2 (0 : Fin 2) (1 : Fin 2) (2 : Fin 3) (by decide : D 0 1 2 = true)
    exact hT (v 0) (v 1) (hv.1 (by decide)) he

#print axioms induced_pattern
#print axioms posMinSet_eq_canonicalRange
#print axioms walls_iff
#print axioms signed_positive_below_first_third
#print axioms first_third_is_positive
end LogicUnity.CrossRepo.DotWallsPositiveCode
