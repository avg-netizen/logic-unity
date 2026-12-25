import LogicUnity.CrossRepo.RoadIblpD
import LogicUnity.CrossRepo.RawValidCallOrder

/-! Raw tapes as diagrams without marks: rows, validity, and the bare copy. -/
namespace LogicUnity.CrossRepo.RoadIblpRaw

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank RoadIblpD
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy

/-- a row of a raw tape: without its last entry, which is always its place + 1 -/
def ent (r : Raw.Row × ℕ) : DRow := ⟨r.1.dropLast.toFinset, r.2, ∅⟩

def dg (P : Pat) : Diagram := P.map ent

/-- no row with an even number 2l+2 > 4 of entries (more than one long pair) -/
def Slim (P : Pat) : Prop := ∀ r ∈ P, r.1.length = 2 * r.2 + 2 → r.2 = 1

theorem mem_ent {r : Raw.Row × ℕ} {x : ℕ} : x ∈ (ent r).pts ↔ ∃ j, ∃ h : j < r.1.length - 1, r.1[j]'(by omega) = x := by
  simp only [ent, List.mem_toFinset, List.mem_iff_getElem, List.length_dropLast, List.getElem_dropLast]

theorem ent_cnt {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) {j : ℕ} (hj : j < r.1.length - 1) :
    cnt (ent r).pts (r.1[j]'(by omega)) = r.1.length - 2 - j := by
  have ord := List.pairwise_iff_getElem.mp row.increasing
  have : (ent r).pts.filter (r.1[j]'(by omega) < ·) =
      (univ : Finset (Fin (r.1.length - 2 - j))).image fun k => r.1[j + 1 + k.1]'(by have := k.2; omega) := by
    ext x; simp only [mem_filter, mem_ent, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, l⟩
      have : j < k := by
        by_contra b
        rcases Nat.eq_or_lt_of_le (not_lt.mp b) with e | q
        · subst e; omega
        · have := ord k j (by omega) (by omega) q; omega
      exact ⟨⟨k - (j + 1), by omega⟩, by congr 1; simp only; omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨j + 1 + k.1, by have := k.2; omega, rfl⟩, ord _ _ (by omega) (by have := k.2; omega) (by omega)⟩
  rw [cnt, this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b e
  by_contra ne
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with l | l
  · have := ord (j + 1 + a.1) (j + 1 + b.1) (by have := a.2; omega) (by have := b.2; omega) (by omega); simp only at e; omega
  · have := ord (j + 1 + b.1) (j + 1 + a.1) (by have := b.2; omega) (by have := a.2; omega) (by omega); simp only at e; omega

theorem ent_end {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) {k : ℕ} (a : 2 ≤ k) (b : k ≤ r.1.length) :
    fromEnd r.1 k ∈ (ent r).pts ∧ cnt (ent r).pts (fromEnd r.1 k) = k - 2 := by
  have h : r.1.length - k < r.1.length := by omega
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ h]
  refine ⟨mem_ent.mpr ⟨r.1.length - k, by omega, rfl⟩, ?_⟩
  rw [ent_cnt row (by omega)]; omega

theorem ent_card {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) : (ent r).pts.card = r.1.length - 1 := by
  unfold ent
  rw [List.toFinset_card_of_nodup, List.length_dropLast]
  exact (row.increasing.sublist (List.dropLast_sublist _)).imp fun h => ne_of_lt h

theorem ent_fine {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) (s : r.1.length = 2 * r.2 + 2 → r.2 = 1) : Fine (ent r) i := by
  have n3 := row.nontrivial
  have top := ent_end row (k := 2) (by omega) (by omega)
  rw [row.own] at top
  have c := ent_card row
  have st : (ent r).step = r.2 := rfl
  have sp := row.step
  have pos := row.step_pos
  refine ⟨⟨⟨top.1, fun x hx => ?_⟩, by rw [st]; exact pos, ?_, ?_⟩, ?_⟩
  · by_contra b
    have := cnt_lt (not_le.mp b) hx; have := top.2; omega
  · rw [c, st]; have := row.step_fits; omega
  · rw [c, st]; unfold StepAllowed at sp; omega
  · unfold Plump; rw [c, st]; unfold StepAllowed at sp; omega

theorem ent_pivot {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) : Row.pivot (ent r) = fromEnd r.1 (r.2 + 2) := by
  have := ent_end row (k := r.2 + 2) (by omega) row.step_fits
  exact nth_eq this.1 this.2

theorem ent_lim {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) : Row.lim (ent r) = fromEnd r.1 (r.2 + 1) := by
  have := ent_end row (k := r.2 + 1) (by have := row.step_pos; omega) (by have := row.step_fits; omega)
  exact nth_eq this.1 (by rw [this.2]; change _ = r.2 - 1; omega)

theorem ent_father {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) : Row.father (ent r) = fromEnd r.1 3 := by
  have := ent_end row (k := 3) (by omega) row.nontrivial
  exact nth_eq this.1 this.2

theorem ent_low {i : ℕ} {r : Raw.Row × ℕ} (row : RowAt i r) : Row.low (ent r) = r.1.headD 0 := by
  have n3 := row.nontrivial
  have := ent_end row (k := r.1.length) (by omega) le_rfl
  have e : fromEnd r.1 r.1.length = r.1.headD 0 := by unfold fromEnd; rw [head_getD, Nat.sub_self]
  rw [e] at this
  exact nth_eq this.1 (by rw [this.2]; change _ = (ent r).pts.card - 1; rw [ent_card row]; omega)

theorem row_dg {P : Pat} {i : ℕ} (h : i < P.length) : row (dg P) (i + 1) = ent P[i] := by
  unfold row dg
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

theorem dg_length (P : Pat) : (dg P).length = P.length := by simp [dg]

theorem dg_tape {P : Pat} (v : Valid P) (s : Slim P) : Tape (dg P) := by
  constructor
  · intro w a b
    rw [dg_length] at b
    have := row_dg (P := P) (i := w - 1) (by omega)
    rw [show w - 1 + 1 = w by omega] at this
    rw [this]
    have R := v.rows (w - 1) (by omega)
    rw [show w - 1 + 1 = w by omega] at R
    exact ent_fine R (s _ (List.getElem_mem _))
  · refine marks_fine fun w a b => ?_
    rw [dg_length] at b
    have := row_dg (P := P) (i := w - 1) (by omega)
    rw [show w - 1 + 1 = w by omega] at this
    rw [this]; rfl

/-- one entry -/
theorem ap_ren {n : ℕ} {t : Raw.Row × ℕ} (T : RowAt n t) {x y : ℕ} (h : apEntry t.1 t.2 x = some y) :
    y = Row.ren (ent t) n x ∧
      (Row.low (ent t) ≤ x → x < Row.pivot (ent t) → x ∈ (ent t).pts ∧ (ent t).step ≤ cnt (ent t).pts x) := by
  have sh : RowAt n t := T
  unfold apEntry at h
  split at h
  · contradiction
  split at h
  · next k =>
    have := Option.some.inj h; subst this
    rw [← ent_low T] at k
    exact ⟨(ren_low' k).symm, fun q => by omega⟩
  · next k =>
    rw [← ent_low T] at k
    split at h
    · next q =>
      rw [← ent_pivot T] at q
      split at h
      · next m =>
        have e := Option.some.inj h
        obtain ⟨j, hj, ex⟩ := List.getElem_of_mem m
        have ord := List.pairwise_iff_getElem.mp T.increasing
        have nd : t.1.Nodup := T.increasing.imp fun h => ne_of_lt h
        have ij : t.1.idxOf x = j := by rw [← ex]; exact nd.idxOf_getElem j hj
        have fit := T.step_fits
        have pj : j < t.1.length - (t.2 + 2) := by
          by_contra b
          rw [ent_pivot T] at q; unfold fromEnd at q
          rw [List.getD_eq_getElem _ _ (by omega)] at q
          rcases Nat.eq_or_lt_of_le (not_lt.mp b) with e | l
          · subst e; omega
          · have := ord _ j (by omega) hj l; omega
        have c1 := ent_cnt T (j := j) (by omega)
        have c2 := ent_cnt T (j := j + t.2) (by omega)
        rw [ex] at c1
        have mx : x ∈ (ent t).pts := mem_ent.mpr ⟨j, by omega, ex⟩
        have ey : y = t.1[j + t.2]'(by omega) := by
          rw [← e, ij, List.getD_eq_getElem _ _ (by omega)]
        refine ⟨?_, fun _ _ => ⟨mx, by change t.2 ≤ _; omega⟩⟩
        rw [Row.ren, if_neg (by omega), if_neg (by omega), ey]
        exact (nth_eq (mem_ent.mpr ⟨j + t.2, by omega, rfl⟩) (by rw [c2, c1]; change _ = _ - t.2; omega)).symm
      · contradiction
    · next q =>
      have e := Option.some.inj h
      rw [← ent_pivot T] at q e
      refine ⟨?_, fun _ q' => absurd q' q⟩
      rw [Row.ren, if_neg (by omega), if_pos (by omega), ← e, T.own]; 
      have : Row.pivot (ent t) ≤ n := by
        have p := ent_end T (k := t.2 + 2) (by omega) T.step_fits
        have tp := ent_end T (k := 2) (by omega) (by have := T.nontrivial; omega)
        rw [T.own] at tp; rw [ent_pivot T]
        by_contra b
        have := cnt_lt (not_le.mp b) p.1; omega
      omega
where
  ren_low' {C : DRow} {N x : ℕ} (l : x < Row.low C) : Row.ren C N x = x := if_pos l

end LogicUnity.CrossRepo.RoadIblpRaw
