-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceFill; 93 of 128 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceJump
import LogicUnity.CrossRepo.HeightWilkenTracePocket

/-! # HeightWilkenTraceFill

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Jump.fill`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

open HeightWilkenPattern (Iso install_comp iso_inverse anchors mem_anchors anchors_lt)

open RnKappaIndex (rows1_trans)

open RnAnFamily (rows1_between)

open RnSigmaBackAndForth (wilken_lemma_21_12_part2)

variable {q p w : Trace} {S : Finset O}

variable (hR : presents (· ≤ 2) false R)

include hR

theorem Jump.pocket (D : Jump j q s z) (pl : Play R A i z u y) :
    ∃ b S, u < b ∧ b ≤ y ∧ R 2 (A j) b ∧ Pocket R A i j s q u b S := by
  classical
  induction D generalizing A i u y with
  | here =>
    cases pl with
    | @cons _ _ _ _ _ _ c d _ ji uc p a _ r =>
      refine ⟨c, {u}, uc, a.le.trans r.le, (p j (Nat.lt_succ_self _)).2,
        Finset.mem_singleton_self _, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact ⟨le_rfl, uc⟩
      · intro X Y f v w _ _ _ low _ _ add
        exact (add _ (low u (Finset.mem_singleton_self _))).prepend
          (Nat.le_of_succ_le ji) (.nil le_rfl)
  | rest _ ih =>
    cases pl with
    | cons ki l p a row r =>
      obtain ⟨b, S, db, by', h, g⟩ := ih r
      obtain ⟨T, G⟩ := g.rest (.cons le_rfl l p a row (.nil le_rfl)) ki
      exact ⟨b, T, (l.trans_le a.le).trans db, by', h, G⟩
  | inner jk _ ih =>
    cases pl with
    | cons ki l p a row r =>
      obtain ⟨b, S, cb, bd, h, g⟩ := ih a
      rw [install_before jk] at h
      obtain ⟨T, G⟩ := g.inner hR jk ki p l (rows1_between hR cb.le bd row)
      exact ⟨b, T, l.trans cb, bd.trans r.le, h, G⟩

theorem Pocket.fill (P : Pocket R (install A j c) (j+1) j s q c b S)
    (p : Links R A j c) (h : u < c) (cb : c < b) (edge : R 2 c b)
    (row : R 1 c d) (add : ∀ v < c, Play R A j (single j q) v d) :
    Play R A j (single j s) u d := by
  classical
  let X := anchors A j
  have below : ∀ x ∈ X, x < c := anchors_lt (fun k h => (p k h).1)
  obtain ⟨T, f, low, fix, iso, preserve⟩ := wilken_lemma_21_12_part2 hR (by decide)
    (by decide) (N := 2) (fun _ h => h) cb edge X S below P.between u h
  obtain ⟨m, rev, inv⟩ := iso_inverse (R := R) (X := X ∪ T) (Y := X ∪ S) (f := f) iso
  have same : ∀ k < j, m (A k) = A k := by
    intro k kj
    have mem : A k ∈ X := mem_anchors A kj
    have e := inv _ (Finset.mem_union_left T mem)
    rwa [fix _ mem] at e
  have pre : ∀ x ∈ S, m x ∈ T ∧ f (m x) = x := by
    intro x hx
    obtain ⟨t, mem, eq⟩ := iso.surj _ (Finset.mem_union_right X hx)
    have mt := inv t mem
    rw [eq] at mt
    rw [mt]
    refine ⟨?_, eq⟩
    rcases Finset.mem_union.mp mem with ha|ha
    · have tx := (fix _ ha).symm.trans eq
      exact ((below _ ha).not_ge ((P.between _ hx).1.trans_eq tx.symm)).elim
    · exact ha
  have ch := Finset.mem_union_right X P.start
  have anc : ∀ k < j+1, install A j c k ∈ X ∪ S := by
    intro k kj
    rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|l
    · rw [install_same]
      exact ch
    · rw [install_before l]
      exact Finset.mem_union_left _ (mem_anchors _ l)
  have toC : ∀ x ∈ S, R 1 x b → R 1 (m x) c := by
    intro x hx r
    apply (preserve _ (pre _ hx).1).mpr
    rwa [(pre _ hx).2]
  have body := P.move rev Finset.subset_union_right anc
    (fun x hx => (low _ (pre _ hx).1).2) toC row (fun v l =>
      (add v l).congr (by
        intro k kj
        dsimp
        rw [install_before kj, same _ kj]))
  rw [install_comp] at body
  have link : Links R A j (m c) := by
    intro k kj
    have a := Finset.mem_union_left S (mem_anchors A kj)
    have r := (rev.row_iff 2 le_rfl _ a c ch).mp (p _ kj).2
    have l := (rev.lt_iff a ch).mp (p _ kj).1
    rw [same _ kj] at l r
    exact ⟨l,r⟩
  have path := rows1_trans hR (toC _ P.start (RnSerialCalibration.rows2_rows1 hR edge)) row
  refine .cons le_rfl (low _ (pre _ P.start).1).1 link (body.congr ?_) path (.nil le_rfl)
  intro k kj
  rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|l
  · rw [install_same, install_same]
  · rw [install_before l, install_before l]
    exact same _ l

theorem Jump.fill (D : Jump j q s z) (p : Links R A j c) (h : u < c)
    (row : R 1 c d) (pl : Play R (install A j c) (j+1) z c d)
    (add : ∀ v < c, Play R A j (single j q) v d) : Play R A j (single j s) u d := by
  obtain ⟨b, S, cb, _, e, P⟩ := D.pocket hR pl
  rw [install_same] at e
  exact P.fill hR p h cb e row add

end LogicUnity.CrossRepo.HeightWilkenTrace
