-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenPatternReflection; 69 of 105 lines, cut by cut.py.
-- Author: Codex (note A-R1812, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenPatternSupport
import LogicUnity.CrossRepo.RnAnFamilyLaws

/-! # HeightWilkenPatternReflection

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenPattern:
`anchors`, `mem_anchors`, `anchors_lt`, `Play.reflect`, `Cof.lift`, `cofinal_of_reach`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare

open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)

open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}

variable {t s r a z : Trace} {xs ys : List Letter}

open OriginalProblems.Patterns

open RnSigmaBackAndForth (FinIso)

variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

variable (hR : presents (· ≤ 2) false R)

open RnSigmaBackAndForth (row1_iff_BFDown1 row2_iff_BFDown2Bounded)

noncomputable def anchors (A : ℕ → O) (i : ℕ) : Finset O :=
  Finset.image A (Finset.range i)

theorem mem_anchors (A : ℕ → O) (ki : k < i) : A k ∈ anchors A i :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr ki)

theorem anchors_lt (p : ∀ k < i, A k < c) : ∀ x ∈ anchors A i, x < c := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  exact p k (Finset.mem_range.mp hk)

include hR

theorem Play.reflect (p : Play R A i t u y) (row : R 1 c d) (an : ∀ k < i, A k < c)
    (uc : u < c) (yd : y < d) : ∃ x < c, Play R A i t u x := by
  classical
  obtain ⟨S, v⟩ := p.support
  let X := insert u (anchors A i)
  have xlt : ∀ x ∈ X, x < c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact uc
    · exact anchors_lt an x hx
  have game := (row1_iff_BFDown1 hR (by decide) (N := 2) (fun _ h => h)).mp row
  have bound : ∀ x ∈ X ∪ S, x < d := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (xlt x hx).trans_le game.1
    · exact (v.bound x hx).trans_lt yd
  obtain ⟨Y, f, sub, low, fix, iso⟩ := (game.2 X xlt).2 (X ∪ S)
    (Finset.subset_union_left) bound
  obtain ⟨g, rev, inv⟩ := iso_inverse (R := R) (X := Y) (Y := X ∪ S) (f := f) iso
  have fg : ∀ x ∈ X, g x = x := by
    intro x hx
    have h := inv x (sub hx)
    rw [fix x hx] at h
    exact h
  have anc : ∀ k < i, A k ∈ X := fun _ h => Finset.mem_insert_of_mem (mem_anchors _ h)
  have moved := v.move rev Finset.subset_union_right (fun k h => Finset.mem_union_left _ (anc k h))
  rw [fg _ (Finset.mem_insert_self ..)] at moved
  exact ⟨g y, low _ (rev.maps _ (Finset.mem_union_right _ v.right)),
    moved.congr fun k h => fg _ (anc k h)⟩

theorem Cof.lift (p : Cof R A j a c) (row : R 2 c d) (an : ∀ k < j, A k < c) :
    Cof R A j a d := by
  classical
  intro u hu
  let X := anchors A j
  let b : Fin 1 → O := fun _ => u
  have game := (row2_iff_BFDown2Bounded hR (by decide) (by decide)
    (N := 2) (fun _ h => h)).mp row
  obtain ⟨q, f, low, fix, val, _, extend⟩ := game.2 1 (width (single j a)) X
    (anchors_lt an) b (fun _ => hu)
  obtain ⟨y, hy, tr⟩ := p (q 0) (low 0)
  obtain ⟨S, v⟩ := tr.support
  obtain ⟨g, mem, sub⟩ := enumerate_support ⟨_, v.left⟩ v.small
  obtain ⟨r, m, high, ext, eq, iso⟩ := extend g (fun k => (v.bound _ (mem k)).trans_lt hy)
  have start : m (q 0) = u :=
    (ext _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))).trans (val 0)
  have anc : ∀ k < j, A k ∈ X ∪ Finset.image q Finset.univ :=
    fun _ h => Finset.mem_union_left _ (mem_anchors _ h)
  have moved := v.move iso (sub.trans Finset.subset_union_right)
    (fun k h => Finset.mem_union_left _ (anc k h))
  rw [start] at moved
  obtain ⟨k, _, e⟩ := Finset.mem_image.mp (sub v.right)
  refine ⟨m y, ?_, moved.congr (fun k h => (ext _ (anc k h)).trans (fix _ (mem_anchors _ h)))⟩
  rw [← e, eq]
  exact high k

theorem cofinal_of_reach (p : Links R A j c) (row : R 1 c d)
    (arg : Play R (install A j c) (j+1) a c e) (l : e < y) (yd : y < d) :
    Cof R A j a c := by
  intro u hu
  have ry := RnAnFamily.rows1_between hR (arg.le.trans l.le) yd.le row
  have pl : Play R A j (single j a) u y := .cons le_rfl hu p arg l ry (.nil le_rfl)
  exact pl.reflect hR row (fun k h => (p k h).1) hu yd

end LogicUnity.CrossRepo.HeightWilkenPattern
