-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceReflect; 125 of 162 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenPatternReflection
import LogicUnity.CrossRepo.HeightWilkenTracePlay

/-! # HeightWilkenTraceReflect

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Support`, `Play.support`, `Play.reflect`, `Cof.lift`, `cof_of_shorter`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

open HeightWilkenPattern (Iso install_comp iso_inverse enumerate_support anchors mem_anchors anchors_lt)

open RnSigmaBackAndForth (row1_iff_BFDown1 row2_iff_BFDown2Bounded)

structure Support (R : Rows) (A : ℕ → O) (i : ℕ) (t : Trace) (u y : O)
    (S : Finset O) : Prop where
  small : S.card ≤ width t
  left : u ∈ S
  right : y ∈ S
  low : ∀ x ∈ S, u ≤ x
  bound : ∀ x ∈ S, x ≤ y
  move : ∀ {X Y f}, Iso R X Y f → S ⊆ X → (∀ k < i, A k ∈ X) →
    Play R (f ∘ A) i t (f u) (f y)

theorem Play.support (h : Play R A i t u y) : ∃ S, Support R A i t u y S := by
  classical
  induction h with
  | @nil A i u y l =>
    refine ⟨{u,y}, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans (by simp [width])
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_rfl
      · exact l.trans (Finset.mem_singleton.mp hx).symm.le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact l
      · exact (Finset.mem_singleton.mp hx).le
    · intro X Y f iso sub _
      exact .nil ((iso.le_iff u (sub (by simp)) y (sub (by simp))).mp l)
  | @cons A i j a r u c d y ji q p v h w va vr =>
    obtain ⟨U, su⟩ := va
    obtain ⟨V, sv⟩ := vr
    let S := insert u (U ∪ V)
    have us : U ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have vs : V ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have start : u ∈ S := Finset.mem_insert_self ..
    refine ⟨S, ?_, start, vs sv.right, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add
        ((Finset.card_union_le ..).trans (Nat.add_le_add su.small sv.small)) le_rfl)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_rfl
      rcases Finset.mem_union.mp hx with hu|hv
      · exact q.le.trans (su.low _ hu)
      · exact (q.le.trans v.le).trans (sv.low _ hv)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (q.le.trans v.le).trans w.le
      rcases Finset.mem_union.mp hx with hu|hv
      · exact (su.bound _ hu).trans w.le
      · exact sv.bound _ hv
    · intro X Y f iso sub anc
      have cu := sub (us su.left)
      have dv := sub (vs sv.left)
      have a' := su.move iso (us.trans sub) (by
        intro k kj
        rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|kj
        · rw [install_same]
          exact cu
        · rw [install_before kj]
          exact anc _ (kj.trans_le ji))
      rw [install_comp] at a'
      refine .cons ji ((iso.lt_iff (sub start) cu).mp q) ?_ a'
        ((iso.row_iff 1 (by decide) c cu d dv).mp h)
        (sv.move iso (vs.trans sub) anc)
      intro k kj
      have fA := anc k (kj.trans_le ji)
      exact ⟨(iso.lt_iff fA cu).mp (p k kj).1, (iso.row_iff 2 le_rfl _ fA c cu).mp (p k kj).2⟩

variable (hR : presents (· ≤ 2) false R)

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

theorem cof_of_shorter (p : Links R A j c) (row : R 1 c d)
    (arg : Play R (install A j c) (j+1) a c e) (l : e < d) :
    Cof R A j a c := by
  intro u hu
  have ry := RnAnFamily.rows1_between hR arg.le l.le row
  have pl : Play R A j (single j a) u e := .cons le_rfl hu p arg ry (.nil le_rfl)
  exact pl.reflect hR row (fun _ h => (p _ h).1) hu l

end LogicUnity.CrossRepo.HeightWilkenTrace
