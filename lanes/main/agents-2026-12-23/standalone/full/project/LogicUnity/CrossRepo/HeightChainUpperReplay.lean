-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainUpperReplay; 77 of 112 lines, cut by cut.py.
-- Author: Codex (note A-R1815, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenPatternPlay
import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnAnFamilyLaws
import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-! # HeightChainUpperReplay

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainUpper:
`Replay`, `FreeSplit`, `Replay.join`, `Replay.wrap`.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace install install_same install_before Links)

open scoped Ordinal Classical

variable {R : Rows} {A B : ℕ → O} {S U V : Finset O}

variable {N n i j k : ℕ} {a b c d x y u v z : O} {f g : O → O} {t r : Trace}

open RnSerialCalibration (rows_refl rows_le rows2_rows1)

open RnAnFamily (rows1_between)

open RnAllRowCore313 (rowTwo_between_of_rowOne)

/-- Data on replay of a finite positive diagram. -/
structure Replay (R : Rows) (A B : ℕ → O) (i : ℕ) (S : Finset O) (v z : O)
    (f : O → O) : Prop where
  bounds : ∀ x ∈ S, v < f x ∧ f x ≤ z
  pairs : ∀ x ∈ S, ∀ y ∈ S, x < y →
    f x < f y ∧ (R 1 x y → R 1 (f x) (f y)) ∧ (R 2 x y → R 2 (f x) (f y))
  links : ∀ x ∈ S, ∀ k < i, R 2 (A k) x → R 2 (B k) (f x)

def FreeSplit (R : Rows) (U V : Finset O) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, x < y ∧ ¬ R 1 x y

theorem Replay.join (hR : presents (· ≤ 2) false R)
    (p : Replay R A B i U u v f) (q : Replay R A B i V v z g)
    (h : FreeSplit R U V) (uv : u ≤ v) (vz : v ≤ z) :
    ∃ e, Replay R A B i (U ∪ V) u z e := by
  let e := fun x => if x ∈ U then f x else g x
  have l (x) (a : x ∈ U) : e x = f x := if_pos a
  have r (x) (a : x ∈ V) : e x = g x :=
    if_neg (fun b => (h x b x a).1.ne rfl)
  refine ⟨e,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with a|a
    · rw [l x a]
      exact ⟨(p.bounds x a).1,(p.bounds x a).2.trans vz⟩
    · rw [r x a]
      exact ⟨uv.trans_lt (q.bounds x a).1,(q.bounds x a).2⟩
  · intro x hx y hy xy
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · rw [l x a,l y b]; exact p.pairs x a y b xy
    · rw [l x a,r y b]
      exact ⟨(p.bounds x a).2.trans_lt (q.bounds y b).1,
        fun w => ((h x a y b).2 w).elim,fun w => ((h x a y b).2 (rows2_rows1 hR w)).elim⟩
    · exact (xy.asymm (h y b x a).1).elim
    · rw [r x a,r y b]; exact q.pairs x a y b xy
  · intro x hx
    rcases Finset.mem_union.mp hx with b|b
    · rw [l x b]; exact p.links x b
    · rw [r x b]; exact q.links x b

theorem Replay.wrap (hR : presents (· ≤ 2) false R)
    (p : Replay R (install A j c) (install B j b) (j+1) U b z f)
    (old : ∀ k < i, A k < c)
    (cut : ∀ k < i, R 2 (A k) c → k < j)
    (body : ∀ x ∈ U, c < x ∧ R 1 c x)
    (ub : u < b) (bz : b ≤ z) (reach : R 1 b z) (links : Links R B j b) :
    ∃ e, Replay R A B i (insert c U) u z e := by
  let e := fun x => if x = c then b else f x
  have l : e c = b := if_pos rfl
  have r (x) (a : x ∈ U) : e x = f x := if_neg (body x a).1.ne'
  refine ⟨e,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|a
    · rw [l]; exact ⟨ub,bz⟩
    rw [r x a]
    exact ⟨ub.trans (p.bounds x a).1,(p.bounds x a).2⟩
  · intro x hx y hy xy
    have a : y ∈ U := by
      rcases Finset.mem_insert.mp hy with eq|a
      · subst y
        rcases Finset.mem_insert.mp hx with rfl|d
        · exact (lt_irrefl _ xy).elim
        exact (xy.asymm (body x d).1).elim
      exact a
    rw [r y a]
    rcases Finset.mem_insert.mp hx with rfl|d
    · rw [l]
      have k := p.links y a j (Nat.lt_succ_self j)
      rw [install_same,install_same] at k
      exact ⟨(p.bounds y a).1,fun _ => rows1_between hR (p.bounds y a).1.le
        (p.bounds y a).2 reach,k⟩
    rw [r x d]; exact p.pairs x d y a xy
  · intro x hx k ki t
    rcases Finset.mem_insert.mp hx with rfl|a
    · rw [l]; exact (links k (cut k ki t)).2
    have kj := cut k ki (rowTwo_between_of_rowOne hR (by decide) le_rfl t
      (body x a).2 (old k ki).le (body x a).1.le)
    have g := p.links x a k (Nat.lt_succ_of_lt kj)
    rw [install_before kj,install_before kj] at g
    rw [r x a]
    exact g t

end LogicUnity.CrossRepo.HeightChainUpper
