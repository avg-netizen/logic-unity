-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceRoom; 48 of 87 lines, cut by cut.py.
-- Author: Codex (note A-R1817, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceTag
import LogicUnity.CrossRepo.HeightWilkenTraceTransfer

/-! # HeightWilkenTraceRoom

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Room`, `Room.zero`, `Room.advance`, `Room.fit`, `Room.install`, `Room.copy`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

open RnAnFamily (rows1_between)

structure Room (R : Rows) (A : ℕ → O) (i : ℕ) (u y : O) : Prop where
  ordered : Ordered A i
  early : ∀ j < i, A j ≤ u
  reach : ∀ j < i, R 1 (A j) y

theorem Room.zero (R : Rows) (A : ℕ → O) (u y : O) : Room R A 0 u y :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Room.advance (g : Room R A i u y) (l : u ≤ v) : Room R A i v y :=
  ⟨g.ordered, fun _ h => (g.early _ h).trans l, g.reach⟩

variable (hR : presents (· ≤ 2) false R)

include hR

theorem Room.fit (g : Room R A i u y) (p : u ≤ v) (q : v ≤ b) (e : b ≤ y) :
    Room R A i v b :=
  ⟨g.ordered, (g.advance p).early,
    fun _ h => rows1_between hR (((g.early _ h).trans p).trans q) e (g.reach _ h)⟩

theorem Room.install (g : Room R A i u y) (ji : j ≤ i) (l : u < c)
    (p : Links R A j c) (cd : c ≤ d) (row : R 1 c d) (dy : d ≤ y) :
    Room R (install A j c) (j+1) c d := by
  refine ⟨g.ordered.install ji p, ?_, ?_⟩
  · intro k kj
    rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|m
    · rw [install_same]
    · rw [install_before m]
      exact (p _ m).1.le
  · intro k kj
    rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|m
    · rw [install_same]
      exact row
    · rw [install_before m]
      exact (g.fit hR l.le cd dy).reach _ (m.trans_le ji)

theorem Room.prepared (g : Room R A i u y) (vs : Legal N i s) (vt : Legal N i t)
    (p : Play R A i t u v) (l : v < y) (h : tag N s ≤ tag N t) :
    Ready R A i s := by
  intro j ji
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro a z
    obtain ⟨b, q, m⟩ := tag_le_entry vs vt h z
    obtain ⟨hj, va⟩ := z.legal vs
    have vb := (q.legal vt).2
    have e : Ready R A j a := fun k kj _ r => ih k kj (kj.trans ji) _ (z.compose r kj.le)
    have pl := compare hR (g.ordered.lower ji.le) (va.single hj) (vb.single hj)
      e.single (q.take p) m
    intro w wj
    exact (pl.weaken (wj.le.trans (g.early _ ji))).reflect hR
      (g.reach _ ji) (g.ordered _ ji) wj l

theorem Room.copy (g : Room R A i u y) (vs : Legal N i s) (vt : Legal N i t)
    (p : Play R A i t u v) (l : v < y) (h : tag N s ≤ tag N t) :
    Play R A i s u v :=
  compare hR g.ordered vs vt (g.prepared hR vs vt p l h) p (tag_le_sum vs vt h)

end LogicUnity.CrossRepo.HeightWilkenTrace
