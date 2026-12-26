-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTracePlay; 51 of 91 lines, cut by cut.py.
-- Author: Codex (note A-R1814, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenPatternPlay

/-! # HeightWilkenTracePlay

12 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Legal`, `Legal.parts`, `Legal.single`, `Play`, `Play.le`, `Play.lt`, `Play.weaken`, `Play.extend`,
`Play.congr`, `Play.prepend`, `Cof`, `Cof.congr`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

def Legal (N i : ℕ) : Trace → Prop
  | .nil => True
  | .cons j a r => j ≤ i ∧ j < N ∧ Legal N (j+1) a ∧ Legal N i r

theorem Legal.parts (p : Legal N i (.cons j a r)) :
    j ≤ i ∧ j < N ∧ Legal N (j+1) a ∧ Legal N i r := p

theorem Legal.single (p : Legal N (j+1) a) (h : j < N) :
    Legal N j (HeightWilkenPattern.single j a) := ⟨le_rfl, h, p, trivial⟩

inductive Play (R : Rows) : (ℕ → O) → ℕ → Trace → O → O → Prop
  | nil {A : ℕ → O} {i : ℕ} {u y : O} : u ≤ y → Play R A i .nil u y
  | cons {A : ℕ → O} {i j : ℕ} {a r : Trace} {u c d y : O} :
      j ≤ i → u < c → Links R A j c → Play R (install A j c) (j+1) a c d →
      R 1 c d → Play R A i r d y → Play R A i (.cons j a r) u y

theorem Play.le (h : Play R A i t u y) : u ≤ y := by
  induction h with
  | nil l => exact l
  | cons _ l _ _ _ _ v w => exact (l.le.trans v).trans w

theorem Play.lt (h : Play R A i t u y) (ne : t ≠ .nil) : u < y := by
  cases h with
  | nil => exact (ne rfl).elim
  | cons _ l _ p _ r => exact (l.trans_le p.le).trans_le r.le

theorem Play.weaken (h : Play R A i t u y) (l : v ≤ u) : Play R A i t v y := by
  cases h with
  | nil q => exact .nil (l.trans q)
  | cons p q a b r w => exact .cons p (l.trans_lt q) a b r w

theorem Play.extend (h : Play R A i t u y) (l : y ≤ v) : Play R A i t u v := by
  induction h with
  | nil q => exact .nil (q.trans l)
  | cons p q a b r _ _ ih => exact .cons p q a b r (ih l)

theorem Play.congr (h : Play R A i t u y) (l : ∀ k < i, A k = B k) :
    Play R B i t u y := by
  induction h generalizing B with
  | nil q => exact .nil q
  | @cons A i j a r u c d y ji q p _ b _ va vr =>
    refine .cons ji q ?_ (va ?_) b (vr l)
    · intro k kj
      rw [← l k (kj.trans_le ji)]
      exact p _ kj
    · intro k kj
      rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|kj
      · rw [install_same, install_same]
      · rw [install_before kj, install_before kj, l _ (kj.trans_le ji)]

theorem Play.prepend (q : Play R A j (single j a) u d) (ji : j ≤ i)
    (w : Play R A i r d y) : Play R A i (.cons j a r) u y := by
  cases q with
  | cons _ q p b g tail => exact .cons ji q p b g (w.weaken tail.le)

def Cof (R : Rows) (A : ℕ → O) (j : ℕ) (a : Trace) (x : O) : Prop :=
  ∀ u < x, ∃ y < x, Play R A j (single j a) u y

theorem Cof.congr (h : Cof R A j a x) (l : ∀ k < j, A k = B k) : Cof R B j a x := by
  intro u hu
  obtain ⟨y, hy, p⟩ := h u hu
  exact ⟨y, hy, p.congr l⟩

end LogicUnity.CrossRepo.HeightWilkenTrace
