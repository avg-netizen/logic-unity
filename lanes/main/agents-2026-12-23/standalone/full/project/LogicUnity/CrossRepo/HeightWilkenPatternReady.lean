-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenPatternReady; 33 of 67 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenPatternReflection

/-! # HeightWilkenPatternReady

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenPattern:
`Ready`, `Ready.zero`, `Ready.rest`, `Ready.inner`, `Ready.single`, `Ready.install`, `Ready.lift_lower`,
`Shorter`.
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

def Ready (R : Rows) (A : ℕ → O) (i : ℕ) (t : Trace) :=
  ∀ j < i, ∀ a, Visible j a t → Cof R A j a (A j)

theorem Ready.zero (R : Rows) (A : ℕ → O) (t : Trace) : Ready R A 0 t :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem Ready.rest (h : Ready R A i (.cons j a r)) : Ready R A i r :=
  fun _ l _ m => h _ l _ (.rest m)

theorem Ready.inner (h : Ready R A i t) (ji : j ≤ i) (g : Visible j a t) :
    Ready R A j a :=
  fun _ kj _ m => h _ (kj.trans_le ji) _ (g.inner kj m)

theorem Ready.single (h : Ready R A j a) : Ready R A j (single j a) := by
  intro k kj s hs
  cases hs with
  | here => exact (lt_irrefl _ kj).elim
  | rest g => cases g
  | inside _ g => exact h _ kj _ g

theorem Ready.install (h : Ready R A i t)
    (p : ∀ s, Visible i s t → Cof R A i s c) :
    Ready R (install A i c) (i+1) t := by
  intro j hj a g
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|ji
  · rw [install_same]
    exact (p a g).congr (fun _ l => (install_before l).symm)
  · rw [install_before ji]
    exact (h _ ji _ g).congr (fun _ l => (install_before (l.trans ji)).symm)

theorem Ready.lift_lower (h : Ready R A i t) (hR : presents (· ≤ 2) false R)
    (o : Ordered A i) (jk : j < k) (ki : k ≤ i) (p : Links R A k c) (g : Outer j a t) :
    Cof R A j a c :=
  (h _ (jk.trans_le ki) a g.visible).lift hR (p _ jk).2 (o j (jk.trans_le ki))

/-- Strong induction hypothesis for contracting a play of bounded width. -/
def Shorter (R : Rows) (F : Frame) (N m : ℕ) : Prop :=
  ∀ {A i t s u y}, width t < m → Ordered A i → Good F N t → Good F N s →
    Play R A i t u y → value F N s < value F N t → Ready R A i s →
    ∃ z < y, Play R A i s u z

end LogicUnity.CrossRepo.HeightWilkenPattern
