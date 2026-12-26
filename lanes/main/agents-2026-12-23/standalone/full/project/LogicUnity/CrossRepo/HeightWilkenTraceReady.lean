-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceReady; 57 of 101 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceJump
import LogicUnity.CrossRepo.HeightWilkenTraceReflect

/-! # HeightWilkenTraceReady

12 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Exposed.compose`, `Ready`, `Ready.zero`, `Ready.rest`, `Ready.inner`, `Ready.single`, `Ready.install`,
`Ready.changed`, `Ready.lift_lower`, `Transfer`, `Transfer.weak`, `Transfer.strict`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

variable {q p w : Trace}

theorem Exposed.compose (g : Exposed j a t) (h : Exposed i s a) (ij : i ≤ j) :
    Exposed i s t := by
  obtain ⟨_, p⟩ := g
  induction p with
  | here => exact h.inner ij
  | rest _ ih => exact ih.rest
  | inner jk _ ih => exact ih.inner (ij.trans jk)

def Ready (R : Rows) (A : ℕ → O) (i : ℕ) (t : Trace) :=
  ∀ j < i, ∀ a, Exposed j a t → Cof R A j a (A j)

theorem Ready.zero (R : Rows) (A : ℕ → O) (t : Trace) : Ready R A 0 t :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem Ready.rest (h : Ready R A i (.cons j a r)) : Ready R A i r :=
  fun _ l _ m => h _ l _ m.rest

theorem Ready.inner (h : Ready R A i t) (ji : j ≤ i) (g : Exposed j a t) :
    Ready R A j a :=
  fun _ kj _ m => h _ (kj.trans_le ji) _ (g.compose m kj.le)

theorem Ready.single (h : Ready R A j a) : Ready R A j (single j a) := by
  rintro k kj s ⟨_, g⟩
  cases g with
  | here => exact (lt_irrefl _ kj).elim
  | rest g => cases g
  | inner _ g => exact h _ kj _ g.exposed

theorem Ready.install (h : Ready R A i t)
    (p : ∀ s, Exposed i s t → Cof R A i s c) :
    Ready R (install A i c) (i+1) t := by
  intro j hj a g
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|ji
  · rw [install_same]
    exact (p a g).congr (fun _ l => (install_before l).symm)
  · rw [install_before ji]
    exact (h _ ji _ g).congr (fun _ l => (install_before (l.trans ji)).symm)

theorem Ready.changed (h : Ready R A j s) (D : Jump j q s z) : Ready R A j z := by
  rintro k l a ⟨_, p⟩
  exact h _ l _ (D.lower l.le p).exposed

theorem Ready.lift_lower (h : Ready R A i t) (hR : presents (· ≤ 2) false R)
    (o : Ordered A i) (jk : j < k) (ki : k ≤ i) (p : Links R A k c) (g : Exposed j a t) :
    Cof R A j a c :=
  (h _ (jk.trans_le ki) a g).lift hR (p _ jk).2 (o j (jk.trans_le ki))

/-- A smaller sum finishes strictly earlier. Equal sums need only
finish by the old endpoint. The induction measures both widths. -/
def Transfer (R : Rows) (N n : ℕ) : Prop :=
  ∀ {A i s t u y}, width s + width t < n → Ordered A i →
    Legal N i s → Legal N i t → Ready R A i s → Play R A i t u y →
    mass N s ≤ mass N t →
    ∃ b ≤ y, (mass N s < mass N t → b < y) ∧ Play R A i s u b

theorem Transfer.weak (H : Transfer R N n)
    (h : width s + width t < n) (o : Ordered A i)
    (vs : Legal N i s) (vt : Legal N i t) (ready : Ready R A i s) (pl : Play R A i t u y)
    (l : mass N s ≤ mass N t) : Play R A i s u y := by
  obtain ⟨b, m, _, e⟩ := H h o vs vt ready pl l
  exact e.extend m

theorem Transfer.strict (H : Transfer R N n)
    (h : width s + width t < n) (o : Ordered A i)
    (vs : Legal N i s) (vt : Legal N i t) (ready : Ready R A i s) (pl : Play R A i t u y)
    (l : mass N s < mass N t) : ∃ b < y, Play R A i s u b := by
  obtain ⟨b, _, m, e⟩ := H h o vs vt ready pl l.le
  exact ⟨b, m l, e⟩

end LogicUnity.CrossRepo.HeightWilkenTrace
