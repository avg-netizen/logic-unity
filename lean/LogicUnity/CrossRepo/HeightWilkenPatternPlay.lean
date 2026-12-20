import LogicUnity.CrossRepo.RnSigmaBackAndForth
import LogicUnity.CrossRepo.RnChainVeblenCube
import LogicUnity.CrossRepo.HeightWilkenPatternOrder

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare
open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)
open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}
variable {t s r a z : Trace} {xs ys : List Letter}
open OriginalProblems.Patterns
open RnSigmaBackAndForth (FinIso)
variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

/-! The row pattern for a letter of rank j starts with a point c strictly
above the lower boundary. The first j anchors reach c along row two.
Install c as the next anchor to play the argument. Its row one must
extend strictly beyond that argument, before the tail starts. -/

def install (A : ℕ → O) (j : ℕ) (c : O) (k : ℕ) : O := if k = j then c else A k

theorem install_same (A : ℕ → O) (i : ℕ) (c : O) : install A i c i = c := if_pos rfl
theorem install_before (ki : k < i) : install A i c k = A k := if_neg ki.ne

def Links (R : Rows) (A : ℕ → O) (j : ℕ) (c : O) : Prop :=
  ∀ k < j, A k < c ∧ R 2 (A k) c

def Ordered (A : ℕ → O) (i : ℕ) : Prop := ∀ j < i, ∀ k < j, A k < A j

theorem Ordered.lower (p : Ordered A i) (ji : j ≤ i) : Ordered A j :=
  fun k kj => p k (kj.trans_le ji)

theorem Ordered.install (p : Ordered A i) (ji : j ≤ i) (h : Links R A j c) :
    Ordered (install A j c) (j+1) := by
  intro k hk l lk
  rw [install_before (show l < j by omega)]
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|kj
  · rw [install_same]
    exact (h _ lk).1
  · rw [install_before kj]
    exact p k (kj.trans_le ji) l lk

inductive Play (R : Rows) : (ℕ → O) → ℕ → Trace → O → O → Prop
  | nil {A : ℕ → O} {i : ℕ} {u y : O} : u ≤ y → Play R A i .nil u y
  | cons {A : ℕ → O} {i j : ℕ} {a r : Trace} {u c e d y : O} :
      j ≤ i → u < c → Links R A j c → Play R (install A j c) (j+1) a c e →
      e < d → R 1 c d → Play R A i r d y → Play R A i (.cons j a r) u y

theorem Play.le (h : Play R A i t u y) : u ≤ y := by
  induction h with
  | nil l => exact l
  | cons _ l _ _ e _ _ v w => exact (l.le.trans v).trans (e.le.trans w)

theorem Play.weaken (h : Play R A i t u y) (l : v ≤ u) :
    Play R A i t v y := by
  cases h with
  | nil q => exact .nil (l.trans q)
  | cons p q a b s r w => exact .cons p (l.trans_lt q) a b s r w

theorem Play.congr (h : Play R A i t u y) (l : ∀ k < i, A k = B k) :
    Play R B i t u y := by
  induction h generalizing B with
  | nil q => exact .nil q
  | @cons A i j a r u c e d y ji q p _ s b _ va vr =>
    refine .cons ji q ?_ (va ?_) s b (vr l)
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
  | cons _ q p b s g tail => exact .cons ji q p b s g (w.weaken tail.le)

theorem Play.visible (h : Play R A i t u y) (g : Visible j s t) :
    ∃ v w, u ≤ v ∧ w ≤ y ∧ Play R A j (single j s) v w := by
  induction h with
  | nil => cases g
  | @cons A i k a r u c e d y ki q p b s' z tail va vr =>
    cases g with
    | here => exact ⟨u, d, le_rfl, tail.le, .cons le_rfl q p b s' z (.nil le_rfl)⟩
    | rest g =>
      obtain ⟨v, w, dv, wy, pl⟩ := vr g
      exact ⟨v, w, ((q.le.trans b.le).trans s'.le).trans dv, wy, pl⟩
    | inside jk g =>
      obtain ⟨v, w, cv, we, pl⟩ := va g
      exact ⟨v, w, q.le.trans cv, (we.trans s'.le).trans tail.le,
        pl.congr fun _ lj => install_before (lj.trans jk)⟩

def Cof (R : Rows) (A : ℕ → O) (j : ℕ) (a : Trace) (x : O) : Prop :=
  ∀ u < x, ∃ y < x, Play R A j (single j a) u y

theorem Cof.congr (h : Cof R A j a x) (l : ∀ k < j, A k = B k) : Cof R B j a x := by
  intro u hu
  obtain ⟨y, hy, p⟩ := h u hu
  exact ⟨y, hy, p.congr l⟩

theorem play_of_cofinal (h : ∀ j a, Outer j a t → j ≤ i ∧ Cof R A j a x)
    (l : u < x) : ∃ y < x, Play R A i t u y := by
  induction t generalizing u with
  | nil => exact ⟨u, l, .nil le_rfl⟩
  | cons j a r _ ihr =>
    obtain ⟨ji, c⟩ := h j a .here
    obtain ⟨d, dx, p⟩ := c u l
    obtain ⟨y, hy, q⟩ := ihr (fun j a g => h j a (.rest g)) dx
    exact ⟨y, hy, p.prepend ji q⟩

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Play.congr
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Play.visible
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.play_of_cofinal

