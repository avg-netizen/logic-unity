import LogicUnity.CrossRepo.HeightWilkenPatternShrink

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

/-!
# All letters are cofinally available along a row-two chain

For a rank j letter, play its argument below the next anchor. Every
letter needed there has rank at most j+1. Lower ranks lift along row
two. Since the next anchor is a limit there remains a point past the
argument, and row one copies the letter back below the current anchor.
-/

def Anchored (R : Rows) (A : ℕ → O) (N : ℕ) : Prop :=
  ∀ i ≤ N, Links R A i (A i)

theorem Anchored.ordered (h : Anchored R A N) : Ordered A (N+1) :=
  fun j hj k kj => (h j (Nat.le_of_lt_succ hj) k kj).1

theorem install_original (A : ℕ → O) (j : ℕ) : install A j (A j) = A := by
  funext k
  rcases eq_or_ne k j with rfl|kj
  · exact install_same ..
  · exact if_neg kj

include hR

theorem Anchored.lift (h : Anchored R A N) (jk : j ≤ k) (hk : k ≤ N)
    (p : Cof R A j a (A j)) : Cof R A j a (A k) := by
  rcases jk.eq_or_lt with rfl|jk
  · exact p
  · exact p.lift hR (h _ hk _ jk).2 (h.ordered j (by omega))

theorem Anchored.play_letter (h : Anchored R A N)
    (hj : j < N) (ha : Good F N a) (b : value F N a < F.Ω (j+2))
    (prior : ∀ k s, Outer k s a → Cof R A k s (A k)) :
    Cof R A j a (A j) := by
  have dj := h (j+1) hj j (Nat.lt_succ_self j)
  have prep : ∀ k s, Outer k s a → k ≤ j+1 ∧ Cof R A k s (A (j+1)) := by
    intro k s mem
    have rank : k ≤ j+1 := by
      have u := (mem.le F N).trans_lt b
      exact le_of_not_gt fun l => u.not_ge (Omega_succ_le_theta_high F.ladder l
        (mem.visible.valid ha).1 _)
    exact ⟨rank, h.lift hR rank hj (prior k s mem)⟩
  obtain ⟨e, lt, pl⟩ := play_of_cofinal prep dj.1
  have lim := RnChainVeblenCube.isSuccLimit_of_rowTwo_right hR dj.1 dj.2
  have row := RnSerialCalibration.rows2_rows1 hR dj.2
  refine cofinal_of_reach hR (h j hj.le) row (e := e) ?_ (Order.lt_succ e) (lim.succ_lt lt)
  rw [install_original]
  exact pl

theorem Anchored.all_letters (h : Anchored R A N) (vt : Good F N t) :
    ∀ j a, Outer j a t → Cof R A j a (A j) := by
  induction t with
  | nil => intro j a m; cases m
  | cons j a r iha ihr =>
    obtain ⟨hj, ha, b, hr, _⟩ := vt.parts
    intro k s mem
    cases mem with
    | here => exact h.play_letter hR hj ha b (iha ha)
    | rest q => exact ihr hr _ _ q

theorem Anchored.start_pos (h : Anchored R A N) (hN : 0 < N) : 0 < A 0 := by
  have p := h N le_rfl 0 hN
  exact (RnChainVeblenCube.isSuccLimit_of_rowTwo_left hR p.1 p.2).bot_lt

theorem Anchored.realize (h : Anchored R A N) (F : Frame) (hN : 0 < N)
    (hx : x < thetaSup F.Ω N 0) (hu : u < A 0) :
    ∃ t y, Good F N t ∧ value F N t = x ∧ y < A 0 ∧ Play R A 0 t u y := by
  obtain ⟨t, vt, rfl⟩ := below_threshold F hN hx
  have lo := hx.trans (thetaSup_lt F.ladder hN)
  have p : ∀ j a, Outer j a t → j ≤ 0 ∧ Cof R A j a (A 0) := by
    intro j a m
    have l : j ≤ 0 :=
      le_of_not_gt fun g => ((m.le F N).trans_lt lo).not_ge
        (Omega_succ_le_theta_high F.ladder g (m.visible.valid vt).1 _)
    exact ⟨l, h.lift hR l hN.le (h.all_letters hR vt j a m)⟩
  obtain ⟨y, hy, pl⟩ := play_of_cofinal p hu
  exact ⟨t, y, vt, rfl, hy, pl⟩

theorem Anchored.lower (h : Anchored R A N) (F : Frame) (hN : 0 < N) :
    thetaSup F.Ω N 0 ≤ A 0 := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨t, y, vt, rfl, hy, pl⟩ := h.realize hR F hN hx (h.start_pos hR hN)
  exact (value_le_end hR hN vt (hx.trans (thetaSup_lt F.ladder hN)) pl).trans_lt hy

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Anchored.all_letters
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Anchored.realize
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Anchored.lower

