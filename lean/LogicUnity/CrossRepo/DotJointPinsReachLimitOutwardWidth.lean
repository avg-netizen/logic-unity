import LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardShape

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardWidth
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b p w c q d t δ : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem lower_motion_head (M : Motion b c a w) (B : b < a) (L : p ≤ b) :
    Motion p c a w := by
  classical
  rcases L.eq_or_lt with rfl|L
  · exact M
  have A : a < c := M.1.trans M.hi
  have W : w < c := M.2.shape.right 1 2 (by decide) le_rfl
  refine ⟨M.1,unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i j h r
    have I : i ≤ 2 := h.le.trans r
    interval_cases i <;> interval_cases j
    exacts [L.trans B,(L.trans B).trans A,A]
  · intro i j h r
    have I : i ≤ 2 := h.le.trans r
    interval_cases i <;> interval_cases j
    exacts [L.trans (B.trans M.1),(L.trans B).trans A,W]
  · intro j h
    interval_cases j
    exacts [le_rfl,M.1.le,le_rfl]
  intro F LF
  obtain ⟨f,P⟩ := M.2.respond F LF
  refine ⟨f,P.mono,fun z m Z => P.fix _ m (Z.trans L),?_,P.bound,P.keep⟩
  intro j r m
  interval_cases j
  · exact P.fix _ m L
  · exact P.pin 1 (by decide) m
  exact (lt_irrefl _ (LF _ m)).elim

include hreg in
/-- A long outgoing row with a fixed earlier prefix already
contains a one-coordinate bottom-anchored motion at the original
right roof. This is a reduction of arbitrary width, not a
width-two assumption. -/
theorem outward_motion_reduce_width
    (e : E n x y) (s : i < n) (X : x i = a) (Y : y i = w) (AW : a < w)
    (BO : o < a) (Agree : ∀ m < i, x m = y m) :
    Motion (o) (y n) a w := by
  classical
  let x' := Function.update x n (y n)
  have e' := e.weaken (e:=y n) (c:=y n) (e.shape.le _ le_rfl) le_rfl le_rfl
    (fun _ h => e.shape.right _ _ h le_rfl) (.inl (Nat.zero_lt_of_lt s))
  have e' : E n x' y := by simpa only [x',Function.update_eq_self] using e'
  have Xn : x' n = y n := Function.update_self ..
  have Xi : x' i = a := (Function.update_of_ne s.ne _ _).trans X
  by_cases Z : i = 0
  · subst i
    let f (j : ℕ) := if j = 0 then 0 else n
    have R : E 1 (cons a (fun _ => y n)) (cons w (fun _ => y n)) := by
      refine (e'.restrict (m:=1) (φ:=f) ?_ rfl (by simp [f])).congr ?_ ?_
      · intro i j h r
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        simpa [f] using s
      · intro j h
        interval_cases j
        · exact Xi
        · exact Xn
      · intro j h
        interval_cases j
        · exact Y
        · rfl
    have H := R.param (p:=o) BO
    exact ⟨AW,H⟩
  have ip : 0 < i := Nat.pos_of_ne_zero Z
  have bA := (e.shape.left _ _ ip s.le).trans_eq X
  have FY := Agree 0 ip
  have FX : x' 0 = x 0 := Function.update_of_ne (Nat.zero_lt_of_lt s).ne _ _
  let f (j : ℕ) := if j = 0 then 0 else if j = 1 then i else n
  have H : E 2 (triple (x 0) a (y n)) (triple (x 0) w (y n)) := by
    refine (e'.restrict (m:=2) (φ:=f) ?_ rfl (by simp [f])).congr ?_ ?_
    · intro i' j h r
      have I : i' ≤ 2 := h.le.trans r
      interval_cases i' <;> interval_cases j <;> simp [f,ip,s, Nat.zero_lt_of_lt s] at *
    · intro j h
      interval_cases j
      · exact FX
      · exact Xi
      · exact Xn
    · intro j h
      interval_cases j
      · exact FY.symm
      · exact Y
      · rfl
  exact lower_motion_head ⟨AW,H⟩ bA (botElem_le hreg _)

#print axioms lower_motion_head
#print axioms outward_motion_reduce_width
end LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardWidth
