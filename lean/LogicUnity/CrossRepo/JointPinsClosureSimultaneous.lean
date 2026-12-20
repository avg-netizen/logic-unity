import LogicUnity.CrossRepo.JointPinsClosureKeepLast

/-!
# Simultaneous finite successor reset

Whenever a fixed proper q admits responses fixing its prefix,
one can reset every finite successor of q together in an arbitrary
positive copy. This applies even when q is itself a limit of points
reaching it. It upgrades age and fixed parameter closure throughout
the finite interval.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsFiniteGapRigidity

include hreg in
theorem AnchorThrough.reset (A : AnchorThrough q c) (D : LongRigid (o) q)
    (v : a ≤ c) : ResetsAt q a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro F f B
    refine ⟨B.mono,fun _ _ l => back_low (.inl l),fun _ => B.bound,?_⟩
    intro n x y e M
    by_cases h : NearLayer q (y n)
    · have Y (i) (j : i ≤ n) : NearLayer q (y i) := by
        rcases j.eq_or_lt with rfl|j
        exacts [h,h.down (e.shape.right _ _ j le_rfl).le]
      exact e.congr (fun _ j => (back_low ((Y _ j).down (e.shape.le _ j))).symm)
        (fun _ j => (back_low (Y _ j)).symm)
    by_cases Y : ∃ i < n, FiniteLayer q (y i)
    · obtain ⟨i,j,U⟩ := Y
      have A' : AnchorThrough q a := fun _ _ _ e d => A _ _ _ e (d.trans_le v)
      exact B.keep_finite hreg D A' (fun _ u => ih _ u (u.le.trans v)) e M h j U
    push Not at Y
    by_cases X : ∃ i < n, FiniteLayer q (x i)
    · obtain ⟨i,j,U⟩ := X
      exact B.keep_moving hreg D e M h Y j U
    push Not at X
    exact B.keep_last hreg D e M h Y X

theorem ResetsAt.age (J : ResetsAt q a) (V : Age q a b)
    (U : NearLayer q p) (l : p < a) : Age p a b := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l.trans_le V.le
  · intro i k
    interval_cases i
    exacts [le_rfl,V.le]
  intro F low
  obtain ⟨B,Y,C',L⟩ := close_test (insert q F)
  have Q := Y (Finset.mem_insert_self _ _)
  have I : F ⊆ B := fun _ m => Y (Finset.mem_insert_of_mem m)
  obtain ⟨f,H⟩ := E.respond V B (by
    intro z j
    obtain ⟨r,m,t⟩ := L _ j
    exact t.trans_lt ((Finset.mem_insert.mp m).elim
      (fun e => e.trans_lt (V.lo.trans_le V.le)) (low _)))
  have G : Based q a B f :=
    ⟨⟨H.mono,H.fix,H.bound,H.keep⟩,C',Q,H.pin 0 (by decide) Q⟩
  have K := (J B f G).restrict I
  refine ⟨_,K.mono,fun _ _ b => back_low (U.down b.le),?_,K.bound,K.keep⟩
  intro i j m
  interval_cases i
  · exact back_low U
  exact (lt_irrefl b (low _ m)).elim

include hreg in
theorem AnchorThrough.fixed (A : AnchorThrough q a) (D : LongRigid (o) q)
    (V : FixedParam a q) (U : FiniteLayer q p) (l : p < a) : FixedParam a p :=
  fun b k => (A.reset hreg D le_rfl).age (V b k) (.inr U) l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AnchorThrough.reset
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AnchorThrough.fixed
