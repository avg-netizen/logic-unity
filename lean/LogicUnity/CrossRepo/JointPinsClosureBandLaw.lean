import LogicUnity.CrossRepo.JointPinsClosureBandStep

/-!
# Finite successors in the initial reach at a quiet cut

The fixed segment can be extended simultaneously in all rows
having a suitable proper pin. Reflection of motions upgrades
quietness below stage one to quietness at every ceiling.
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
open JointPinsOneMarkFixedParamBridge
open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)

theorem StartReach.band (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q c) (nz : o < q) (I : IterSucc m q a) (v : a ≤ t) :
    Aligned a t c ∧ Immobile q a c := by
  induction m generalizing a with
  | zero =>
    obtain rfl := iterSucc_zero.mp I
    exact ⟨T.aligned hreg L Q nz,T.immobile hreg c⟩
  | succ m ih =>
    obtain ⟨r,j,w⟩ := I
    obtain ⟨A,D⟩ := ih j (w.le.trans v)
    exact ⟨T.next_aligned hreg A D w v ((iterSucc_le j).trans_lt w.lt) (finite_interval j),
      D.next A T.lvl w v⟩

theorem no_cross_quiet (H : NoCross q) (v : q < S)
    (V : FixedParam S q) (Z : Quiet q S) (c : Ω) : Quiet q c := by
  intro n x y e j _ i m low
  rcases lt_or_ge (y n) (S) with r|r
  · exact Z _ _ _ e j r _ m low
  refine (e.shape.le _ m.le).eq_or_lt.resolve_right ?_
  intro h
  have k := H _ _ _ e i m.le low
  have M := lower_row hreg e m h (oneMark_of_fixedParam hreg
    (low.trans v) (V.mono_left low.le)) (k.trans v) r
  obtain ⟨d,u,b,N⟩ := repeats_of_fixed hreg M (V.mono_left k.le) q v
  exact h.ne (Z _ _ _ N.2 b.le u 1 (by decide) low)

theorem StartReach.max_end (T : StartReach (o) q p t) :
    reachMaxE hreg q = t := by
  have v : q ≤ t := T.next.le.trans T.end_le
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have H := reachMaxE_isGreatest hreg (v.trans_lt l)
  exact le_antisymm
    (le_of_not_gt fun h => v.not_gt (Level.above T.lvl H.1 le_rfl h))
    (H.2 T.high)

theorem StartReach.fixed_inside (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (I : IterSucc m q a) (v : a < t) : FixedParam S a := by
  classical
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have qt := T.next.lt.trans_le T.end_le
  intro b u
  have E' := reach_pin hreg V u (qt.trans l)
    (qt.trans_eq (T.max_end hreg).symm)
  rw [T.max_end hreg] at E'
  obtain ⟨c,g⟩ := hreg.noMaxOrder.exists_gt b
  have Z := no_cross_quiet hreg (enough_levels L) (qt.trans l) V Q c
  have A := (T.band hreg L Z nz I v.le).1
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact v.trans l
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact (v.trans l).trans_le u
  · intro i j
    interval_cases i
    exacts [le_rfl,u]
  intro F low
  obtain ⟨f,H,K⟩ := A _ _ _ E' g 1 (by decide) v le_rfl F low
  refine ⟨f,H.mono,fun _ m h => K _ m (show _ < a from h).le,?_,H.bound,H.keep⟩
  intro i j d
  interval_cases i
  · exact K _ d le_rfl
  exact (lt_irrefl b (low _ d)).elim

theorem StartReach.fixed_band (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (I : IterSucc m q a) (v : a ≤ t) : FixedParam S a := by
  rcases v.eq_or_lt with h|h
  · subst a
    cases m with
    | zero =>
      rw [← iterSucc_zero.mp I]
      exact V
    | succ m =>
      obtain ⟨r,j,w⟩ := I
      have l : t < S := by
        obtain ⟨_,_,J⟩ := T.lvl
        exact leastTop_lt_stageOne hreg J
      exact no_reach_endpoint_failure hreg w (T.fixed_inside hreg L Q nz V j w.lt)
        l (iterSucc_le j) ((iterSucc_le j).trans_lt (w.lt.trans l)) (T.max_end hreg)
  exact T.fixed_inside hreg L Q nz V I h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.band
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_band
