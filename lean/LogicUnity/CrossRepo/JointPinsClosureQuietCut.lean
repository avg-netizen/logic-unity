import LogicUnity.CrossRepo.JointPinsClosureQuietLaw

/-!
# Closure at quiet cuts

If a fixed predecessor is a level or has no coordinate crossing it,
then quietness strictly below stage one suffices to fix the successor.
The level case uses reflection and repetition of motions to recover
quietness at arbitrary roofs.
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


open JointPinsOneMarkFixedParamBridge

theorem quiet_lift (L : Level q) (V : FixedParam S q) (Z : Quiet q S) (c : Ω) :
    FixedThrough q c := by
  intro n x y e j _ i m low
  refine (e.shape.le _ m.le).eq_or_lt.resolve_right ?_
  intro h
  have k : y i ≤ q := le_of_not_gt fun d => low.not_gt (Level.above L e m.le d)
  have g := h.trans_le k
  rcases lt_or_ge (y n) (S) with r|r
  · exact h.ne (Z _ _ _ e j.le r _ m g)
  have l : q < S := by
    obtain ⟨_,_,v⟩ := L
    exact leastTop_lt_stageOne hreg v
  have M := lower_row hreg e m h (oneMark_of_fixedParam hreg
    (g.trans l) (V.mono_left low)) (k.trans_lt l) r
  obtain ⟨d,u,b,N⟩ := repeats_of_fixed hreg M (V.mono_left k) q l
  exact h.ne (Z _ _ _ N.2 b.le u 1 (by decide) g)

theorem successor_quiet_level (L : Level q) (w : q ⋖ p) (l : p < S)
    (V : FixedParam S q) (Z : Quiet q S) : FixedParam S p := by
  intro b u
  have B : FixedThrough p b := by
    intro n x y e j r i m d
    rcases d.eq_or_lt with rfl|k
    · exact le_antisymm (e.shape.le _ m.le)
        (le_of_not_gt fun h => (lt_irrefl _) (Level.above (successor_level hreg L w) e m.le h))
    exact quiet_lift hreg L V Z b n _ _ e (w.lt.trans j) r i m (w.le_of_lt k)
  exact age_over_level (successor_level hreg L w) B (V b u) l le_rfl

include hreg in
theorem cut_cases (D : NoCross q) : Level q ∨ LimitOfTops q := by
  by_cases H : Level q
  · exact .inl H
  refine .inr (cofinal_levels hreg D ?_)
  intro r l
  by_contra! g
  have k : r ⋖ q := ⟨l,fun a b h => b.not_ge (g a h)⟩
  have N : ¬ Level r := fun z => H (successor_level hreg z k)
  have nz : o < r := (botElem_le hreg _).lt_of_ne
    (fun e => N (e ▸ level_bottom hreg))
  have U : Age (o) r q := (age_iff hreg nz l.le).mpr (by
    intro a J u
    exact le_of_not_gt (fun h => N (le_antisymm (k.le_of_lt h) u ▸ J)))
  exact (lt_irrefl q) (D _ _ _ U 1 le_rfl l)

theorem successor_quiet (D : NoCross q) (w : q ⋖ p) (l : p < S)
    (V : FixedParam S q) (Z : Quiet q S) : FixedParam S p := by
  by_cases I : InputRigid (o) q
  · obtain ⟨t,U⟩ := endpoint hreg (w.lt.trans l)
    rcases cut_cases hreg D with B|L
    · exact successor_quiet_level hreg B w l V Z
    rcases U.1.eq_or_lt with rfl|j
    · exact successor_quiet_level hreg U.2.1 w l V Z
    have nz : o < q := (botElem_le hreg _).lt_of_ne (by
      intro e
      exact j.not_ge (U.2.2 _ (e ▸ level_bottom hreg) le_rfl))
    have R := reach_when_quiet hreg L Z (U.age hreg nz) (U.below hreg).le
    have F : (Earlier q).Finite :=
      Set.finite_empty.subset (fun _ m => (lt_irrefl q (D _ _ _ m.2 _ le_rfl m.1)).elim)
    have T : StartReach (o) q p t :=
      ⟨w,le_of_not_gt (w.2 j),U.2.1,finite_floor_test F,R,I⟩
    exact T.close_quiet hreg L Z nz V l
  unfold InputRigid at I
  push Not at I
  obtain ⟨a,b,M⟩ := I
  exact successor_of_motion hreg w l V M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_quiet
