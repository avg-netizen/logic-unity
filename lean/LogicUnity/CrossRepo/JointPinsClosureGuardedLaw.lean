import LogicUnity.CrossRepo.JointPinsClosureAlignLimit

/-!
# Parameter closure throughout a segment with lower tests

The argument fixes an arbitrary point of the segment in every
positive test at stage one. If the point is the last level of
the reach, the tests below it force it to be a successor and
its maximality supplies an exact test.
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


theorem Guarded.next (G : Guarded q a) (h : q < a) (j : a ⋖ b) :
    Guarded q b := by
  intro z g l
  rcases l.eq_or_lt with rfl|l
  · exact .inl ⟨⟨_,j⟩,((G _ h le_rfl).test j).next j⟩
  exact G _ g (j.le_of_lt l)

theorem StartReach.aligned_below (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z : Quiet q c) (nz : o < q)
    (H : Guarded q a) (g : q < a) (v : a < t) : Aligned a t c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases J : Step a
  · exact T.steps hreg L Z nz H v.le a g J le_rfl
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder a
  have A := T.steps hreg L Z nz (H.next g w) (le_of_not_gt (w.2 v))
  exact A.at_limit hreg (H.next g w) a g w.le J
    (fun s h => le_of_not_gt (h.2 w.lt))

theorem StartReach.quiet_guarded (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z : Quiet q c) (nz : o < q)
    (G : Guarded q a) (g : q ≤ a) (v : a ≤ t) : Quiet a c := by
  have A := T.aligned hreg L Z nz
  intro n x y e j k i l z
  exact T.rigid_through hreg A Z G v e k (g.trans j) i l z.le

theorem StartReach.end_step (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z : Quiet q S) (nz : o < q)
    (G : Guarded q t) : Step t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder t
  have v := T.next.lt.trans_le T.end_le
  have k : t < S := by
    obtain ⟨_,_,e⟩ := T.lvl
    exact leastTop_lt_stageOne hreg e
  by_contra n
  have M : ∀ z < t, ∃ r < t, z < r := by
    intro z j
    by_contra! g
    exact n ⟨z,j,fun _ h u => h.not_ge (g _ u)⟩
  have R := (next_iff w).mpr (quiet_recurrent
    (T.quiet_guarded hreg L Z nz G v.le le_rfl) k v M)
  exact lt_irrefl t (Level.above T.lvl R le_rfl w.lt)

theorem StartReach.fixed_guarded_lt (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (G : Guarded q a) (g : q ≤ a) (v : a < t) : FixedParam S a := by
  classical
  rcases g.eq_or_lt with rfl|g
  · exact V
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have qt := T.next.lt.trans_le T.end_le
  intro b u
  have E' := reach_pin hreg V u (qt.trans l)
    (qt.trans_eq (T.max_end hreg).symm)
  rw [T.max_end hreg] at E'
  obtain ⟨c,h⟩ := hreg.noMaxOrder.exists_gt b
  have Z := no_cross_quiet hreg (enough_levels L) (qt.trans l) V Q c
  have A := T.aligned_below hreg L Z nz G g v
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
  obtain ⟨f,H,K⟩ := A _ _ _ E' h 1 (by decide) v le_rfl F low
  refine ⟨f,H.mono,fun _ m h => K _ m (show _ < a from h).le,?_,H.bound,H.keep⟩
  intro i j d
  interval_cases i
  · exact K _ d le_rfl
  exact (lt_irrefl b (low _ d)).elim

theorem StartReach.fixed_guarded (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (G : Guarded q a) (g : q ≤ a) (v : a ≤ t) : FixedParam S a := by
  rcases v.eq_or_lt with rfl|v
  · obtain ⟨r,w⟩ := T.end_step hreg L Q nz G
    have u := w.le_of_lt (T.next.lt.trans_le T.end_le)
    have M := T.fixed_guarded_lt hreg L Q nz V (G.restrict w.le) u w.lt
    have l : a < S := by
      obtain ⟨_,_,J⟩ := T.lvl
      exact leastTop_lt_stageOne hreg J
    exact no_reach_endpoint_failure hreg w M l u (g.trans_lt l) (T.max_end hreg)
  exact T.fixed_guarded_lt hreg L Q nz V G g v

theorem StartReach.fixed_finite (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (B : (Starts q a).Finite) (g : q ≤ a) (v : a ≤ t) : FixedParam S a := by
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  exact T.fixed_guarded hreg L Q nz V
    (T.guarded_finite hreg (T.aligned hreg L Q nz) Q v (v.trans_lt l) B) g v

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_guarded
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_finite
