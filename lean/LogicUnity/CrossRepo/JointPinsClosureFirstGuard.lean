import LogicUnity.CrossRepo.JointPinsClosureNetReach

/-!
# Finite tests at a limit and its reach endpoint

A limit of relative levels has a lower test supported through its
own greatest reach. If all earlier points have tests through their
immediate successors, the first failure of that condition reaches
exactly two steps further.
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


open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)
variable {r s' : Ω}

theorem StartReach.net_guard (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q)
    (N : LevelNet q d S) (g : q < d) (v : d ≤ t) :
    LowerTest q d (reachMaxE hreg d) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder (reachMaxE hreg d)
  have k : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have H := reachMaxE_isGreatest hreg (v.trans_lt k)
  have h : reachMaxE hreg d ≤ t :=
    le_of_not_gt fun l => v.not_gt (Level.above T.lvl H.1 le_rfl l)
  exact Classical.byContradiction fun n => w.lt.not_ge
    (H.2 (T.net_next hreg L Q nz N g v H.1 w (le_of_not_gt (w.2 (h.trans_lt k))) n))

include hreg in
theorem guard_first_short (G : ∀ z < d, Guarded q z) (S' : ¬Step d)
    (g : q < a) (l : a < d) (k : a < r) (u : r < b) (R : Reach a b) :
    False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,w⟩ := exists_covBy_of_noMaxOrder a
  have j : s < d := (le_of_not_gt (w.2 l)).lt_of_ne fun e => S' ⟨_,e ▸ w⟩
  have v := g.trans w.lt
  have H := ((G _ j).test ⟨_,w⟩ v le_rfl).to_level v.le
  obtain ⟨p,y⟩ := exists_covBy_of_noMaxOrder s
  have e := (le_of_not_gt (w.2 k)).trans_lt u
  exact (prefix_level_iff v y).mp H (JointPinsLaneThresholds.E1_of_reach g w.le y.le
    (R.lower (w.le.trans y.le) (le_of_not_gt (y.2 e))))

theorem StartReach.first_guard (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q)
    (g : q < d) (v : d ≤ t) (G : ∀ z < d, Guarded q z)
    (B : ¬ GuardedAt q d) (w : d ⋖ r) (j : r ⋖ b) :
    Reach d b ∧ reachMaxE hreg d = b ∧ LowerTest q d b := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have K : ¬ Step d := by
    rintro ⟨a,y⟩
    refine B (.inl ⟨⟨_,y⟩,?_⟩)
    rcases (y.le_of_lt g).eq_or_lt with rfl|h
    · exact ((LowerTest.base _).raise y.le).next y
    exact (((G _ y.lt) _ h le_rfl).test y).next y
  have k : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have M : ∀ z < d, ∃ a < d, z < a := by
    intro z l
    by_contra! k
    exact K ⟨z,l,fun _ h u => h.not_ge (k _ u)⟩
  have A := T.aligned hreg L Q nz
  have Y : Quiet d S := by
    intro n x y e u z i m h
    rcases lt_trichotomy (x i) q with l|l|l
    · exact Q _ _ _ e (g.le.trans u) z _ m l
    · exact l.trans ((T.q_iff hreg e m).mp l).symm
    exact T.held hreg A e z m l (h.le.trans v) (G _ h _ l le_rfl)
  have U := quiet_recurrent Y (v.trans_lt k) g M
  have R := (next_iff w).mpr U
  have D : ¬LowerTest q d r := by
    intro H
    apply B
    refine .inr ⟨K,U,fun a m => ?_⟩
    exact H.raise (le_of_not_gt (w.2 m.lt))
  have N := T.guard_net hreg L Q nz g v K G
  have rt : r ≤ t := le_of_not_gt fun z => v.not_gt (Level.above T.lvl R le_rfl z)
  have W := T.net_next hreg L Q nz N g v R j (le_of_not_gt (j.2 (rt.trans_lt k))) D
  have W' := reachMaxE_isGreatest hreg (v.trans_lt k)
  have z := W'.2 W
  have h : reachMaxE hreg d = b := by
    refine le_antisymm (le_of_not_gt ?_) z
    intro l
    let F := ({q,d,r,b} : Finset Ω)
    have m : q ∈ F := by simp [F]
    have n : d ∈ F := by simp [F]
    have y : r ∈ F := by simp [F]
    have s : b ∈ F := by simp [F]
    obtain ⟨f,H⟩ := E.respond W'.1 F (by
      intro z h
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      exacts [g.trans (w.lt.trans (j.lt.trans l)),w.lt.trans (j.lt.trans l),
        j.lt.trans l,l])
    exact guard_first_short hreg G K
      ((H.fix _ m g).ge.trans_lt (H.mono _ m _ n g)) (H.bound _ n)
      (H.mono _ n _ y w.lt) (H.mono _ y _ s j.lt)
      (H.keep _ _ _ W (fun _ _ => ⟨n,s⟩))
  exact ⟨W,h,h ▸ T.net_guard hreg L Q nz N g v⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.net_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.first_guard
