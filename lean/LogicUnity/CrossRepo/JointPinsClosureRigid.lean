import LogicUnity.CrossRepo.JointPinsClosureReach

/-!
# A strict gap forces a same-roof stage-one motion in ZFC

At a proposed first failure of reach, every mixed test row ends in
the initial reach interval. If the stage-one roof is rigid, replace
the low prefix of each such row by one common low point. Reflect the
enlarged test, retaining a least-top witness below this point, then
put the original prefix back. No full charts or measures are used.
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


theorem core_of_rigid (H : Rigid (o) S) : Core S := by
  classical
  suffices main : ∀ c, S ≤ c → Reach S c from fun _ j => main _ j.le
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro sc
    refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => sc⟩,?_⟩
    intro F low
    obtain ⟨t,w,L,d,ws,b⟩ := level_between hreg F
    obtain ⟨A,i,_,k⟩ := L.test (z:=(o)) (S)
    let G := insert w (F ∪ A)
    have j : F ⊆ G := fun r m => by simp [G,m]
    have l : A ⊆ G := fun r m => by simp [G,m]
    have W : w ∈ G := Finset.mem_insert_self _ _
    obtain ⟨f,m,B,K⟩ := reflect_below_stageOne hreg G
    have D : PosCopy S (o) G f :=
      ⟨m,fun p _ u => (no_bottom hreg p u).elim,B,K⟩
    have u := (k _ l f D).trans_lt (m _ (l i) _ W d)
    have v (r) (s : r ∈ F) (x : S ≤ r) := m _ W _ (j s) (ws.trans_le x)
    have V := D.restrict j
    refine ⟨resetAt S f,reset_order V.mono b (fun _ s x => u.trans (v _ s x)),
      fun _ _ e => if_pos e,fun _ _ e => (lt_irrefl c (low _ e)).elim,?_,?_⟩
    · intro r s
      rcases lt_or_ge r S with r'|r'
      · exact (show resetAt S f r = r from if_pos r').trans_lt r'
      exact (show resetAt S f r = f r from if_neg r'.not_gt).trans_lt (V.bound _ s)
    intro n x y e mem
    rcases lt_or_ge (y n) S with a|a
    · exact all_low e a _
    have R := ih _ (low _ (mem _ le_rfl).2) a
    have t' : S ≤ x n := le_of_not_gt fun b =>
      a.not_gt (noCross_stageOne hreg _ _ _ e _ le_rfl b)
    refine keep_with_anchor e mem V.mono t' (rigid_low hreg H e R)
      (V.keep _ _ _ e mem) (f w) (fun _ s d' => (b _ s d').trans_lt u)
      (fun _ s d' => (v _ s d').le) ?_
    intro i _ le eq hi
    have g := anchor_reach hreg H e R i le (hi _ le_rfl le) eq w ws
    have q := K _ _ _ g (by
      rintro (_|p) k
      · exact ⟨W,W⟩
      have z := mem (i+p) (by omega)
      exact ⟨j z.1,j z.2⟩)
    refine q.congr ?_ ?_ <;> rintro (_|p) _ <;> rfl

theorem close_of_rigid (H : Rigid (o) S) : S = C :=
  (iterCore_eq_coreLimit_iff_core hreg 1).mpr (core_of_rigid hreg H)

theorem gap_motion (gap : S < C) : ∃ p q, Motion (o) S p q := by
  by_contra! h
  exact gap.ne (close_of_rigid hreg h)

theorem close_of_pinned (H : PinnedDownBelow S) : S = C :=
  close_of_rigid hreg (pinned_rigid _ H _)

theorem gap_at_stage (gap : S < C) :
    ∃ p q t, EndAt p t ∧ q < t ∧ t < S ∧ Motion (o) S p q ∧
      (∀ r ∈ Set.Icc p q, ¬ PinnedBelowBelow S r) ∧
      (∀ r < p, ∀ v, ¬ Motion (o) S r v) := by
  obtain ⟨p,⟨q,m⟩,h⟩ := (@wellFounded_lt Ω _ _).has_min
    {p | ∃ q, Motion (o) S p q} (gap_motion hreg gap)
  obtain ⟨t,T⟩ := endpoint hreg (m.1.trans m.hi)
  exact ⟨p,q,t,T,m.end_lt T,T.below hreg,m,fun r i => m.unpinned i.1 i.2,
    fun r l v h' => h r ⟨v,h'⟩ l⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.core_of_rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.close_of_rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.gap_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.close_of_pinned
#print axioms LogicUnity.CrossRepo.JointPinsClosure.gap_at_stage

