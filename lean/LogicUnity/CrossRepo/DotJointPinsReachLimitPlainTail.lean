import LogicUnity.CrossRepo.DotJointPinsReachLimitPlain

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitPlain
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v p : Ω}

/-- A plain cofinal root has cofinally many ordinary reach children
under completely general earlier child controls. Multiple sources
are absorbed by the least source before finding the first plain child. -/
theorem plain_child_cofinal (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j)
    (N : ¬IncomingPin d j) :
    ∀ z < j, ∃ v, z < v ∧ v < j ∧ Reach v j ∧ ¬IncomingPin d v ∧ ¬ReachCofinal v v := by
  intro z Z
  obtain ⟨p,G,L,R⟩ := Q _ (max_lt M.choose_spec.1 Z)
  have dp := (le_max_left _ _).trans_lt G
  have zp := (le_max_right _ _).trans_lt G
  obtain ⟨u,A,T,K⟩ := Q.next_parent R L
  by_cases I : IncomingPin d u
  · let O := {b | b ≤ p ∧ ∃ v, p < v ∧ v < j ∧ Reach v j ∧ PinnedFrom d b v}
    obtain ⟨b,P⟩ := I
    have bb := le_of_not_gt fun Y => A.gap _ Y P.lt P.reach
    obtain ⟨b,⟨bb,w,pw,wj,W,P⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min O
      ⟨b,bb,u,A.lt,K,T,P⟩
    obtain ⟨r,wr,rj,Last⟩ := no_input_bound hreg U P wj B M N
    obtain ⟨a,ra,aj,A'⟩ := Q _ rj
    obtain ⟨v,⟨wv,vj,V,New⟩,First⟩ := (@wellFounded_lt Ω _ _).has_min
      {v | w < v ∧ v < j ∧ Reach v j ∧ ¬PinnedFrom d b v}
      ⟨a,wr.trans_lt ra,aj,A',Last _ ra aj⟩
    have Active := (ChainActive.before hreg (.inr M) V (dp.trans (pw.trans wv)).le).resolve_left
      (dp.trans (pw.trans wv)).ne'
    have NC : ¬ReachCofinal v v := by
      intro R
      have Limit : InputLimit b v := by
        refine ⟨P.lt.trans wv,?_⟩
        intro x h
        obtain ⟨u,g,k,T⟩ := R _ (max_lt wv h)
        have L := (le_max_left _ _).trans_lt g
        have J := reach_trans T V
        have Pin : PinnedFrom d b u := by
          by_contra No
          exact First u ⟨L,k.trans vj,J,No⟩ k
        exact ⟨u,_,(le_max_right _ _).trans_lt g,k,Pin.lt,Pin.pin.choose_spec⟩
      exact New (InputLimit.at_active hreg U Limit P.low (vj.le.trans B) Active)
    refine ⟨_,zp.trans (pw.trans wv),vj,V,?_,NC⟩
    rintro ⟨c,C⟩
    have hbc : b ≤ c := le_of_not_gt fun H =>
      Min c ⟨(H.trans_le bb).le,v,pw.trans wv,vj,V,C⟩ H
    rcases hbc.eq_or_lt with rfl|hb
    · exact New C
    rcases le_or_gt c w with H|H
    · exact New (pinned_trans hreg (P.trim hreg hb (C.reach.lower H wv.le)) C)
    have R' := reach_trans C.reach V
    have Pin : PinnedFrom d b c := by
      by_contra No
      exact First c ⟨H,C.lt.trans vj,R',No⟩ C.lt
    exact New (pinned_trans hreg Pin C)
  exact ⟨u,zp.trans A.lt,K,T,I,A.no_cofinal⟩

theorem plain_tail_without_unique_sources (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j)
    (N : ¬IncomingPin d j) (E : EarlierSourceTests (o) d j t δ) :
    GuardTail d j t δ := by
  refine ⟨M.choose_spec.1,B,?_⟩
  intro z Z
  obtain ⟨v,G,L,R,Plain,NC⟩ := plain_child_cofinal hreg U B M Q N _
    (max_lt M.choose_spec.1 Z)
  have dv := (le_max_left _ _).trans_lt G
  obtain ⟨r,H,A⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower dv.le (L.le.trans B)) dv NC
  have Act := ChainActive.before hreg (.inr M) (reach_trans A.reach R) H
  obtain ⟨_,C⟩ := E _ L (no_step_of_reach R L) _ Act A
  exact ⟨_,(le_max_right _ _).trans_lt G,L,R,C.row.plain hreg Plain NC⟩

#print axioms plain_child_cofinal
#print axioms plain_tail_without_unique_sources

end LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail

