import LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v p : Ω}

theorem a_missing_origin_stops (U : QuietObstruction q d t δ)
    (P : PinnedFrom d b v) (K : v < j) (B : j ≤ t) (M : AnyMotion (o) d j)
    (N : ¬PinnedFrom d b j) :
    ∃ r, v ≤ r ∧ r < j ∧ ∀ w, r < w → w < j → ¬PinnedFrom d b w := by
  by_contra! X
  have T : InputLimit b j := by
    refine ⟨P.lt.trans K,?_⟩
    intro a h
    obtain ⟨w,g,s,H⟩ := X _ (le_max_left _ _) (max_lt K h)
    exact ⟨w,_,(le_max_right _ _).trans_lt g,s,H.lt,H.pin.choose_spec⟩
  exact N (InputLimit.at_active hreg U T P.low B M)

/-- Cofinal reach children can be chosen with no ancestors extraneous
to the limit. It is not necessary for the limit itself to be unpinned. -/
theorem compatible_child_cofinal (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j) :
    ∀ z < j, ∃ v, z < v ∧ v < j ∧ Reach v j ∧ ¬ReachCofinal v v ∧
      ∀ b, PinnedFrom d b v → PinnedFrom d b j := by
  classical
  intro z Z
  obtain ⟨p,G,L,R⟩ := Q _ (max_lt M.choose_spec.1 Z)
  have dp := (le_max_left _ _).trans_lt G
  have zp := (le_max_right _ _).trans_lt G
  obtain ⟨u,A,T,K⟩ := Q.next_parent R L
  by_cases I : ∃ b, PinnedFrom d b u ∧ ¬PinnedFrom d b j
  · let O := {b | b ≤ p ∧ ¬PinnedFrom d b j ∧
      ∃ v, p < v ∧ v < j ∧ Reach v j ∧ PinnedFrom d b v}
    obtain ⟨b,P,N⟩ := I
    have bb := le_of_not_gt fun Y => A.gap _ Y P.lt P.reach
    obtain ⟨b,⟨bb,N,w,pw,wj,W,P⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min O
      ⟨b,bb,N,u,A.lt,K,T,P⟩
    obtain ⟨r,wr,rj,Last⟩ := a_missing_origin_stops hreg U P wj B M N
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
    refine ⟨_,zp.trans (pw.trans wv),vj,V,NC,?_⟩
    intro c C
    by_contra Nc
    have hbc : b ≤ c := le_of_not_gt fun H =>
      Min c ⟨(H.trans_le bb).le,Nc,v,pw.trans wv,vj,V,C⟩ H
    rcases hbc.eq_or_lt with rfl|hb
    · exact New C
    rcases le_or_gt c w with H|H
    · exact New (pinned_trans hreg (P.trim hreg hb (C.reach.lower H wv.le)) C)
    have R' := reach_trans C.reach V
    have Pin : PinnedFrom d b c := by
      by_contra No
      exact First c ⟨H,C.lt.trans vj,R',No⟩ C.lt
    exact New (pinned_trans hreg Pin C)
  exact ⟨u,zp.trans A.lt,K,T,A.no_cofinal,fun b H => of_not_not fun N => I ⟨b,H,N⟩⟩

structure OneOrigin (d b j : Ω) : Prop where
  pin : PinnedFrom d b j
  one : ∀ a, PinnedFrom d a j → a = b

include hreg

theorem OneOrigin.plain_origin (H : OneOrigin d b j) : ¬IncomingPin d b := by
  rintro ⟨a,A⟩
  exact A.lt.ne (H.one _ (pinned_trans hreg A H.pin))

theorem OneOrigin.compatible (H : OneOrigin d b j) (c : b < v)
    (R : Reach v j) (A : ∀ a, PinnedFrom d a v → PinnedFrom d a j) : OneOrigin d b v :=
  ⟨H.pin.trim hreg c R,fun a P => H.one _ (A _ P)⟩

#print axioms compatible_child_cofinal
#print axioms OneOrigin.plain_origin
#print axioms OneOrigin.compatible

end LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail

