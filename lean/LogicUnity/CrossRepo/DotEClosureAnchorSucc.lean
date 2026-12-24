import LogicUnity.CrossRepo.DotEClosureSubcapCover
import LogicUnity.CrossRepo.JointPinsClosureBoundary

namespace LogicUnity.CrossRepo.DotEClosureAnchorSucc
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsClosureLimitHorizon
open DotEClosureSubcapSweep DotEClosureSubcapCover
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg:OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {b w x y m a : Ω}

/-- The three-hypothesis anchor-successor configuration suggested
in the handoff, omitting the actual greatest-reach and no-before
requirements. -/
structure SimpleAnchor (b w x y m a:Ω) : Prop where
  gap : b<w ∧ w<x ∧ x<y ∧ y<m
  step : m⋖a
  roof : PrefixLevel b m
  motion : Motion b a x y
  mark : Marked (Response 2 (triple b x a) (triple b y a) E E) a w w

/-- A motion cannot send a later point to the immediate successor
of its fixed bottom. Test that successor itself and the later pin. -/
theorem motion_not_first_successor (Q:Motion (o) a x y) (K:o⋖w) :
    w<x := by
  have wx:w≤x:=le_of_not_gt (K.2 Q.lo)
  refine wx.lt_of_ne ?_
  intro eq
  obtain ⟨f,R⟩:=Q.2.respond {o,w,y} (by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    exacts [Q.lo.trans (Q.1.trans Q.hi),(eq.trans_lt Q.1).trans Q.hi,Q.hi])
  have fo:f (o)=o:=R.pin 0 (by decide) (by simp [triple,cons])
  have fy:f y=x:=R.pin 1 (by decide) (by simp [triple,cons])
  exact K.2 ((fo.symm.trans_lt (R.mono _ (by simp [triple,cons]) _ (by simp [triple,cons]) K.lt)))
    ((R.mono _ (by simp [triple,cons]) _ (by simp [triple,cons]) (eq.trans_lt Q.1)).trans_eq (fy.trans eq.symm))

theorem first_successor_marked (Q:Motion (o) a x y) (K:o⋖w) (wx:w<x) :
    Marked (Response 2 (triple (o) x a) (triple (o) y a) E E) a w w := by
  refine ⟨{o,w},?_,?_⟩
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    exacts [K.lt.trans (wx.trans (Q.1.trans Q.hi)),wx.trans (Q.1.trans Q.hi)]
  intro F f R H
  have fo:f (o)=o:=R.pin 0 (by decide) (H (by simp [triple,cons]))
  exact le_of_not_gt (K.2 (fo.symm.trans_lt (R.mono _ (H (by simp [triple,cons])) _ (H (by simp [triple,cons])) K.lt)))

/-- An existing BoundaryMotion yields the simplified configuration
with its mark just one ordinal successor above the bottom.
Thus proving that simplified configuration universally impossible
would already prove the full E closure via the earlier theorem. -/
theorem boundary_to_simple (H:BoundaryMotion (o) m) :
    ∃ w x y a,SimpleAnchor (o) w x y m a := by
  classical
  haveI : NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨a,x,y,K,L,Q⟩:=H
  obtain ⟨w,W⟩:=exists_covBy_of_noMaxOrder (o)
  have wx:=motion_not_first_successor hreg Q W
  have ym:=Q.end_lt L
  have P:PrefixLevel (o) m:=by
    obtain ⟨k,D,h⟩:=L.2.1
    obtain ⟨v,V,rfl⟩:=h.1
    let F:=Finset.univ.image v
    have mem (i : Fin (k+1)) : v i∈F:=by simp [F]
    refine ⟨F,?_,?_⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
      exact V.1.monotone (Fin.le_last i)
    · intro A H v' u f PC _
      exact h.2 (f∘v) (V.map (fun i=>H (mem i)) PC.mono PC.keep)
  exact ⟨w,x,y,a,⟨W.lt,wx,Q.1,ym⟩,K,P,Q,first_successor_marked hreg Q W wx⟩

/-- This is an exact warning about the weaker three conditions:
under the gap itself they must be realized. It does NOT give a
counterexample to the real residual augmented by greatest reach
and the absence of earlier targets. -/
theorem gap_implies_simple_anchor (Gap:S<C) :
    ∃ m w x y a,SimpleAnchor (o) w x y m a := by
  classical
  have H:∃ t,BoundaryMotion (o) t:=by
    by_contra! N
    exact Gap.ne (stageOne_eq_coreLimit_of_no_boundary hreg N)
  obtain ⟨m,H⟩:=H
  obtain ⟨w,x,y,a,Q⟩:=boundary_to_simple hreg H
  exact ⟨m,w,x,y,a,Q⟩

/-- The extra greatest-reach hypothesis really distinguishes the
actual residual: the bottom can reach no strictly larger point. -/
theorem bottom_not_reach {z:Ω} (oz:o<z) : ¬Reach (o) z := by
  intro R
  obtain ⟨f,J⟩:=R.respond {o} (by simpa)
  exact ((botElem_le hreg (f (o))).not_gt (J.bound _ (by simp [triple,cons])))

theorem simple_bottom_not_actual (Q:SimpleAnchor (o) w x y m a) :
    ¬IsGreatest {z:Ω|Reach (o) z} m :=
  fun T=>bottom_not_reach hreg (Q.gap.1.trans
    (Q.gap.2.1.trans (Q.gap.2.2.1.trans Q.gap.2.2.2))) T.1

#print axioms gap_implies_simple_anchor
#print axioms simple_bottom_not_actual
end LogicUnity.CrossRepo.DotEClosureAnchorSucc
