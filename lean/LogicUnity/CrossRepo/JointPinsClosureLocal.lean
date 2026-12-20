import LogicUnity.CrossRepo.JointPinsClosureRoofChain

/-!
# Testing a gap using two moving points

Near the left end of a moving interval, either the same motion
fails to repeat at all sufficiently high roofs or the interval
supports arbitrarily long descending chains above every roof
bound. With any local bound on those chains, the width-two
motion test is equivalent to a strict gap.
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


theorem local_chain (M : Motion (o) S p q) (D : OftenMoves (o) S p q)
    (I : OpenInterval S b c) (bp : b ≤ p) (pc : p < c)
    (l : d < b) (g : a < S) (n : ℕ) :
    ∃ v < b, RoofChain (o) d a S n v := by
  classical
  obtain ⟨v,dv,vb,P⟩ := I.left _ l
  obtain ⟨h,_,⟨_,_,L⟩,r,u,w⟩ := limitOfTops_stageOne hreg _ g
  have T := leastTop_pinnedBelowBelow L (u.trans w)
  have H := high_chain hreg M D (vb.trans_le bp) P T n
  obtain ⟨F,m,k,K⟩ := H.remember
  obtain ⟨f,J,B,V⟩ := squeeze_with_pins hreg I.void m pc k {v,h} (by
    intro z g
    simp only [Finset.mem_insert,Finset.mem_singleton] at g
    rcases g with rfl|rfl
    exacts [P,T])
  exact ⟨_,B,(K _ _ _ J).lower (botElem_le hreg _)
    (dv.trans (V _ (by simp))) (r.trans (V _ (by simp)))⟩

def LocallyBounded (z s : Ω) :=
  ∀ b c, OpenInterval s b c → ∃ d < b, ∃ a < s, ∃ n,
    ∀ v < b, ¬ RoofChain z d a s n v

theorem motion_gap (B : LocallyBounded (o) S) (M : Motion (o) S p q) : S < C := by
  obtain ⟨b,c,l,u,I⟩ := open_interval hreg M
  obtain ⟨d,v,a,w,n,K⟩ := B b c I
  refine stageOne_gap hreg ?_
  intro R
  obtain ⟨r,j,W⟩ := local_chain hreg M (fun _ h => M.repeats R h)
    I l (M.1.trans u) v w n
  exact K _ j W

theorem local_iff (B : LocallyBounded (o) S) : S = C ↔ Rigid (o) S :=
  ⟨fun h _ _ M => (motion_gap hreg B M).ne h,close_of_rigid hreg⟩

theorem gap_width_two (B : LocallyBounded (o) S) :
    S < C ↔ ∃ p q a, a < S ∧ Motion (o) S p q ∧
      ∀ r, a < r → r < S → ¬Motion (o) r p q := by
  constructor
  · intro gap
    obtain ⟨p,q,M⟩ := gap_motion hreg gap
    have A : ¬ OftenMoves (o) S p q := by
      intro D
      obtain ⟨b,c,l,u,I⟩ := open_interval hreg M
      obtain ⟨d,v,a,w,n,K⟩ := B b c I
      obtain ⟨r,j,W⟩ := local_chain hreg M D I l (M.1.trans u) v w n
      exact K _ j W
    unfold OftenMoves at A
    push Not at A
    obtain ⟨a,l,H⟩ := A
    exact ⟨p,q,a,l,M,fun _ j k => H _ k j⟩
  rintro ⟨p,q,a,l,M,H⟩
  exact M.gap hreg l H

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.local_chain
#print axioms LogicUnity.CrossRepo.JointPinsClosure.local_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.gap_width_two
