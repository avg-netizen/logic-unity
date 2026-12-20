import LogicUnity.CrossRepo.JointPinsClosureQuad

/-!
# The three possible behaviours of a stage-one motion

A fixed pair either first returns at stage one after a missing
least top, has first returns cofinally below stage one, or moves
at all sufficiently high least tops. In the last case, each such
top supports a fixed-roof chain of every finite length.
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



def FrequentReturns (v s p q : Ω) :=
  ∀ d < s, ∃ a b, d < a ∧ b < s ∧ ReturnsAt v a b p q

def AllHighLevels (v s p q : Ω) :=
  ∃ d < s, ∀ t, d < t → t < s → Level t →
    Motion v t p q ∧ Set.Infinite {r | Motion v t r p} ∧ ∀ n, Chain v t n p

theorem repeats_or_last (M : Motion (o) S p q) :
    OftenMoves (o) S p q ∨ ∃ a, ReturnsAt (o) a S p q := by
  classical
  by_cases h : OftenMoves (o) S p q
  · exact .inl h
  unfold OftenMoves at h
  push Not at h
  obtain ⟨d,u,N⟩ := h
  obtain ⟨_,r,_,u',k,l⟩ := limitOfTops_stageOne hreg _ (max_lt M.hi u)
  obtain ⟨a,_,L,z,j,g⟩ := limitOfTops_stageOne hreg _ l
  have J : max q d < a := u'.trans_lt (k.trans_le z)
  obtain ⟨v,w⟩ := max_lt_iff.mp J
  exact .inr ⟨a,L,v,j.trans g,M,fun _ h b => N _ b (w.trans_le h)⟩

theorem repeats_of_fixed (M : Motion (o) S p q) (H : FixedParam S q) :
    OftenMoves (o) S p q := by
  rcases repeats_or_last hreg M with D|⟨a,A⟩
  · exact D
  obtain ⟨c,u⟩ := hreg.noMaxOrder.exists_gt (S)
  exact (A.blocks hreg u (H _ u.le)).elim

theorem repeat_cases (M : Motion (o) S p q) (D : OftenMoves (o) S p q) :
    FrequentReturns (o) S p q ∨ AllHighLevels (o) S p q := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases K : ∃ d < S, ∀ t, d < t → t < S → Level t → Motion (o) t p q
  · right
    obtain ⟨d,v,Z⟩ := K
    refine ⟨max q d,max_lt M.hi v,?_⟩
    intro t l u L
    obtain ⟨h,g⟩ := max_lt_iff.mp l
    obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder t
    have V := successor_level hreg L w
    have j : a < S := by
      obtain ⟨_,_,J⟩ := V
      exact leastTop_lt_stageOne hreg J
    exact ⟨Z _ g u L,level_chains hreg (Z _ (g.trans w.lt) j V) L w h⟩
  left
  push Not at K
  intro d l
  obtain ⟨a,r,u,L,J⟩ := K _ (max_lt M.hi l)
  obtain ⟨t,v,g,U⟩ := D a u
  obtain ⟨b,k,H⟩ := first_return U L ((max_lt_iff.mp r).1) g J
  exact ⟨a,b,(max_lt_iff.mp r).2,k.trans_lt v,H⟩

theorem stage_cases (M : Motion (o) S p q) :
    (∃ a, ReturnsAt (o) a S p q) ∨ FrequentReturns (o) S p q ∨ AllHighLevels (o) S p q := by
  rcases repeats_or_last hreg M with D|A
  · exact .inr (repeat_cases hreg M D)
  exact .inl A

theorem last_gap (A : ReturnsAt (o) a S p q) :
    S < C ∧ ¬ FixedParam S q := by
  refine ⟨stageOne_gap hreg A.not_recurrent,?_⟩
  obtain ⟨c,u⟩ := hreg.noMaxOrder.exists_gt (S)
  exact fun F => A.blocks hreg u (F _ u.le)

theorem pair_in_gap (gap : S < C) :
    ∃ p q, Motion (o) S p q ∧ (∀ r < p, ∀ v, ¬Motion (o) S r v) ∧
      (((leastFailParam hreg gap ≤ q) ∧ ∃ a, ReturnsAt (o) a S p q) ∨
        FrequentReturns (o) S p q ∨ AllHighLevels (o) S p q) := by
  obtain ⟨p,q,_,_,_,_,M,_,V⟩ := gap_at_stage hreg gap
  refine ⟨p,q,M,V,?_⟩
  rcases stage_cases hreg M with ⟨a,A⟩|k
  · exact .inl ⟨le_of_not_gt (fun h => (last_gap hreg A).2
      (fixedParam_of_lt_leastFailParam hreg gap h)),a,A⟩
  exact .inr k

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.repeats_of_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.stage_cases
#print axioms LogicUnity.CrossRepo.JointPinsClosure.pair_in_gap
