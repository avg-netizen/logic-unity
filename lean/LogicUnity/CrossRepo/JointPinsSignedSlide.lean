import LogicUnity.CrossRepo.JointPinsSignedBands

/-!
# Simultaneous signed tests at the first failing mark

Both directions of sliding can be witnessed in the presence
of an arbitrary high support whose images must stay high.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


def Slide (a p d : Ω) :=
  ∀ (F : Finset Ω) (t : Ω), t < d → ∀ b < a, ∃ f,
    PosCopy a p F f ∧ ExactOn p F f ∧ Raised a b F f ∧
    t < f p ∧ f p < d ∧ ∀ y ∈ F, p ≤ y → y < d → t < f y ∧ f y < d

theorem slide_down (v : p < S) (u : ¬FixedParam S p) (k : ¬LowerPinBelow S p) :
    Slide S p p := by
  haveI := hreg.noMaxOrder
  intro F t s b l
  obtain ⟨G,j,g⟩ := raise_hull hreg p l F
  obtain ⟨f,x,i,w⟩ := slide_down_of_not_lowerPin v u k G s
  exact ⟨f,x.restrict j,(g f x).1,(g f x).2,i,w,fun _ _ h r => (r.not_ge h).elim⟩

theorem slide_up (v : p < S) (u : ¬FixedParam S p)
    (r : IsLeast {z | Trapped S p z} d) (e : p < d) : Slide S p d := by
  haveI := hreg.noMaxOrder
  intro F t s b l
  obtain ⟨G,j,g⟩ := raise_hull hreg p l F
  obtain ⟨f,x,i,w,m⟩ := slide_upper_of_lt_leastTrap v u r e G s
  exact ⟨f,x.restrict j,(g f x).1,(g f x).2,i,w,fun _ y => m _ (j y)⟩

theorem first_slide (w : S < C) :
    let p := leastFailParam hreg w
    ∃ d, IsLeast {z | Trapped S p z} d ∧ p ≤ d ∧ d ≤ S ∧
      Slide S p d ∧ (¬LowerPinBelow S p → Slide S p p) := by
  haveI := hreg.noMaxOrder
  intro p
  have v : p < S := leastFailParam_lt_stageOne hreg w
  have u : ¬FixedParam S p := leastFailParam_not_fixedParam hreg w
  obtain ⟨d,t,r,m,g⟩ := leastFailParam_sliding_trichotomy hreg w
  refine ⟨d,t,r,m,?_,slide_down hreg v u⟩
  rcases g with ⟨_,k,e,_⟩|⟨_,_,e,_⟩|⟨_,_,e,_⟩
  · rw [e]
    exact slide_down hreg v u k
  · exact slide_up hreg v u t e
  · exact slide_up hreg v u t e

theorem Slide.signed (s : Slide a p p) (v : b < a) (u : t < p)
    (r : ∀ z ∈ F, z ≤ p) :
    ∃ f, Signed p F f ∧ t < f p ∧ f p < p := by
  obtain ⟨f,k,h,_,i,j,_⟩ := s (insert p F) t u b v
  have m := k.restrict (Finset.subset_insert p F)
  refine ⟨f,⟨⟨m.mono,m.fix,?_,m.keep⟩,?_⟩,i,j⟩
  · intro z d
    rcases (r _ d).lt_or_eq with e|e
    · exact (m.fix _ d e).trans_lt e
    exact (congrArg f e).trans_lt j
  have h' : ExactOn p F f :=
    fun _ _ _ a => h _ _ _ (fun _ u =>
      ⟨Finset.mem_insert_of_mem (a _ u).1,Finset.mem_insert_of_mem (a _ u).2⟩)
  exact fun _ _ _ z => h'.down m j z r

theorem Slide.reach (s : Slide a p p) (v : b < a) (u : t < p) (c : p ⋖ d) :
    Reach p d := by
  apply (signed_next_iff c).mpr
  intro F y
  obtain ⟨f,h,_⟩ := s.signed v u y
  exact ⟨f,h⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.slide_down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.slide_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.first_slide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Slide.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Slide.reach
