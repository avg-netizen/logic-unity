import LogicUnity.CrossRepo.JointPinsRoofTypes

/-!
# Finite full charts with prescribed signs throughout the intervening interval

A single compression of an infinite chart's finite initial segment
gives every ordered pair of roofs between the image endpoints the
terminal type of stage one over the prescribed low support.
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


variable {X : ℕ → Ω}

def ChartInterval (a : Ω) (F : Finset Ω) (w : Fin (k+1) → Ω) :=
  Realizes (FullDemand k) w ∧ w (Fin.last k) < a ∧ (∀ x ∈ F, x < w 0) ∧
    ∀ c d, w 0 ≤ c → c ≤ d → d ≤ w (Fin.last k) → SameRoofType F a c d

theorem ChartInterval.of_head {w : Fin (k+1) → Ω} (h : Realizes (FullDemand k) w)
    (l : w (Fin.last k) < a) (m : ∀ x ∈ F, x < w 0)
    (u : SameRoofType F a (w 0) (w 0)) : ChartInterval a F w := by
  refine ⟨h,l,m,?_⟩
  intro c d s t g n x y v i
  exact (interval_type (head_last h) m s t g n x y v i).trans (u n x y v i)

theorem ExactOn.chart (h : ExactOn p G f) (u : PosCopy a p G f) (v : Full X)
    (i : ∀ j : Fin (k+1), X j.val ∈ G) (s : F ⊆ G) (l : ∀ x ∈ F, x < p)
    (y : ∀ x ∈ F, x < X 0) (b : a ≤ X 0) (t : SameRoofType F a (X 0) (X 0)) :
    ChartInterval a F (fun j : Fin (k+1) => f (X j.val)) := by
  have m : X 0 ∈ G := i 0
  apply ChartInterval.of_head
  · exact (fullDemand_realizable_of_full v k).map i u.mono u.keep
  · exact u.bound _ (i _)
  · intro z e
    exact (u.fix _ (s e) (l _ e)).symm.trans_lt (u.mono _ (s e) _ m (y _ e))
  exact h.tops u s l m m b t

theorem head_type (h : ∀ x ∈ F, FixedParam a x) (v : a ≤ b) : SameRoofType F a b b := by
  intro n x y t i
  have m : F.Nonempty := ⟨x 0,(i _ t).1⟩
  exact Fixed_tail (h _ (F.max'_mem m)) (fun _ s => F.le_max' _ s) v le_rfl n x y t i

theorem Slide.charts (h : Slide S p d) (v : Full X) (e : p ≤ S) (r : ∀ x ∈ F, x < p)
    (m : ∀ x ∈ F, FixedParam S x) (t : z < d) (g : b < S) (G : Finset Ω) (k : ℕ) :
    ∃ f, PosCopy S p G f ∧ ExactOn p G f ∧ Raised S b G f ∧
      z < f p ∧ f p < d ∧ (∀ y ∈ G, p ≤ y → y < d → z < f y ∧ f y < d) ∧
      b < f (X 0) ∧ ChartInterval S F (fun j : Fin (k+1) => f (X j.val)) := by
  classical
  let H := G ∪ (F ∪ Finset.univ.image (fun j : Fin (k+1) => X j.val))
  have sub : G ⊆ H := Finset.subset_union_left
  have low : F ⊆ H := Finset.subset_union_left.trans Finset.subset_union_right
  have test (j : Fin (k+1)) : X j.val ∈ H :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun j : Fin (k+1) => X j.val) (Finset.mem_univ j)))
  have l := full_high hreg v
  obtain ⟨f,u,j,i,x,y,w⟩ := h H z t b g
  refine ⟨f,u.restrict sub,?_,fun _ n => i _ (sub n),x,y,fun _ n => w _ (sub n),
    i _ (test 0) l,j.chart u v test low r (fun _ n => (r _ n).trans_le (e.trans l))
      l (head_type m l)⟩
  exact fun _ _ _ s => j _ _ _ (fun _ n => ⟨sub (s _ n).1,sub (s _ n).2⟩)

theorem charts_below_first (gap : S < C) (v : Full X)
    (l : ∀ x ∈ F, x < leastFailParam hreg gap) (g : b < S) (k : ℕ) :
    ∃ w : Fin (k+1) → Ω, b < w 0 ∧ ChartInterval S F w := by
  obtain ⟨d,_,r,_,h,_⟩ := first_slide hreg gap
  obtain ⟨_,_,_,_,_,_,_,x,y⟩ := h.charts hreg v (leastFailParam_lt_stageOne hreg gap).le l
    (fun _ i => fixedParam_of_lt_leastFailParam hreg gap (l _ i))
    ((botElem_lt_leastFailParam hreg gap).trans_le r) g ∅ k
  exact ⟨_,x,y⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.ChartInterval.of_head
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ExactOn.chart
#print axioms LogicUnity.CrossRepo.JointPinsRoom.head_type
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Slide.charts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.charts_below_first
