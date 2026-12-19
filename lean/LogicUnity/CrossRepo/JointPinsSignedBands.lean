import LogicUnity.CrossRepo.JointPinsSignedReach

/-!
# Raising high points and protecting signs on one finite support

A single auxiliary finite set works for every width. It forces
all points at or above the first stage high into that stage.
It also protects both signs if the earlier outputs are fixed
and the output bound does not increase.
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


def ExactOn (p : Ω) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ n x y, On F n x y → x 0 ≤ p → (∀ i < n, f (x i) = x i) → f (x n) ≤ x n →
    (E n x y ↔ E n (f ∘ x) (f ∘ y))

def Raised (a b : Ω) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ y ∈ F, a ≤ y → b < f y

theorem ExactOn.low (h : ExactOn p F f) (k : PosCopy a p F f)
    (v : On F n x y) (left : Left p n x) (t : x n < p ∨ a ≤ x n) :
    E n x y ↔ E n (f ∘ x) (f ∘ y) := by
  apply h _ _ _ v left.1 (fun i s => k.fix _ (v i s.le).1 (left.2 _ s))
  exact t.elim (fun h => (k.fix _ (v n le_rfl).1 h).le)
    (fun h => (k.bound _ (v n le_rfl).1).le.trans h)

theorem ExactOn.down (h : ExactOn p F f) (k : PosCopy a p F f)
    (d : f p < p) (v : On F n x y) (t : ∀ z ∈ F, z ≤ p) :
    E n x y ↔ E n (f ∘ x) (f ∘ y) := by
  refine ⟨fun e => k.keep _ _ _ e v,?_⟩
  intro e
  have w := pull_shape k v e.shape
  have b := t _ (v n le_rfl).1
  refine (h n x y v (t _ (v _ (Nat.zero_le _)).1)
    (fun i j => k.fix _ (v i j.le).1 ((w.left _ _ j le_rfl).trans_le b)) ?_).mpr e
  rcases b.lt_or_eq with l|l
  · exact (k.fix _ (v _ le_rfl).1 l).le
  rw [l]
  exact d.le

theorem raise_hull (p : Ω) (t : b < S) (F : Finset Ω) :
    ∃ G : Finset Ω, F ⊆ G ∧ ∀ f, PosCopy S p G f → ExactOn p F f ∧ Raised S b F f := by
  classical
  haveI := hreg.noMaxOrder
  obtain ⟨c,m⟩ := exists_gt ((insert b F).max' ⟨b,Finset.mem_insert_self _ _⟩)
  have low (y) (w : y ∈ F) : y < c :=
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem w)).trans_lt m
  obtain ⟨A,i,_,r⟩ := locked_hull S p low
  obtain ⟨v,_,u,h,w,d⟩ := limitOfTops_stageOne hreg b t
  obtain ⟨B,k,_,j⟩ := Level.test (z:=p) u S
  have sub : F ⊆ A ∪ B := i.trans Finset.subset_union_left
  refine ⟨A ∪ B,sub,?_⟩
  intro f e
  have g := e.restrict (show A ⊆ A ∪ B from Finset.subset_union_left)
  constructor
  · intro n x y v l pin s
    exact ⟨fun a => (e.restrict sub).keep _ _ _ a v,
      r f g n x y v ⟨fun _ i d => g.fix _ i (d.trans_le l),pin,s⟩⟩
  intro y inc s
  exact (h.trans (j _ Finset.subset_union_right f e)).trans_lt
    (e.mono _ (Finset.mem_union_right _ k) _ (sub inc) ((w.trans d).trans_le s))


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.ExactOn.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ExactOn.down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.raise_hull
