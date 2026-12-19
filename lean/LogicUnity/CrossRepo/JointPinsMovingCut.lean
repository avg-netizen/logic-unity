import LogicUnity.CrossRepo.JointPinsFreeRoof

/-!
# Equal first cuts for Qi, overlap and movement without fixed interior returns

Every support can be sent to a single spread sample realizing all
comparable rows of this shape. The proof only needs arbitrarily
large finite shift charts in the ambient order.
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


omit [WellFoundedLT Ω] in
theorem NoReturn.map (t : NoReturn n x y) (s : On F n x y)
    {α : Type*} [LinearOrder α] {g : Ω → α}
    (u : ∀ p ∈ F, ∀ q ∈ F, p < q → g p < g q) :
    NoReturn n (g ∘ x) (g ∘ y) := by
  intro i j d l e
  apply u _ (s _ l.le).1 _ (s _ l.le).2
  apply t i j d l
  by_contra! r
  rcases r.eq_or_lt with h|h
  · exact (congrArg g h).not_gt e
  have k := s _ (d.trans l).le
  exact (u _ k.2 _ k.1 h).not_gt e

theorem Overlap.noReturn (d : Overlap n x y) (e : E n x y) : NoReturn n x y :=
  fun _ j _ l _ => (e.shape.left _ _ (Nat.lt_succ_self j) l).trans_le (d j l)

def movingTests (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] : Tests Ω where
  keep F f := ∀ n x y, E n x y → NoReturn n x y → On F n x y →
    E n (f ∘ x) (f ∘ y) ∧ NoReturn n (f ∘ x) (f ∘ y)
  restrict sub h n x y e t s :=
    h n x y e t (fun i j => ⟨sub (s _ j).1,sub (s _ j).2⟩)
  comp := by
    intro F f g h d n x y e t s
    obtain ⟨u,v⟩ := h _ _ _ e t s
    exact d _ _ _ u v (fun i j =>
      ⟨Finset.mem_image_of_mem _ (s i j).1,Finset.mem_image_of_mem _ (s i j).2⟩)
  of_E := fun m b _ _ _ e t s => ⟨b _ _ _ e s,t.map s m⟩

theorem Placement.overlap (v : Placement (movingTests Ω) a F f) :
    Placement (overlapTests Ω) a F f := by
  refine ⟨v.mono,v.bound,?_⟩
  intro n x y e t s
  refine ⟨(v.keep _ _ _ e (t.noReturn e) s).1,?_⟩
  intro i j
  exact (t i j).eq_or_lt.elim (fun q => (congrArg f q).le)
    (fun q => (v.mono _ (s _ j).1 _ (s _ j.le).2 q).le)

omit [WellFoundedLT Ω] in
theorem finite_index (F : Finset Ω) :
    ∃ I : Ω → ℕ, (∀ x, I x ≤ F.card) ∧ ∀ p ∈ F, ∀ q ∈ F, p < q → I p < I q := by
  classical
  refine ⟨fun x => (F.filter (· < x)).card,fun x => Finset.card_filter_le _ _,?_⟩
  intro p a q _ l
  apply Finset.card_lt_card
  refine ⟨fun _ z => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp z).1,
    (Finset.mem_filter.mp z).2.trans l⟩,?_⟩
  intro d
  exact lt_irrefl _ (Finset.mem_filter.mp (d (Finset.mem_filter.mpr ⟨a,l⟩))).2

theorem MovingChart.copy (h : MovingChart (2*F.card+1) x)
    (b : ∀ i ≤ 2*F.card+1, x i < a) : ∃ f, Placement (movingTests Ω) a F f := by
  obtain ⟨I,l,t⟩ := finite_index F
  let g := fun u => x (2*I u)
  have m : ∀ p ∈ F, ∀ q ∈ F, p < q → g p < g q := by
    intro p r q s w
    have := t p r q s w
    have := l q
    exact h.inc _ _ (by omega) (by omega)
  refine ⟨g,m,fun p _ => b _ (by have := l p; omega),?_⟩
  intro n y z e r s
  refine ⟨?_,r.map s m⟩
  apply h.allow (I:=I ∘ y) (J:=I ∘ z) _ _ _ (r.map s t) (l _)
  · exact fun i j a d => t _ (s _ (a.trans_le d).le).1 _ (s j d).1 (e.shape.left i j a d)
  · exact fun i j a d => t _ (s _ (a.trans_le d).le).2 _ (s j d).2 (e.shape.right i j a d)
  intro i d
  exact (e.shape.le i d).eq_or_lt.elim (fun v => (congrArg I v).le)
    (fun v => (t _ (s _ d).1 _ (s _ d).2 v).le)

theorem enough_of_moving (k : ∀ m, ∃ x : ℕ → Ω, MovingChart m x ∧ ∀ i ≤ m, x i < a) :
    Enough (movingTests Ω) a := by
  intro F
  obtain ⟨_,h,b⟩ := k (2*F.card+1)
  exact h.copy b

include u in
theorem enough_moving_iff : Enough (movingTests Ω) a ↔ Enough (qiTests Ω) a := by
  refine ⟨?_,fun h => enough_of_moving (moving_below u h)⟩
  intro h F
  obtain ⟨g,e⟩ := h F
  exact ⟨_,e.overlap.qi⟩

include u in
theorem moving_cuts (h : First (qiTests Ω) a) : First (movingTests Ω) a ∧
    First (overlapTests Ω) a := by
  have k := (enough_moving_iff u).mpr h.1
  refine ⟨⟨k,fun _ l => h.2 ((enough_moving_iff u).mp l)⟩,⟨?_,?_⟩⟩
  · intro F
    obtain ⟨f,e⟩ := k F
    exact ⟨_,e.overlap⟩
  intro b v
  apply h.2
  intro F
  obtain ⟨g,e⟩ := v F
  exact ⟨_,e.qi⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.NoReturn.map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Overlap.noReturn
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Placement.overlap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.finite_index
#print axioms LogicUnity.CrossRepo.JointPinsRoom.MovingChart.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.enough_of_moving
#print axioms LogicUnity.CrossRepo.JointPinsRoom.enough_moving_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.moving_cuts
