import LogicUnity.CrossRepo.JointPinsCardinalMapSufficient

/-!
# The exact cardinal and four-input criterion for the full signed diagram
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource




namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

variable (a : Blocks p) (b : StrictMono q) (d : StrictMono r)
local notation "P" => shift M p a.mono
local notation "Q" => shift M q b
local notation "R" => shift M r d

def Signed (F : Set I) :=
  ∃ g : I → I, Function.LeftInverse g P ∧ DiagramOn F g ∧ Ground.Square F g b d

theorem forget (h : Signed a b d F) : Fits a b d F := by
  obtain ⟨g,e,u,s⟩ := h
  exact ⟨g,e,fun _ v _ w => (u.order v w).mp,s⟩

theorem four_iff : Four M a b d ↔ Conditions M a b d :=
  ⟨tests a b d,fun m => four_of_fits a b d (fun _ => sufficient a b d m)⟩

theorem signed_iff : (∀ F : Set I, First.Small F → Signed a b d F) ↔ Four M a b d :=
  ⟨fun y => four_of_fits a b d (fun _ m => forget a b d (y _ m)),
    fun t _ => signed a b d (tests a b d t)⟩

theorem trivial (t : Four M a b d) (y : p = id) (F : Set I) : Signed a b d F := by
  subst p
  have w : q = r := funext (at_axis a b d t)
  subst q
  exact ⟨id,fun _ => shift_id M _,⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩,fun _ _ => rfl⟩

variable {c : Cardinal.{u}}

theorem upper (t : ∀ F : Set I, #F ≤ c → Fits a b d F) : p = id ∨ c < δ := by
  by_cases m : c < δ
  · exact Or.inr m
  left
  funext i
  induction i with
  | zero => exact a.zero
  | succ i ih =>
    have k : ¬ p i+1 < p (i+1) := by
      intro e
      obtain ⟨F,y,_,g⟩ := Unary.failure (M:=M) a.mono e
      obtain ⟨x,u,v,_⟩ := t F (y.trans (le_of_not_gt m))
      exact g ⟨x,u,v⟩
    exact (le_antisymm (le_of_not_gt k) (a.mono (Nat.lt_succ_self i))).trans (congrArg Nat.succ ih)

theorem bound (l : ℵ₀ ≤ c) (t : ∀ F : Set I, #F ≤ c → Fits a b d F) :
    Four M a b d ∧ (p = id ∨ c < δ) := by
  refine ⟨fun x y z w => t _ ?_,upper a b d t⟩
  exact (le_aleph0_iff_set_countable.mpr
    (((((Set.finite_singleton w).insert z).insert y).insert x).countable)).trans l

theorem criterion (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → Signed a b d F) ↔ Four M a b d ∧ (p = id ∨ c < δ) := by
  refine ⟨fun t => bound a b d l (fun _ u => forget a b d (t _ u)),?_⟩
  rintro ⟨t,y|y⟩ F m
  · exact trivial a b d t y F
  exact (signed_iff a b d).mpr t F (m.trans_lt y)

theorem orders (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → Fits a b d F) ↔ Four M a b d ∧ (p = id ∨ c < δ) :=
  ⟨bound a b d l,fun m _ y => forget a b d ((criterion a b d l).mpr m _ y)⟩

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.forget
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.four_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.signed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.trivial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.orders
