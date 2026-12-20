import LogicUnity.CrossRepo.JointPinsCardinalMapFirst

/-!
# Interpolation and the axis equations suffice for small signed and order inverses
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

def Conditions (M : NormalMeasure Ω) (a : Blocks p) (b : StrictMono q) (d : StrictMono r) :=
  Smooth M a b d ∧ (∀ i, q (p i) = p (r i)) ∧
    ∀ n, (∀ j < n, r j = j) → ∀ i < p n, q i = i

theorem tests (m : Four M a b d) : Conditions M a b d :=
  ⟨necessary a b d m,at_axis a b d m,fun _ v _ => fixed a b d m v⟩

theorem inverse_of_first (s : ∀ i, q (p i) = p (r i)) (v : Smooth M a b d)
    (w : RealizeClosedShifts.First r n) (u : ∀ i < p n, q i = i)
    (l : First.Small F) : Fits a b d F := by
  have e : p n < q (p n) := by rw [s];exact a.mono w.2
  cases n with
  | zero =>
    rw [a.zero] at e u
    exact inverse_zero a ⟨b,u,e⟩ ⟨d,w.1,w.2⟩ s v l
  | succ n =>
    have p₁ : 0 < p (n+1) := (Nat.succ_pos _).trans_le (a.mono.id_le _)
    have m : AnySlot.Comparison (n+1) p q r :=
      ⟨a,⟨⟨b,u 0 p₁⟩,u,e⟩,⟨⟨d,w.1 0 (Nat.succ_pos _)⟩,w.1,w.2⟩,s⟩
    exact m.inverse ⟨v.reflects,v.lower⟩ l

theorem sufficient (m : Conditions M a b d) (l : First.Small F) :
    Fits a b d F := by
  obtain ⟨v,s,w⟩ := m
  by_cases h : r = id
  · subst r
    have y : q = id := funext fun i => w (i+1) (fun _ _ => rfl) i
      ((Nat.lt_succ_self _).trans_le (a.mono.id_le _))
    subst q
    obtain ⟨u,e,t⟩ := Families.Blocks.inverse
      (l.trans_eq (Families.Blocks.native_size M 0).symm) a.mono a.zero
    exact ⟨u,e,fun _ j _ k t₁ => (t.order j k).mp t₁,fun _ _ => by rw [shift_id,shift_id]⟩
  obtain ⟨n,r⟩ := first_of_ne d h
  exact inverse_of_first a b d s v r (w _ r.1) l

theorem signed (m : Conditions M a b d) (l : First.Small F) :
    ∃ g : I → I, Function.LeftInverse g P ∧ DiagramOn F g ∧ Ground.Square F g b d := by
  obtain ⟨H,_,⟨A⟩⟩ := atlas M
  obtain ⟨C,j⟩ := Atlas.Code.natural A
  have y : First.Small (C.support F) := C.size.trans_lt (max_lt (First.lower M) l)
  obtain ⟨g,e,u,k⟩ := sufficient a b d m y
  exact ⟨C.change g,C.left j _ e,C.signed u,promote j _ _ k⟩

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.tests
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.inverse_of_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.sufficient
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.signed
