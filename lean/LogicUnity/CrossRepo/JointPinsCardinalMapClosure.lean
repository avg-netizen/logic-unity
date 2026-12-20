import LogicUnity.CrossRepo.JointPinsCardinalMapLocal

/-!
# Lower interpolation is closed under compositions and arbitrary finite-prefix limits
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
open Full.Limit.Stages Full.Limit.Stages.Hierarchy



namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

variable (a : Blocks p) (b : StrictMono q) (d : StrictMono r)
local notation "P" => shift M p a.mono
local notation "Q" => shift M q b
local notation "R" => shift M r d

theorem commute (s : ∀ i, q (p i) = p (r i)) (x : I) :
    Q (P x) = P (R x) := by
  rw [←shift_comp,←shift_comp]
  exact (RealizePair.slot_agree _ _ _).mpr fun i _ => s i

theorem weak (s : ∀ i, q (p i) = p (r i))
    (v : Smooth M a b d) (t : P z ≤ Q x) :
    ∃ w, P w ≤ x ∧ z ≤ R w := by
  rcases t.eq_or_lt with e|e
  · obtain ⟨w,rfl⟩ := v.reflects x ⟨_,e⟩
    rw [commute a b d s] at e
    exact ⟨w,le_rfl,((shift_strictMono M _ a.mono).injective e).le⟩
  obtain ⟨w,y,u⟩ := v.lower _ _ e
  exact ⟨w,y,u.le⟩

theorem comp (k : StrictMono g) (h : StrictMono f)
    (s : ∀ i, g (p i) = p (f i)) (v : Smooth M a b d) (w : Smooth M a k h) :
    Smooth M a (b.comp k) (d.comp h) := by
  constructor
  · intro x y
    rw [shift_comp M _ _ b k] at y
    exact w.reflects _ (v.reflects _ y)
  intro x z y
  rw [shift_comp M _ _ b k] at y
  obtain ⟨m,t,u⟩ := v.lower _ _ y
  obtain ⟨l,c,j⟩ := weak a k h s w t
  exact ⟨l,c,(u.trans_le ((shift_strictMono M _ d).monotone j)).trans_eq
    (shift_comp M _ _ d h l).symm⟩

theorem same (h : StrictMono f) (y : ∀ i < n, q i = f i)
    (v : x < σ n) : Q x = shift M _ h x :=
  (RealizePair.slot_agree _ _ _).mpr fun _ u => y _ ((RealizePair.slots_below _ _).mp v _ u)

theorem limit (v : ∀ n, ∃ g f, ∃ k : StrictMono g, ∃ h : StrictMono f,
    Smooth M a k h ∧ (∀ i < n, g i = q i) ∧ ∀ i < n, f i = r i) : Smooth M a b d := by
  constructor
  · intro x y
    obtain ⟨n,e⟩ := RealizePair.seed_cofinal M x
    obtain ⟨g,f,k,h,s,t,_⟩ := v n
    rw [← same k b t e] at y
    exact s.reflects _ y
  intro x z y
  obtain ⟨n,e⟩ := RealizePair.seed_cofinal M x
  obtain ⟨g,f,k,h,s,t,w⟩ := v n
  rw [← same k b t e] at y
  obtain ⟨l,c,j⟩ := s.lower _ _ y
  exact ⟨l,c,j.trans_eq (same h d w ((shift_strictMono M _ a.mono).le_apply.trans_lt
    (c.trans_lt e)))⟩

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.weak
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.limit
