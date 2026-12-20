import LogicUnity.CrossRepo.JointPinsCardinalFirstPattern

/-!
# The exact first-omission threshold

Requiring the generator to agree with the first shift on the
entire carrier has the same support threshold as requiring agreement
on the old set alone. The pointwise construction also gives the
faithful version.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace First
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full


variable (l : ℵ₀ ≤ c)

include l in
theorem faithful (b : #F ≤ c) (m : c < δ) :
    FTotal ↔ FaithfulOn {0} F c := by
  constructor
  · intro t
    obtain ⟨H,k,d,e⟩ := PairSlots.reflect_hull l b
    let L := leveled_of_F t
    obtain ⟨X,B,C,z,q,_,_,w,g⟩ := lift (RealizeClosedShifts.system L) (gen L) e
      (d.trans_lt m) (generator L).zero (RealizeQiUniversality.laws L)
    exact ⟨H,X,B,C,z,k,q.trans d,g (fun _ _ j => Subtype.ext j),w⟩
  intro h
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := h
  exact u.forces

include l in
theorem native (b : #F ≤ c) (m : c < δ) :
    FTotal ↔ NativeOn {0} F c := by
  refine ⟨fun t => ((faithful l b m).mp t).native,?_⟩
  rintro ⟨_,_,_,_,_,_,_,w,_⟩
  exact w.forces

theorem necessary (h : ∀ F : Set I, #F ≤ c → NativeOn {0} F c) : FTotal ∧ c < δ := by
  obtain ⟨_,_,_,_,_,_,_,w,_⟩ := h ∅ (by simp)
  refine ⟨w.forces,lt_of_not_ge fun e => ?_⟩
  obtain ⟨F,t,r⟩ := (signed_exact M).1
  exact r (Native.signed_native (h F (t.trans_le ((Ground.canonical M).trans_le e))))

include l

theorem native_iff :
    (∀ F : Set I, #F ≤ c → NativeOn {0} F c) ↔ FTotal ∧ c < δ :=
  ⟨necessary,fun h _ b => (native l b h.2).mp h.1⟩

theorem faithful_iff :
    (∀ F : Set I, #F ≤ c → FaithfulOn {0} F c) ↔ FTotal ∧ c < δ :=
  ⟨fun v => necessary (fun F b => (v F b).native),fun h _ b => (faithful l b h.2).mp h.1⟩

theorem unchanged :
    (∀ F : Set I, #F ≤ c → FaithfulOn {0} F c) ↔ ∀ F : Set I, #F ≤ c → FaithfulOn ∅ F c :=
  (faithful_iff l).trans (Families.Blocks.full_support M l).symm

theorem actual (t : FTotal) (m : c < δ) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      Expansion.Every (M:=M) {0} c (Expansion.MarkedFaithful g) := by
  obtain ⟨g,j,e,w,u⟩ := Expansion.realized M
  exact ⟨g,j,e,w,(u {0} c l).2.mp ((faithful_iff l).mpr ⟨t,m⟩)⟩

end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.native_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.faithful_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.unchanged
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.actual
