import LogicUnity.CrossRepo.JointPinsCardinalAnyPattern

/-!
# The exact support bound for any one specified omission

Each n may be prescribed, with no bound on the number of gaps in
the initial critical orbit. The carriers witnessing the different
n are allowed to differ. All can use the same fixed copy of the
ambient moving cores.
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b d t : IterUlt M} {k m : ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full

variable (n) (l : ℵ₀ ≤ c)

include l in
theorem faithful (b : #F ≤ c) (m : c < δ) :
    FTotal ↔ FaithfulOn {n} F c := by
  constructor
  · intro t
    obtain ⟨H,k,d,e⟩ := PairSlots.reflect_hull l b
    let L := leveled_of_F t
    obtain ⟨X,B,C,z,q,_,_,w,g⟩ := transport (n:=n) (RealizeClosedShifts.system L) (gen L) e
      (d.trans_lt m) (generator L).zero (RealizeQiUniversality.laws L)
    exact ⟨H,X,B,C,z,k,q.trans d,g (fun _ _ j => Subtype.ext j),w⟩
  intro h
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := h
  exact u.forces

include l in
theorem native (b : #F ≤ c) (m : c < δ) :
    FTotal ↔ NativeOn {n} F c := by
  refine ⟨fun t => ((faithful n l b m).mp t).native,?_⟩
  rintro ⟨_,_,_,_,_,_,_,w,_⟩
  exact w.forces

theorem necessary (h : ∀ F : Set I, #F ≤ c → NativeOn {n} F c) : FTotal ∧ c < δ :=
  Later.necessary h

include l

theorem native_iff :
    (∀ F : Set I, #F ≤ c → NativeOn {n} F c) ↔ FTotal ∧ c < δ :=
  ⟨necessary n,fun h _ b => (native n l b h.2).mp h.1⟩

theorem faithful_iff :
    (∀ F : Set I, #F ≤ c → FaithfulOn {n} F c) ↔ FTotal ∧ c < δ :=
  ⟨fun v => necessary n (fun F b => (v F b).native),fun h _ b => (faithful n l b h.2).mp h.1⟩

theorem unchanged :
    (∀ F : Set I, #F ≤ c → FaithfulOn {n} F c) ↔ ∀ F : Set I, #F ≤ c → FaithfulOn ∅ F c :=
  (faithful_iff n l).trans (Families.Blocks.full_support M l).symm

theorem actual (t : FTotal) (m : c < δ) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      ∀ n : ℕ, Expansion.Every (M:=M) {n} c (Expansion.MarkedFaithful g) := by
  obtain ⟨g,j,e,w,u⟩ := Expansion.realized M
  exact ⟨g,j,e,w,fun n => (u {n} c l).2.mp ((faithful_iff n l).mpr ⟨t,m⟩)⟩

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.native_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.faithful_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.unchanged
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.actual
