import LogicUnity.CrossRepo.JointPinsCardinalLaterCompress
import LogicUnity.CrossRepo.AppMovingJumpValuation

/-!
# Exact support size for each of the first three omissions

Any one of omissions zero, one, or two can be made literal everywhere
at the full support bound. The construction chooses a carrier for the
specified omission. The consecutive prefix used by this argument
cannot extend through the next point, even on an arbitrary algebra
on the natural numbers.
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

namespace Later
open First
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full


open AppMovingJumpValuation (sigAt_iff sigAt_u1 sigAt_u2 sigAt_u3)

theorem start_sig (L : Leveled) (h : i ≤ 2) : sig L (uL i) = i := by
  interval_cases i
  · exact (address_nat L 0).symm.trans (at_zero L)
  · exact (sigAt_iff L _ _).mp sigAt_u1
  exact (sigAt_iff L _ _).mp sigAt_u2

theorem length_limit (L : Leveled) (B : EmbeddingAlgebra.{0,v} ℕ) (z : B.A)
    (b : ∀ i ≤ n, kappa B z i = i) : n ≤ 2 := by
  by_contra! k
  have a := b 3 k
  rw [address L,(sigAt_iff L _ _).mp sigAt_u3] at a
  have j : 4 ≤ gamma B z 4 := (strict B z).id_le 4
  omega

theorem consecutive (L : Leveled) :
    ∀ i ≤ 2, kappa (Compact.algebra L 2) (gen L) i = i := by
  intro i h
  exact (Compact.initial_orbit L 2 ((start_sig L h).trans_le h)).trans (start_sig L h)

variable (e : n ≤ 2) (l : ℵ₀ ≤ c)
include e l

theorem faithful (b : #F ≤ c) (m : c < δ) : FTotal ↔ FaithfulOn {n} F c := by
  constructor
  · intro t
    obtain ⟨H,k,d,v⟩ := PairSlots.reflect_hull l b
    let L := leveled_of_F t
    obtain ⟨X,B,C,z,q,_,_,w,g⟩ := lift (Compact.algebra L 2) (gen L) v
      (d.trans_lt m) (n:=n) (fun i h => consecutive L i (h.trans e)) (Compact.laws L 2)
    exact ⟨H,X,B,C,z,k,q.trans d,g (Compact.injective L 2),w⟩
  rintro ⟨_,_,_,_,_,_,_,v,_⟩
  exact v.forces

theorem native (b : #F ≤ c) (m : c < δ) : FTotal ↔ NativeOn {n} F c := by
  refine ⟨fun t => ((faithful e l b m).mp t).native,?_⟩
  rintro ⟨_,_,_,_,_,_,_,w,_⟩
  exact w.forces

omit e l in
theorem necessary {S : Set ℕ} (h : ∀ F : Set I, #F ≤ c → NativeOn S F c) :
    FTotal ∧ c < δ := by
  obtain ⟨_,_,_,_,_,_,_,w,_⟩ := h ∅ (by simp)
  refine ⟨w.forces,lt_of_not_ge fun a => ?_⟩
  obtain ⟨F,t,r⟩ := (signed_exact M).1
  exact r (Native.signed_native (h F (t.trans_le ((Ground.canonical M).trans_le a))))

theorem native_iff :
    (∀ F : Set I, #F ≤ c → NativeOn {n} F c) ↔ FTotal ∧ c < δ :=
  ⟨necessary,fun h _ b => (native e l b h.2).mp h.1⟩

theorem faithful_iff :
    (∀ F : Set I, #F ≤ c → FaithfulOn {n} F c) ↔ FTotal ∧ c < δ :=
  ⟨fun v => necessary (fun F b => (v F b).native),fun h _ b => (faithful e l b h.2).mp h.1⟩

theorem actual (t : FTotal) (m : c < δ) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      Expansion.Every (M:=M) {n} c (Expansion.MarkedFaithful g) := by
  obtain ⟨g,j,a,w,u⟩ := Expansion.realized M
  exact ⟨g,j,a,w,(u {n} c l).2.mp ((faithful_iff e l).mpr ⟨t,m⟩)⟩

end Later
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.start_sig
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.length_limit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.consecutive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.native_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.faithful_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.actual
