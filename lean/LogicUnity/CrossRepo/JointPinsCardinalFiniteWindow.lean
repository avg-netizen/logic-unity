import LogicUnity.CrossRepo.JointPinsCardinalFiniteNecessary

/-!
# The upper index completely determines a nonsingleton finite test

The sharp comparison for a finite set is the single square law
immediately below its maximum. In particular, prescribing just the
extremes and prescribing the entire initial segment are equivalent
for existence of a simultaneous address.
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

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

variable {e : ℕ → IterUlt M} {S : Set ℕ}

structure Upper (S : Set ℕ) (j : ℕ) : Prop where
  last : j+1 ∈ S
  bound : ∀ i ∈ S, i ≤ j+1
  earlier : ∃ i ∈ S, i ≤ j

theorem Upper.initial (j : ℕ) : Upper (Set.Iic (j+1)) j :=
  ⟨Set.mem_Iic.mpr le_rfl,fun _ t => t,j,Set.mem_Iic.mpr (Nat.le_succ _),le_rfl⟩

theorem Upper.pair (l : i ≤ j) : Upper {i,j+1} j := by
  refine ⟨by simp,?_,i,by simp,l⟩
  intro k u
  rcases (show k=i ∨ k=j+1 from u) with rfl|rfl
  · exact l.trans (Nat.le_succ _)
  exact le_rfl

theorem Upper.of_finite (h : S.Finite) (d : ¬ S.Subsingleton) : ∃ j, Upper S j := by
  classical
  have t : S.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun p => d (p.symm ▸ Set.subsingleton_empty))
  obtain ⟨a,w,k⟩ := h.toFinset.exists_max_image id (by obtain ⟨i,w⟩ := t; exact ⟨i,h.mem_toFinset.mpr w⟩)
  have m := h.mem_toFinset.mp w
  have b (i) (c : i ∈ S) : i ≤ a := k _ (h.mem_toFinset.mpr c)
  have u : ∃ i ∈ S, i < a := by
    by_contra! l
    exact d (fun x q y r => (le_antisymm (b x q) (l x q)).trans
      (le_antisymm (b y r) (l y r)).symm)
  obtain ⟨i,p,q⟩ := u
  cases a with
  | zero => omega
  | succ j => exact ⟨j,m,b,i,p,Nat.le_of_lt_succ q⟩

theorem Upper.square (u : Upper S j) (v : Tracks S D z e) : Square z j := by
  obtain ⟨i,m,k⟩ := u.earlier
  exact required v m u.last k

variable (M) in
theorem tracks (u : Upper S j) (b : Blocks (kappa D z)) :
    (∃ e : ℕ → I, Tracks S D z e) ↔ Square z j := by
  refine ⟨fun ⟨_,h⟩ => u.square h,fun h => ?_⟩
  obtain ⟨e,t⟩ := sufficient M b h.decreasing
  exact ⟨e,t.mono,t.axis,fun _ l => t.keeps _ (u.bound _ l)⟩

variable (M) in
theorem full_prefix (u : Upper S j) (b : Blocks (kappa D z)) :
    (∃ e : ℕ → I, Tracks S D z e) ↔ ∃ e : ℕ → I, Tracks (Set.Iic (j+1)) D z e :=
  (tracks M u b).trans (tracks M (Upper.initial _) b).symm

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Upper.of_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.tracks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.full_prefix
