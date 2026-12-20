import LogicUnity.CrossRepo.JointPinsCardinalFiniteLinks

/-!
# A position which becomes fixed after the last short prefix

Once more than n positions lie below a cutoff, every permitted
insertion is below their greatest element or repeats that element.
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
variable {X : Type v} [LinearOrder X] {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {F G T : Finset X} {a b : X} {x y t : State X} {i j n m k d : ℕ}

variable {p : WithTop X}

def small (p : WithTop X) (F : Finset X) := F.filter (fun a : X => (a : WithTop X) < p)

def large (p : WithTop X) (F : Finset X) := F.filter (fun a : X => p ≤ (a : WithTop X))

theorem split (p : WithTop X) (F : Finset X) : small p F ∪ large p F = F := by
  ext a
  simp only [small,large,Finset.mem_union,Finset.mem_filter]
  exact ⟨fun q => q.elim And.left And.left,fun h =>
    (lt_or_ge (a : WithTop X) p).imp (And.intro h) (And.intro h)⟩

theorem precedes (p : WithTop X) (F : Finset X) : Precedes (small p F) (large p F) := by
  intro x h y k
  exact WithTop.coe_lt_coe.mp
    ((Finset.mem_filter.mp h).2.trans_le (Finset.mem_filter.mp k).2)

def Thick (p : WithTop X) (n : ℕ) (F : Finset X) := n < (small p F).card

structure Peak (p : WithTop X) (F : Finset X) (b : X) : Prop where
  mem : b ∈ F
  low : (b : WithTop X) < p
  big : ∀ a ∈ F, (a : WithTop X) < p → a ≤ b

theorem Thick.peak (h : Thick p n F) : ∃ b, Peak p F b := by
  have d : (small p F).Nonempty := Finset.card_pos.mp ((Nat.zero_le n).trans_lt h)
  obtain ⟨a,u⟩ := Finset.mem_filter.mp ((small p F).max'_mem d)
  exact ⟨_,a,u,fun x t r => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨t,r⟩)⟩

theorem Peak.unique (h : Peak p F a) (g : Peak p F b) : a = b :=
  le_antisymm (g.big _ h.mem h.low) (h.big _ g.mem g.low)

theorem Peak.split (h : Peak p F b) : large (b : WithTop X) F = insert b (large p F) := by
  ext a
  simp only [large,Finset.mem_insert,Finset.mem_filter,WithTop.coe_le_coe]
  constructor
  · rintro ⟨m,l⟩
    rcases lt_or_ge (a : WithTop X) p with d|d
    · exact .inl (le_antisymm (h.big _ m d) l)
    exact .inr ⟨m,d⟩
  rintro (rfl|⟨m,d⟩)
  · exact ⟨h.mem,le_rfl⟩
  exact ⟨m,(WithTop.coe_lt_coe.mp (h.low.trans_le d)).le⟩

theorem Peak.add (q : Peak p F b) (h : Thick p n F) (l : pos F a ≤ n) :
    Peak p (insert a F) b := by
  refine ⟨Finset.mem_insert_of_mem q.mem,q.low,fun x m u => ?_⟩
  rcases Finset.mem_insert.mp m with rfl|m
  · by_contra! e
    have s₀ : small p F ⊆ F.filter (· < x) := by
      intro y k
      obtain ⟨t,v⟩ := Finset.mem_filter.mp k
      exact Finset.mem_filter.mpr ⟨t,(q.big _ t v).trans_lt e⟩
    exact h.not_ge ((Finset.card_le_card s₀).trans l)
  exact q.big _ m u

theorem Link.peak (q : Link n F G) (h : Thick p n F) (g : Thick p n G) :
    Peak p F b ↔ Peak p G b := by
  cases q with
  | same => rfl
  | up F a l =>
    refine ⟨fun r => r.add h l,fun d => ?_⟩
    obtain ⟨t,e⟩ := h.peak
    exact ((e.add h l).unique d) ▸ e
  | down F a l =>
    refine ⟨fun d => ?_,fun r => r.add g l⟩
    obtain ⟨t,e⟩ := g.peak
    exact ((e.add g l).unique d) ▸ e

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Peak.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Peak.add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Link.peak
