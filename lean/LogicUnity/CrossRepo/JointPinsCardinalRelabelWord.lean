import LogicUnity.CrossRepo.JointPinsCardinalRealizedBounds
import LogicUnity.CrossRepo.JointPinsRankReindexCriterion

/-!
# Ordered omission words on any embedding algebra

The finite omissions obey the same equations on every carrier.
In particular the first omitted index can be moved to the head
without changing the action.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable (B : EmbeddingAlgebra.{u,v} X) (z : B.A)
local notation "κ" => kappa B z
local notation "U" => fun n => B.act (uWord B z n)

def path : List ℕ → X → X
  | [] => id
  | p :: t => (U) p ∘ path t

theorem path_strict (l : List ℕ) : StrictMono (path B z l) := by
  induction l with
  | nil => exact strictMono_id
  | cons _ _ ih => exact (B.act_strictMono _).comp ih

theorem path_axis (l : List ℕ) (i : ℕ) :
    path B z l (κ i) = κ (route l i) := by
  induction l with
  | nil => rfl
  | cons p l h =>
    rw [path,Function.comp_apply,h,route]
    exact orbit_shift z p _

theorem path_append (l r : List ℕ) :
    path B z (l ++ r) = path B z l ∘ path B z r := by
  induction l with
  | nil => rfl
  | cons p l h => rw [List.cons_append,path,h,path]; rfl

theorem path_eq (e : path B z l = path B z r) : route l = route r := by
  funext i
  apply (kappa_strictMono B z).injective
  rw [←path_axis B z,←path_axis B z,e]

theorem commute (h : i ≤ n) : (U) i ∘ (U) n = (U) (n+1) ∘ (U) i := by
  funext x
  simp only [Function.comp_apply]
  rw [← Products.Abstract.jj z h]
  exact (B.act_app _ _ x).symm

theorem path_fix (e : ∀ j < n, route l j = j) {x : X} (b : x < κ n) : path B z l x = x := by
  induction l with
  | nil => rfl
  | cons p l h =>
    rw [path,Function.comp_apply,h (Reindex.tail_fix e)]
    apply B.crit_fix
    rw [crit_uWord]
    exact b.trans_le ((kappa_strictMono B z).monotone (Reindex.low e p List.mem_cons_self))

theorem peel (e : ∀ j < i, route l j = j) (t : i < route l i) :
    ∃ r, r.length + 1 = l.length ∧ path B z l = path B z (i::r) := by
  induction l with
  | nil => exact (lt_irrefl i t).elim
  | cons p l h =>
    rcases (Reindex.low e p List.mem_cons_self).eq_or_lt with rfl|w
    · exact ⟨l,rfl,rfl⟩
    have v : i < route l i := by
      by_contra! d
      rw [route,Function.comp_apply,le_antisymm d ((strict l).id_le _),skipAt,if_pos w] at t
      exact t.false
    obtain ⟨r,b,u⟩ := h (Reindex.tail_fix e) v
    refine ⟨(p-1)::r,by simp [b],?_⟩
    have s := commute B z (show i ≤ p-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at s
    rw [path,u]
    exact congrArg (fun a => a ∘ path B z r) s.symm

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_append
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.peel
