import LogicUnity.CrossRepo.JointPinsCardinalBaseSystem

/-!
# Extending every increasing slot map at prescribed labels

Each tail of the measured order has the original order type.
On a measure-one set these enumerations all commute with restriction
to the earlier cut. The intervals between successive chosen points
then have compatible coordinates, even on a sparse sequence.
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

open ImageMover
variable {D : Set Ω} {p q : ℕ → ℕ} {t : ℕ → Ω} {x y : Ω} {i j : ℕ}

namespace Columns

abbrev Tails (Ω : Type u) [LinearOrder Ω] := ∀ x : Ω, Ω ≃o Set.Ici x

theorem tails (M : NormalMeasure Ω) : Nonempty (Tails Ω) :=
  ⟨fun x => Classical.choice (enumerate (M:=M) (S:=Set.Ici x)
    (Filter.mem_of_superset (M.tail x) Set.Ioi_subset_Ici_self))⟩

variable (B : Tails Ω)

def put (x y : Ω) := (B x y).val

def Closed (z : Ω) := ∀ x < z, ∀ y < z, put B x y < z

theorem closed (M : NormalMeasure Ω) : {z | Closed B z} ∈ M.U :=
  M.diag _ fun x => M.diag _ fun y => M.tail (put B x y)

theorem left (x y : Ω) : x ≤ put B x y := (B x y).property

theorem strict (x : Ω) : StrictMono (put B x) := fun _ _ h => (B x).strictMono h

theorem base {z : Ω} (h : put B x z = x) (y : Ω) : put B y z = y := by
  let w := (B y).symm ⟨y,le_rfl⟩
  have a : put B y w = y := congrArg Subtype.val ((B y).apply_symm_apply _)
  have z' : z ≤ w := (strict B x).le_iff_le.mp (h.trans_le (left B _ _))
  exact le_antisymm (((strict B y).monotone z').trans_eq a) (left B _ _)

def In (t : ℕ → Ω) (x : Ω) (i : ℕ) := t i ≤ x ∧ x < t (i+1)

theorem unique (h : StrictMono t) (a : In t x i) (b : In t x j) : i = j := by
  have u := h.lt_iff_lt.mp (a.1.trans_lt b.2)
  have v := h.lt_iff_lt.mp (b.1.trans_lt a.2)
  omega

theorem above (h : StrictMono t) (a : In t x i) (b : In t y j) (l : i < j) : x < y :=
  a.2.trans_le ((h.monotone (Nat.succ_le_of_lt l)).trans b.1)

noncomputable def move (t : ℕ → Ω) (p : ℕ → ℕ) (x : Ω) : Ω := by
  classical
  exact if e : ∃ i, In t x i then
    put B (t (p e.choose)) ((B (t e.choose)).symm ⟨x,e.choose_spec.1⟩)
  else x

theorem at_in (h : StrictMono t) (p : ℕ → ℕ) (a : In t x i) :
    move B t p x = put B (t (p i)) ((B (t i)).symm ⟨x,a.1⟩) := by
  have e : ∃ j, In t x j := ⟨i,a⟩
  have l : e.choose = i := unique h e.choose_spec a
  subst i
  exact dif_pos e

theorem out (p : ℕ → ℕ) (a : ¬ ∃ j, In t x j) : move B t p x = x := by
  classical
  exact dif_neg a

theorem offset (a : In t x i) :
    put B (t i) ((B (t i)).symm ⟨x,a.1⟩) = x := congrArg Subtype.val ((B _).apply_symm_apply _)

theorem values (h : StrictMono t) (p : ℕ → ℕ) (i : ℕ) :
    move B t p (t i) = t (p i) := by
  have a : In t (t i) i := ⟨le_rfl,h (Nat.lt_succ_self _)⟩
  rw [at_in B h p a,base B (offset B a)]

variable (w : Good {z | Closed B z} t)
include w

theorem inside (m : StrictMono p) (a : In t x i) : In t (move B t p x) (p i) := by
  rw [at_in B w.1 p a]
  refine ⟨left B _ _,w.2 _ _ (w.1 (Nat.lt_succ_self _)) _ ?_⟩
  have l : t (i+1) ≤ t (p i+1) := w.1.monotone (Nat.succ_le_succ m.le_apply)
  exact ((strict B _).le_apply.trans_eq (offset B a)).trans_lt (a.2.trans_le l)

theorem composed (m : StrictMono q) :
    move B t (p ∘ q) = move B t p ∘ move B t q := by
  funext x
  by_cases e : ∃ j, In t x j
  · obtain ⟨i,a⟩ := e
    rw [Function.comp_apply,at_in B w.1 p (inside B w m a),at_in B w.1 _ a]
    have k : (⟨move B t q x,(inside B w m a).1⟩ : Set.Ici (t (q i))) =
        B (t (q i)) ((B (t i)).symm ⟨x,a.1⟩) := Subtype.ext (at_in B w.1 _ a)
    rw [k,OrderIso.symm_apply_apply]
    rfl
  rw [Function.comp_apply,out B _ e,out B _ e,out B _ e]

end Columns
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.tails
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.at_in
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.out
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.offset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.values
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.inside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.composed
