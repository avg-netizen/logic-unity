import LogicUnity.CrossRepo.JointPinsFullLimitStageNatural
import LogicUnity.CrossRepo.JointPinsFullLimitProfile

/-!
A family of roots in a single well-ordered embedding algebra reads the critical comparison.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
variable {C : ComposeLaws D} (l : Laver D C)
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {α : Type u₀} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra.{u₀,u₁} α}
variable {r : Finset X → B.A} (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
/-- Only the equations for the generators are required. -/
def Roots (B : EmbeddingAlgebra α) (r : Finset X → B.A) : Prop :=
  ∀ F a, a ∉ F →
    r F = B.app (uWord B (r (insert a F)) (pos F a)) (r (insert a F))

theorem term_left (B : EmbeddingAlgebra α) (a b : B.A) (t : LTerm) :
    term B (B.app a b) t = B.app a (term B b t) := by
  induction t with
  | gen => rfl
  | dot s t hs ht => rw [term,hs,ht,←B.ld]; rfl

theorem gamma_left (B : EmbeddingAlgebra α) (a b : B.A) (n : ℕ) :
    gamma B (B.app a b) n = B.act a (gamma B b n) := by
  rw [gamma,num,term_left,B.crit_app]
  rfl

namespace Roots
variable (v : Roots B r)
include v

theorem fresh_gamma (u : a ∉ F) (i : ℕ) :
    gamma B (r F) i =
      gamma B (r (insert a F)) (step (D:=D₀) j₀ (pos F a) i) := by
  rw [v F a u,gamma_left,Full.moves L,read_critical]

theorem read_add (x : State X) (a : X) :
    gamma B (r (add (D:=D₀) j₀ x a).1) (add (D:=D₀) j₀ x a).2 =
      gamma B (r x.1) x.2 := by
  rcases x with ⟨F,n⟩
  by_cases h : a ∈ F
  · rw [present _ h]
  rw [fresh _ h]
  exact (v.fresh_gamma L h _).symm

theorem read_grow (x : State X) (G : Finset X) :
    gamma B (r (grow (D:=D₀) j₀ G x).1) (grow (D:=D₀) j₀ G x).2 =
      gamma B (r x.1) x.2 := by
  induction G using Finset.induction_on with
  | empty => rw [empty]
  | insert a G _ ih => rw [insert_any,v.read_add,ih]

theorem comparison (x y : State X) :
    Less (D:=D₀) j₀ x y ↔ gamma B (r x.1) x.2 < gamma B (r y.1) y.2 := by
  let F := x.1 ∪ y.1
  rw [←v.read_grow L x F,←v.read_grow L y F,support,support,
    Finset.union_eq_left.mpr (show x.1 ⊆ F from Finset.subset_union_left),
    Finset.union_eq_left.mpr (show y.1 ⊆ F from Finset.subset_union_right),
    (strict B (r F)).lt_iff_lt]
  rfl

theorem wellFounded : WellFounded (Less (D:=D₀) j₀ (X:=X)) := by
  exact Subrelation.wf (fun {x y} h => (v.comparison L x y).mp h)
    (InvImage.wf (fun x : State X => gamma B (r x.1) x.2) wellFounded_lt)

end Roots

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.term_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.gamma_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.fresh_gamma
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.read_add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.read_grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.comparison
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.wellFounded
