import LogicUnity.CrossRepo.JointPinsFullLimitStageWindow
import LogicUnity.CrossRepo.RealizeQiDecision

/-!
Transport Qi words to a common finite set by executable insertions.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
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
open RealizeQiComparison (index numeral index_numeral)
variable {J : ComposeLaws B} (v : Roots B r) (law : Laver B J)
variable {U V : Finset X}
def extendBy : List X → Finset X → Code → Code
  | [], _, c => c
  | a :: t, F, c => if a ∈ F then extendBy t F c
    else extendBy t (insert a F) (.app (orbitWord (pos F a)) c)

def toTop (F U : Finset X) (c : Code) := extendBy (U.sort (· ≤ ·)) F c

include law in
theorem eval_left (a b : B.A) (c : Code) :
    eval J (B.app a b) c = B.app a (eval J b c) := by
  induction c with
  | gen => rfl
  | app s t hs ht => rw [eval,hs,ht,←B.ld]; rfl
  | comp s t hs ht => rw [eval,hs,ht,←law.right]; rfl

include law in
theorem Window.read_list (h : Window B r U) (t : List X) (F : Finset X)
    (g : t.toFinset ∪ F = U) (c : Code) :
    eval J (r U) (extendBy t F c) = eval J (r F) c := by
  induction t generalizing F c with
  | nil =>
    simp only [List.toFinset_nil,Finset.empty_union] at g
    rw [g,extendBy]
  | cons a t ih =>
    rw [List.toFinset_cons,Finset.insert_union,←Finset.union_insert] at g
    rw [extendBy]
    split
    · rename_i u
      rw [Finset.insert_eq_of_mem u] at g
      exact ih F g c
    rename_i u
    have sub : insert a F ⊆ U := g ▸ Finset.subset_union_right
    rw [ih _ g,eval,eval_orbit,h F a u sub,eval_left law]

include law in
theorem Window.read (h : Window B r U) (u : F ⊆ U) (c : Code) :
    eval J (r U) (toTop F U c) = eval J (r F) c := by
  apply h.read_list law
  rw [Finset.sort_toFinset,Finset.union_eq_left.mpr u]

include law in
theorem Window.crit_read (h : Window B r U) (u : F ⊆ U) (c : Code) :
    B.crit (eval J (r F) c) = gamma B (r U) (RealizeQiComparison.index L (toTop F U c)) := by
  rw [←h.read law u, RealizeQiUniversality.critical L _ law]

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.eval_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Window.read_list
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Window.read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Window.crit_read
