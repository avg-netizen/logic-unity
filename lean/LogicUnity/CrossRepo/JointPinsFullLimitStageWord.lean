import LogicUnity.CrossRepo.JointPinsFullLimitStageCompile

/-!
Mixed expressions in generators at different finite sets, with simultaneous least critical indices.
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
open RealizeQiComparison (numeral index_numeral)
local notation "codeIndex" => RealizeQiComparison.index
variable {J : ComposeLaws B} (v : Roots B r) (law : Laver B J)
variable {U V : Finset X}
inductive Word (X : Type) where
  | atSet (F : Finset X) (c : Code)
  | app (s t : Word X)
  | comp (s t : Word X)

namespace Word

def scope : Word X → Finset X
  | .atSet F _ => F
  | .app s t | .comp s t => scope s ∪ scope t

def emit (U : Finset X) : Word X → Code
  | .atSet F c => toTop F U c
  | .app s t => .app (emit U s) (emit U t)
  | .comp s t => .comp (emit U s) (emit U t)

def value (J : ComposeLaws B) (r : Finset X → B.A) : Word X → B.A
  | .atSet F c => eval J (r F) c
  | .app s t => B.app (value J r s) (value J r t)
  | .comp s t => J.comp (value J r s) (value J r t)

def number (L : Leveled) (U : Finset X) (s : Word X) := codeIndex L (emit U s)

variable {s t : Word X}

include law in
theorem read (h : Window B r U) (m : s.scope ⊆ U) :
    eval J (r U) (emit U s) = value J r s := by
  induction s with
  | atSet F c => exact h.read law m c
  | app a b ia ib =>
    rw [emit,eval,ia (Finset.subset_union_left.trans m),ib (Finset.subset_union_right.trans m)]
    rfl
  | comp a b ia ib =>
    rw [emit,eval,ia (Finset.subset_union_left.trans m),ib (Finset.subset_union_right.trans m)]
    rfl

include law in
theorem critical (h : Window B r U) (m : s.scope ⊆ U) :
    B.crit (value J r s) = gamma B (r U) (number L U s) := by
  rw [←read law h m]
  exact RealizeQiUniversality.critical L _ law _

theorem acted (J : ComposeLaws B) (r : Finset X → B.A) (s t : Word X) :
    B.crit (value J r (.app s t)) = B.act (value J r s) (B.crit (value J r t)) :=
  B.crit_app _ _

theorem attained (m : s.scope ⊆ U) :
    (D₀).crit (value (ops L) (down (B:=D₀) j₀ U) s) = number L U s := by
  have w : Laver D₀ (ops L) := RealizeLaverLists.laver _
  rw [critical L w (down_window (B:=D₀) j₀ U) m,down_top,initial_gamma]

theorem least {C : ComposeLaws D} (l : Laver D C) {d : Finset X → D.A}
    (h : Window D d U) (m : s.scope ⊆ U) :
    number L U s ≤ D.crit (value C d s) := by
  rw [critical L l h m]
  exact (strict D _).le_apply

end Word

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.acted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.attained
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Word.least
