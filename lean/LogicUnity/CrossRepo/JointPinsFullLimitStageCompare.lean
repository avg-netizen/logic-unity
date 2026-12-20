import LogicUnity.CrossRepo.JointPinsFullLimitStageSolve

/-!
The comparison is absolute for all mixed words, at every index order.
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
variable {β : Type u₂} [LinearOrder β] [WellFoundedLT β] {B' : EmbeddingAlgebra.{u₂,u₃} β}
variable {J' : ComposeLaws B'} {r' : Finset X → B'.A}
variable (v' : Roots B' r') (law' : Laver B' J')
variable {s t : Word X}

include L v law v' law' in
theorem same_word (s t : Word X) :
    Word.value J r s = Word.value J r t ↔ Word.value J' r' s = Word.value J' r' t := by
  let q : Query X := ⟨.sameArrow,s,t,true⟩
  exact (Query.correct L law (v.window q.scope) (q:=q) (Finset.Subset.refl _)).symm.trans
    (Query.correct L law' (v'.window q.scope) (q:=q) (Finset.Subset.refl _))

include L v law v' law' in
theorem same_level (s t : Word X) :
    B.crit (Word.value J r s) = B.crit (Word.value J r t) ↔
    B'.crit (Word.value J' r' s) = B'.crit (Word.value J' r' t) := by
  let q : Query X := ⟨.samePoint,s,t,true⟩
  exact (Query.correct L law (v.window q.scope) (q:=q) (Finset.Subset.refl _)).symm.trans
    (Query.correct L law' (v'.window q.scope) (q:=q) (Finset.Subset.refl _))

include L v law v' law' in
theorem compare_level (s t : Word X) :
    B.crit (Word.value J r s) < B.crit (Word.value J r t) ↔
    B'.crit (Word.value J' r' s) < B'.crit (Word.value J' r' t) := by
  let q : Query X := ⟨.smaller,s,t,true⟩
  exact (Query.correct L law (v.window q.scope) (q:=q) (Finset.Subset.refl _)).symm.trans
    (Query.correct L law' (v'.window q.scope) (q:=q) (Finset.Subset.refl _))

structure Generated (J : ComposeLaws B) (r : Finset X → B.A) : Prop where
  arrows : Function.Surjective (Word.value J r)
  points : Function.Surjective (B.crit ∘ Word.value J r)

structure Agrees (J : ComposeLaws B) (r : Finset X → B.A) (J' : ComposeLaws B')
    (r' : Finset X → B'.A) (f : B.A → B'.A) (g : α → β) : Prop where
  generators : ∀ F, f (r F) = r' F
  app : ∀ a b, f (B.app a b) = B'.app (f a) (f b)
  comp : ∀ a b, f (J.comp a b) = J'.comp (f a) (f b)
  crit : ∀ a, g (B.crit a) = B'.crit (f a)
  act : ∀ a x, g (B.act a x) = B'.act (f a) (g x)
  inj : Function.Injective f
  mono : StrictMono g

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.same_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.same_level
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.compare_level
