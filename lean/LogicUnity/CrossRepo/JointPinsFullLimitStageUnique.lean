import LogicUnity.CrossRepo.JointPinsFullLimitStageCompare

/-!
Word evaluations force both maps and their ranges.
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
variable {F G K : Finset X} {j m : ℕ}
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
variable {h : B.A → B'.A} {k : α → β}
namespace Agrees
variable (a : Agrees J r J' r' h k)
include a

theorem code (F : Finset X) (t : Code) :
    h (eval J (r F) t) = eval J' (r' F) t := by
  induction t with
  | gen => exact a.generators F
  | app s t hs ht => rw [eval,a.app,hs,ht,eval]
  | comp s t hs ht => rw [eval,a.comp,hs,ht,eval]

theorem word (t : Word X) :
    h (Word.value J r t) = Word.value J' r' t := by
  induction t with
  | atSet F c => exact a.code _ _
  | app s t hs ht => rw [Word.value,a.app,hs,ht,Word.value]
  | comp s t hs ht => rw [Word.value,a.comp,hs,ht,Word.value]

theorem point (t : Word X) :
    k (B.crit (Word.value J r t)) = B'.crit (Word.value J' r' t) := by
  rw [a.crit,a.word]

theorem unique (p : Generated J r) {h' : B.A → B'.A} {k' : α → β}
    (b : Agrees J r J' r' h' k') : h = h' ∧ k = k' := by
  constructor
  · funext i
    obtain ⟨t,rfl⟩ := p.arrows i
    rw [a.word,b.word]
  funext i
  obtain ⟨t,rfl⟩ := p.points i
  rw [Function.comp_apply,a.point,b.point]

theorem image (p : Generated J r) :
    Set.range h = Set.range (Word.value J' r') ∧
    Set.range k = Set.range (B'.crit ∘ Word.value J' r') := by
  constructor
  · ext i
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨t,rfl⟩ := p.arrows j
      exact ⟨t,(a.word t).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,a.word t⟩
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨t,rfl⟩ := p.points j
    exact ⟨t,(a.point t).symm⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,a.point t⟩

theorem onto (p : Generated J' r') :
    Function.Bijective h ∧ Function.Bijective k := by
  refine ⟨⟨a.inj,fun b => ?_⟩,a.mono.injective,fun x => ?_⟩
  · obtain ⟨s,rfl⟩ := p.arrows b
    exact ⟨_,a.word s⟩
  obtain ⟨s,rfl⟩ := p.points x
  exact ⟨_,a.point s⟩

end Agrees

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Agrees.code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Agrees.word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Agrees.point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Agrees.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Agrees.image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Agrees.onto
