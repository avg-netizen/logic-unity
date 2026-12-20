import LogicUnity.CrossRepo.JointPinsFullLimitStageUnique

/-!
Initiality and categoricity for the generated interpretations.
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
theorem induced {s : P → Q} {t : P → R} (p : Function.Surjective s)
    (eqs : ∀ a b, s a = s b ↔ t a = t b) :
    ∃ f : Q → R, Function.Injective f ∧ ∀ a, f (s a) = t a := by
  choose g hg using p
  have e (a : P) : t (g (s a)) = t a := (eqs _ _).mp (hg _)
  refine ⟨t ∘ g,fun i j w => ?_,e⟩
  exact (hg i).symm.trans (((eqs _ _).mpr w).trans (hg j))

include L v law v' law' in
theorem embedding (p : Generated J r) :
    ∃ f g, Agrees J r J' r' f g := by
  obtain ⟨f,inj,u⟩ := induced p.arrows (same_word L v law v' law')
  obtain ⟨g,_,w⟩ := induced p.points
    (t:=B'.crit ∘ Word.value J' r') (same_level L v law v' law')
  simp only [Function.comp_apply] at w
  refine ⟨f,g,fun F => u (.atSet F .gen),?_,?_,?_,?_,inj,?_⟩
  · intro a b
    obtain ⟨s,rfl⟩ := p.arrows a
    obtain ⟨t,rfl⟩ := p.arrows b
    rw [u,u]
    exact u (.app s t)
  · intro a b
    obtain ⟨s,rfl⟩ := p.arrows a
    obtain ⟨t,rfl⟩ := p.arrows b
    rw [u,u]
    exact u (.comp s t)
  · intro a
    obtain ⟨s,rfl⟩ := p.arrows a
    rw [u,w]
  · intro a x
    obtain ⟨s,rfl⟩ := p.arrows a
    obtain ⟨t,rfl⟩ := p.points x
    rw [Function.comp_apply,u,w,←Word.acted,←Word.acted]
    exact w _
  intro i j l
  obtain ⟨s,rfl⟩ := p.points i
  obtain ⟨t,rfl⟩ := p.points j
  simp only [Function.comp_apply,w]
  exact (compare_level L v law v' law' s t).mp l

include L v law v' law' in
theorem initiality (p : Generated J r) :
    ∃! fg : (B.A → B'.A) × (α → β), Agrees J r J' r' fg.1 fg.2 := by
  obtain ⟨f,g,a⟩ := embedding L v law v' law' p
  exact ⟨(f,g),a,fun _ b => Prod.ext (b.unique p a).1 (b.unique p a).2⟩

include L v law v' law' in
theorem categorical (p : Generated J r) (q : Generated J' r') :
    ∃ (f : B.A ≃ B'.A) (g : α ≃o β), Agrees J r J' r' f g := by
  obtain ⟨f,g,a⟩ := embedding L v law v' law' p
  obtain ⟨i,j⟩ := a.onto q
  exact ⟨Equiv.ofBijective _ i,StrictMono.orderIsoOfSurjective _ a.mono j.2,a⟩

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.induced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.embedding
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.initiality
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.categorical
