import LogicUnity.CrossRepo.JointPinsCardinalStageCore

/-!
# Relabelling embedding algebras

The induced action is faithful to the underlying action, retains
the application and composition operations, and carries each critical
point to the point with the same label.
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
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
variable (b : Basis X) 
local notation "Y" => hull A X
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)
variable (t : Pointed A g) (B : EmbeddingAlgebra.{u,v} X)

noncomputable def raw (a : B.A) (x : I) : I := by
  classical
  exact if m : x ∈ X then (B.act a ⟨x,m⟩).val else x

theorem on_X (a : B.A) (x : X) : raw B a x.val = (B.act a x).val := by
  simp [raw,x.property]

theorem acts (a : B.A) : Map X (raw B a) := by
  constructor
  · intro x m y j l
    rw [on_X B a ⟨x,m⟩,on_X B a ⟨y,j⟩]
    exact B.act_strictMono a (show (⟨x,m⟩ : X) < ⟨y,j⟩ from l)
  intro x m
  rw [on_X B a ⟨x,m⟩]
  exact (B.act a ⟨x,m⟩).property

theorem low (a : B.A) (x : I) (m : x ∈ X) (h : x < (B.crit a).val) :
    raw B a x = x := (on_X B a ⟨x,m⟩).trans (congrArg Subtype.val (B.crit_fix a ⟨x,m⟩ h))

theorem high (a : B.A) : (B.crit a).val < raw B a (B.crit a).val :=
  (show (B.crit a).val < (B.act a (B.crit a)).val from B.crit_lt a).trans_eq
    (on_X B a _).symm

theorem evaluation (a : B.A) (x : X) :
    act A (acts B a) (mark b t x) = mark b t (B.act a x) :=
  (on_mark b (acts B a) t x).trans (congrArg _ (Subtype.ext (on_X B a x)))

include b in
theorem app (a c : B.A) (x : Y) :
    act A (acts B (B.app a c)) (act A (acts B a) x) =
      act A (acts B a) (act A (acts B c) x) := by
  have e (y) (l : y ∈ X) : raw B (B.app a c) (raw B a y) = (raw B a ∘ raw B c) y := by
    simp only [Function.comp_apply,on_X B _ ⟨y,l⟩,on_X,B.act_app]
  exact congrFun ((comp b _ _ ((acts B a).comp (acts B c)) e).trans
    (comp b (acts B a) (acts B c) _ (fun _ _ => rfl)).symm) x

noncomputable def algebra : EmbeddingAlgebra.{u,v} Y where
  A := B.A
  app := B.app
  ld := B.ld
  act a := act A (acts B a)
  crit a := mark b t (B.crit a)
  act_strictMono a := mono b _
  crit_lt a := ((mark_mono b t) (B.crit_lt a)).trans_eq (evaluation b t B _ _).symm
  crit_fix a := fixes b _ t _ (low B a)
  crit_app a c := by rw [evaluation,B.crit_app]
  act_app a c := app b B a c

local notation "U" => algebra b t B

noncomputable def operation (L : ComposeLaws B) : ComposeLaws U where
  comp := L.comp
  act_comp a c x := by
    have e (y) (l : y ∈ X) : raw B a (raw B c y) = raw B (L.comp a c) y := by
      simp only [on_X B _ ⟨y,l⟩,on_X,L.act_comp]
    exact congrFun (comp b (acts B a) (acts B c) (acts B (L.comp a c)) e).symm x
  crit_comp a c := by
    change mark b t (B.crit (L.comp a c)) = min (mark b t (B.crit a)) (mark b t (B.crit c))
    rw [L.crit_comp,(mark_mono b t).monotone.map_min]

theorem laws {L : ComposeLaws B} (l : Laver B L) :
    Laver U (operation b t B L) := ⟨l.assoc,l.left,l.right,l.braid⟩

theorem eq_iff (a c : B.A) : (U).act a = (U).act c ↔ B.act a = B.act c := by
  rw [show ((U).act a = (U).act c) ↔ _ from faith b (acts B a) t (acts B c)]
  constructor
  · intro e
    exact funext fun x => Subtype.ext ((on_X B a x).symm.trans
      ((e x.property).trans (on_X B c x)))
  intro e x l
  rw [on_X B a ⟨x,l⟩,on_X B c ⟨x,l⟩,e]

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.raw
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.on_X
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.acts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.evaluation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.app
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.algebra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.operation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.eq_iff
