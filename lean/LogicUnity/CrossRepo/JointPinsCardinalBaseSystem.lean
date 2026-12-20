import LogicUnity.CrossRepo.JointPinsCardinalBaseLaw

/-!
# A monoid action on actual moving cores from normality alone

The action is on the original well-order Ω. There is one
distinguished label for every original point and almost every
point is its own label. Both mover properties and all signs
refer to the ambient predicates on Ω.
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

structure Action (M : NormalMeasure Ω) where
  label : Ω → Ω
  strict : StrictMono label
  fixed : {x | label x = x} ∈ M.U
  cores : ∀ x, Core (label x) ∧ CoreI (label x)
  lift : ∀ {r : Ω → Ω}, StrictMono r → Ω → Ω
  one : lift strictMono_id = id
  comp : ∀ {r h : Ω → Ω} (a : StrictMono r) (b : StrictMono h),
    lift (a.comp b) = lift a ∘ lift b
  at_label : ∀ {r : Ω → Ω} (a : StrictMono r) x, lift a (label x) = label (r x)
  finitely : ∀ x, ∃ F : Finset Ω, ∀ (p q : Ω → Ω) (m : StrictMono p) (k : StrictMono q),
    (∀ i ∈ F, p i = q i) → lift m x = lift k x
  elem : ∀ {r : Ω → Ω} (a : StrictMono r), Elementary (lift a)
  rows : ∀ {r : Ω → Ω} (a : StrictMono r) n x y, E n x y ↔ E n (lift a ∘ x) (lift a ∘ y)
  moves : ∀ {r : Ω → Ω} (a : StrictMono r) z,
    (∀ w < z, r w = w) → z < r z → Mover (lift a) (label z)

theorem system (M : NormalMeasure Ω) : Nonempty (Action M) := by
  have l := many M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨H,_,t,w⟩ := names (M:=M) (F:=∅) d le_rfl (by simp)
  obtain ⟨D,v⟩ := checks w (t.trans_lt l)
    (fun _ : PUnit.{u+1} => binary (fun _ _ => True)) (mk_le_aleph0.trans_lt l)
  obtain ⟨b⟩ := enumerate v.large
  obtain ⟨e⟩ := enumerate (M:=M) (Filter.mem_of_superset v.large (seed_subset v))
  exact ⟨⟨Whole.label v b e.symm,Whole.strict v b e.symm,Whole.unchanged v b e.symm,
    Whole.cores v b e.symm,Whole.lift b e.symm,Whole.one v b e.symm,Whole.composition v b e.symm,
    Whole.at_label v b e.symm,Whole.finitely v b e.symm,Whole.elem v b e.symm,Whole.rows v b e.symm,
    Whole.moves v b e.symm⟩⟩

namespace Action
variable (A : Action M) {r h : Ω → Ω}

theorem faithful (a : StrictMono r) (b : StrictMono h) :
    A.lift a = A.lift b ↔ r = h := by
  refine ⟨fun t => ?_,by rintro rfl; rfl⟩
  funext x
  exact A.strict.injective ((A.at_label a x).symm.trans
    ((congrFun t _).trans (A.at_label b x)))

theorem images (a : StrictMono r) (z : Ω) (j : ∀ w < z, r w = w) (l : z < r z) :
    MoverI (A.lift a) (A.label z) :=
  (A.elem a).mover (A.moves a z j l).fix (A.moves a z j l).moves

theorem simultaneous :
    ∃ D ∈ M.U, (∀ x ∈ D, Core x ∧ CoreI x) ∧
      ∀ {r : Ω → Ω} (a : StrictMono r),
        (∀ x ∈ D, r x ∈ D → A.lift a x = r x) ∧
        ∀ z ∈ D, (∀ w < z, r w = w) → z < r z → Mover (A.lift a) z ∧ MoverI (A.lift a) z := by
  refine ⟨_,A.fixed,fun x h => (show A.label x = x from h) ▸ A.cores x,fun {r} a => ⟨?_,?_⟩⟩
  · intro x h m
    exact (congrArg (A.lift a) (Eq.symm h)).trans ((A.at_label a x).trans m)
  intro z h k l
  exact (show A.label z = z from h) ▸
    (show Mover (A.lift a) (A.label z) ∧ MoverI (A.lift a) (A.label z) from
      ⟨A.moves a z k l,A.images a z k l⟩)

end Action
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.system
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Action.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Action.images
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Action.simultaneous
