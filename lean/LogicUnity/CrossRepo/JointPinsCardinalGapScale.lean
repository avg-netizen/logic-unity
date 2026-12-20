import LogicUnity.CrossRepo.JointPinsCardinalBlockLimit

/-!
# Cost of omitting a later coordinate

The input keeps the first i coordinates in place. The obstruction
to retracting the omission of the following slot grows monotonically
with i. On the range of the i-fold shift the retraction supplies a
level-i signed solution, bounding the cost from above.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

variable {i : ℕ}

def Retract (i : ℕ) (F : Set I) : Prop :=
  ∃ g : I → I, Function.LeftInverse g (omitSlot M (i+1)) ∧ DiagramOn F g

def losses (M : NormalMeasure Ω) (i : ℕ) : Set Cardinal.{u} :=
  {c | ∃ F : Set (IterUlt M), #F = c ∧ ¬ Retract i F}

noncomputable def cost (M : NormalMeasure Ω) (i : ℕ) := sInf (losses M i)

theorem translate (i : ℕ) (x : I) :
    Direct.advance M i (kShift M x) = omitSlot M (i+1) (Direct.advance M i x) := by
  simp only [Direct.advance,kShift,omitSlot,←shift_comp]
  apply (RealizePair.slot_agree _ _ _).mpr
  rintro (_|j) _ <;> simp [skipAt,skipSecond]
  omega

theorem lower (h : Retract i (Direct.advance M i '' F)) : Traces.Layer.On i F := by
  obtain ⟨g,e,d⟩ := h
  refine ⟨g ∘ Direct.advance M i,(DiagramOn.reindex (Direct.right i)).comp d
    (Set.mapsTo_image _ _),fun x => ?_⟩
  rw [Function.comp_apply,translate,e]

theorem raise (h : ∀ a, Retract i ((fun x => slice x a) '' F)) : Retract (i+1) F := by
  choose G inv d using h
  choose g w using fun x => assemble fun a => G a (slice x a)
  refine ⟨g,?_,(slice_iff (fun a p => G a (slice p a)) w).mpr ?_⟩
  · intro x
    apply slice_eq_iff.mpr
    refine Filter.mem_of_superset (M.U.inter_mem (w (omitSlot M (i+2) x)) (slice_omit x (i+1))) ?_
    rintro a ⟨v,t⟩
    exact (Eq.trans v (congrArg (G a) t)).trans (inv a (slice x a))
  intro B m
  exact Filter.mem_of_superset (slice_finite B) fun a u =>
    DiagramOn.comp u (d a) (fun x k => ⟨x,m k,rfl⟩)

theorem least_cost (M : NormalMeasure Ω) (i : ℕ) : IsLeast (losses M i) (cost M i) := by
  obtain ⟨F,_,v⟩ := (least M i).1
  exact ⟨csInf_mem ⟨_,Direct.advance M i '' F,rfl,mt lower v⟩,fun _ h => csInf_le' h⟩

theorem retract (b : #F < cost M i) : Retract i F := by
  by_contra t
  exact b.not_ge ((least_cost M i).2 ⟨F,rfl,t⟩)

theorem costs (M : NormalMeasure Ω) (i : ℕ) :
    size M 0 ≤ cost M i ∧ cost M i ≤ size M i := by
  obtain ⟨F,e,n⟩ := (least_cost M i).1
  obtain ⟨A,l,r⟩ := (least M i).1
  exact ⟨le_of_not_gt fun v => n (omitted (e.trans_lt v) i),
    ((least_cost M i).2 ⟨_,rfl,mt lower r⟩).trans (mk_image_le.trans_eq l)⟩

theorem zero (M : NormalMeasure Ω) : cost M 0 = size M 0 :=
  le_antisymm (costs M 0).2 (costs M 0).1

theorem increasing (M : NormalMeasure Ω) : Monotone (cost M) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  obtain ⟨F,e,v⟩ := (least_cost M (n+1)).1
  exact le_of_not_gt fun h => v (raise (fun a => retract (mk_image_le.trans_lt (e.trans_lt h))))

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.translate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.raise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.least_cost
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.costs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.increasing
