import LogicUnity.CrossRepo.JointPinsCardinalStageDown

/-!
# Native rows and formulas for arbitrary sets of labels

There is no cardinal bound on the label set. A countable
reflection containing one complete chart suffices to identify
that chart's intrinsic truth. The finite amalgamation theorem
then identifies all the intrinsic truth of the expansion.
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
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}

structure Ready (A : Atlas M H) : Prop where
  countable : H.Countable
  names : ∃ d : Ω, Names d H

theorem ready (M : NormalMeasure Ω) :
    ∃ (H : Set (IterUlt M)) (A : Atlas M H) (g : Ω → Ω) (C : Atlas.Code A),
      Ready A ∧ Pointed A g ∧ C.Marked := by
  have l := many M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨Y,_,b,w⟩ := Ground.names (M:=M) (F:=∅) d le_rfl (by simp)
  have m := b.trans_lt l
  obtain ⟨S,x⟩ := checks w m (fun _ : PUnit.{u+1} => binary (fun _ _ => True))
    (mk_le_aleph0.trans_lt l)
  obtain ⟨a⟩ := enumerate x.large
  obtain ⟨e⟩ := enumerate (M:=M) (Filter.mem_of_superset x.large (seed_subset x))
  obtain ⟨A,g,v⟩ := pointed_at x m a e.symm
  obtain ⟨C,r⟩ := Atlas.Code.marked v
  exact ⟨Y,A,g,C,⟨le_aleph0_iff_set_countable.mp b,d,w⟩,v,r⟩

variable (a : Ready A)
include a

theorem bridge (b : Basis X) (u : Good X w) :
    Elementary (column A u) ∧
      ∀ n x y, E n x y ↔ E n (column A u ∘ x) (column A u ∘ y) := by
  classical
  obtain ⟨P,t,c,l,e,k⟩ := down A a.countable b (Set.countable_range w)
  obtain ⟨d,j⟩ := a.names
  obtain ⟨D,v⟩ := checks j A.small (fun _ : PUnit.{u+1} => binary (fun _ _ => True))
    (mk_le_aleph0.trans_lt (many M))
  have z : Products.Carrier (hull A (X ∩ P)) := small v (fun i => ⟨b i,l i⟩)
    ((le_aleph0_iff_set_countable.mpr (c.mono Set.inter_subset_right)).trans_lt (many M))
  have m : Good (X ∩ P) w := ⟨u.1,fun i => ⟨u.2 i,t (Set.mem_range_self _)⟩⟩
  let Y := {x : hull A X | x.val ∈ P}
  have q (x : hull A (X ∩ P)) : x.val ∈ hull A X ∩ P := e ▸ x.property
  let f : hull A (X ∩ P) → Y := fun x => ⟨⟨x.val,(q x).1⟩,(q x).2⟩
  have su : Function.Surjective f := fun x => ⟨⟨x.val.val,
    e.symm ▸ (show x.val.val ∈ hull A X ∩ P from ⟨x.val.property,x.property⟩)⟩,rfl⟩
  let iso := StrictMono.orderIsoOfSurjective f (fun _ _ v => v) su
  have o : column A u = Subtype.val ∘ iso ∘ column A m := rfl
  rw [o]
  refine ⟨k.incl.comp ((Products.iso_elementary iso higher).comp (inner z m)),?_⟩
  intro n x y
  exact (inside z m n x y).trans
    ((Products.iso_rows iso _ _ _).trans (k.rows _ (iso ∘ column A m ∘ x) (iso ∘ column A m ∘ y)))

theorem carrier (b : Basis X) : Products.Carrier (hull A X) :=
  carrier_of_columns b (fun _ h => (bridge a b h).1) (fun _ h => (bridge a b h).2)

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.ready
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.bridge
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.carrier
