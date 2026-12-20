import LogicUnity.CrossRepo.JointPinsCardinalBaseAlignment

/-!
# Transporting both signed diagrams by an ordered change of labels

On each prescribed finite family the two valuations are obtained
from one list of source names in two increasing charts. The charts
can depend on the finite family. The substitution on the iterate is
the same for all of them.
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

namespace Atlas
variable (A : Atlas M H)

variable {F : Set (IterUlt M)} {B : Finset (IterUlt M)}
variable {f : IterUlt M → IterUlt M}

structure Code (A : Atlas M H) where
  term : I → H
  labels : I → ℕ → I
  mono : ∀ x, StrictMono (labels x)
  back : ∀ x, A.build (term x) (labels x) = x

namespace Code
variable {A}

noncomputable def change (C : Code A) (f : I → I) (x : I) :=
  A.build (C.term x) (f ∘ C.labels x)

noncomputable def slots (C : Code A) (B : Finset I) : Finset I :=
  B.biUnion fun x => (Finset.range (span (C.term x))).image (C.labels x)

variable (C : Code A)

theorem table (h : StrictMonoOn f (C.slots B : Set I)) :
    AE M {t | ∃ u v : ℕ → Ω, StrictMono u ∧ StrictMono v ∧ ∀ x ∈ B, ∃ a : H,
      A.read u a = val x t ∧ A.read v a = val (C.change f x) t} := by
  have row (x) : AE M {t | A.read (vals (C.labels x) t) (C.term x) = val x t ∧
      A.read (vals (f ∘ C.labels x) t) (C.term x) = val (C.change f x) t} := by
    refine ((A.at_build (C.term x) (C.labels x)).inter
      (A.at_build (C.term x) (f ∘ C.labels x))).mono ?_
    rintro t ⟨a,b⟩
    exact ⟨(Eq.symm a).trans (congrArg (run t) (C.back x)),Eq.symm b⟩
  have l := AE.list (M:=M) B.toList _ (fun x _ => row x)
  have e : StrictMonoOn (id : I → I) (C.slots B : Set I) := strictMono_id.strictMonoOn _
  refine ((reads_order e).inter ((reads_order h).inter l)).mono ?_
  rintro t ⟨d,k,z⟩
  obtain ⟨u,r,y⟩ := chart d
  obtain ⟨v,w,b⟩ := chart k
  refine ⟨u,v,r,w,fun x m => ?_⟩
  have q (i) (p : i < span (C.term x)) : C.labels x i ∈ C.slots B :=
    Finset.mem_biUnion.mpr ⟨x,m,Finset.mem_image_of_mem _ (Finset.mem_range.mpr p)⟩
  obtain ⟨a,n,o⟩ := A.align (g:=fun z => val z t) (h:=fun z => val (f z) t) (C.term x) (C.mono x) q r w y b
  have j := z _ (Finset.mem_toList.mpr m)
  exact ⟨a,n.trans j.1,o.trans j.2⟩

theorem tabulate (h : StrictMonoOn f (C.slots B : Set I)) :
    AE M {t | ∃ u v : ℕ → Ω, StrictMono u ∧ StrictMono v ∧ ∃ g : I → H, ∀ x ∈ B,
      A.read u (g x) = val x t ∧ A.read v (g x) = val (C.change f x) t} := by
  classical
  refine (C.table h).mono ?_
  rintro t ⟨u,v,d,k,w⟩
  choose g e using w
  exact ⟨u,v,d,k,fun x => if h : x ∈ B then g x h else A.point 0,
    fun x m => by simp only [dif_pos m]; exact e x m⟩

theorem finite_signed (h : StrictMonoOn f (C.slots B : Set I)) :
    DiagramOn (B : Set I) (C.change f) := by
  constructor
  · intro φ x m
    obtain ⟨t,⟨u,v,d,k,g,w⟩,b,e⟩ :=
      ((C.tabulate h).inter ((ae_fm φ x).inter (ae_fm φ (C.change f ∘ x)))).nonempty
    have l : Sat φ (A.read u ∘ (g ∘ x)) ↔ Sat φ (vals x t) :=
      sat_congr _ (fun i r => (w _ (m i r)).1)
    have r : Sat φ (A.read v ∘ (g ∘ x)) ↔ Sat φ (vals (C.change f ∘ x) t) :=
      sat_congr _ (fun i r => (w _ (m i r)).2)
    have j := (A.truth _ d φ (g ∘ x)).trans (A.truth _ k φ (g ∘ x)).symm
    exact Iff.trans b (l.symm.trans (j.trans (r.trans (Iff.symm e))))
  intro n x y m
  obtain ⟨t,⟨u,v,d,k,g,w⟩,b,e⟩ :=
    ((C.tabulate h).inter ((ae_row n x y).inter (ae_row n (C.change f ∘ x)
      (C.change f ∘ y)))).nonempty
  have l : E n (A.read u ∘ (g ∘ x)) (A.read u ∘ (g ∘ y)) ↔ E n (vals x t) (vals y t) :=
    ground_rows (fun i r => (w _ (m i r).1).1) (fun i r => (w _ (m i r).2).1)
  have r : E n (A.read v ∘ (g ∘ x)) (A.read v ∘ (g ∘ y)) ↔
      E n (vals (C.change f ∘ x) t) (vals (C.change f ∘ y) t) :=
    ground_rows (fun i r => (w _ (m i r).1).2) (fun i r => (w _ (m i r).2).2)
  have j := (A.signs _ d n (g ∘ x) (g ∘ y)).symm.trans (A.signs _ k n _ _)
  exact Iff.trans b (l.symm.trans (j.trans (r.trans (Iff.symm e))))

end Code
end Atlas
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.table
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.tabulate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.finite_signed
