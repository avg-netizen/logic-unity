import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomContact
import Mathlib.Data.Fintype.List

/-!
# Finite tables of order and reflection facts

Even with coincident labels there are only finitely many tables
of a given arity. Equality of the tables transports every fact
on the underlying support.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


variable {ι : Type*} [Fintype ι]

abbrev TestsIndex (ι : Type*) [Fintype ι] :=
  {xs : List ι // xs.Nodup} × Fin (Fintype.card ι + 1)

abbrev SmallTable (ι : Type*) [Fintype ι] :=
  (ι → ι → Prop) × (TestsIndex ι → Prop) × (ι → Prop)

def smallTable (w : ι → Ω) (A : Finset Ω) : SmallTable ι :=
  (fun i j => w i < w j,fun t => Fact (t.1.1.map w) t.2.1,fun i => w i ∈ A)

variable {w v : ι → Ω}

theorem table_order (k : smallTable w A = smallTable v F) (i j : ι) :
    w i < w j ↔ v i < v j :=
  iff_of_eq (congrFun (congrFun (congrArg Prod.fst k) i) j)

theorem table_mem (k : smallTable w A = smallTable v F) (i : ι) :
    w i ∈ A ↔ v i ∈ F :=
  iff_of_eq (congrFun (congrArg (fun t => t.2.2) k) i)

theorem table_fact (k : smallTable w A = smallTable v F) (is : List ι)
    (u : Fact (is.map w) l) : Fact (is.map v) l := by
  have len := (fact_shape u).2.2
  rw [List.length_map] at len
  have ne : is.Nodup := ((fact_shape u).1.imp (fun h => ne_of_lt h)).of_map w
    (fun _ _ h q => h (congrArg w q))
  let m : TestsIndex ι := (⟨is,ne⟩,⟨l,by have := ne.length_le_card;omega⟩)
  exact (iff_of_eq (congrFun (congrArg (fun t => t.2.1) k) m)).mp u

structure TestMap (H A : Finset Ω) (H' A' : Finset Ω) (f : Ω → Ω) : Prop where
  on : ∀ z ∈ H, f z ∈ H'
  mem : ∀ z ∈ H, z ∈ A ↔ f z ∈ A'
  strict : ∀ x ∈ H, ∀ y ∈ H, x < y → f x < f y
  facts : ∀ zs l, (∀ t ∈ zs, t ∈ H) → Fact zs l → Fact (zs.map f) l

theorem table_map (k : smallTable w A = smallTable v F)
    (u : ∀ z, z ∈ H ↔ ∃ i, w i = z) (t : ∀ z, z ∈ G ↔ ∃ i, v i = z) :
    ∃ f, TestMap H A G F f := by
  classical
  let f (z) := if e : z ∈ H then v (Classical.choose ((u _).mp e)) else z
  have eq (i) : f (w i) = v i := by
    have e := (u _).mpr ⟨i,rfl⟩
    rw [show f (w i) = _ from dif_pos e]
    have j := Classical.choose_spec ((u _).mp e)
    exact le_antisymm (le_of_not_gt (fun h => (table_order k _ _).mpr h |>.ne <| j.symm))
      (le_of_not_gt (fun h => (table_order k _ _).mpr h |>.ne <| j))
  refine ⟨f,⟨?_,?_,?_,?_⟩⟩
  · intro z e
    obtain ⟨i,rfl⟩ := (u _).mp e
    exact (t _).mpr ⟨_,(eq i).symm⟩
  · intro z e
    obtain ⟨i,rfl⟩ := (u _).mp e
    rw [eq,table_mem k]
  · intro x a y b l
    obtain ⟨i,rfl⟩ := (u _).mp a
    obtain ⟨j,rfl⟩ := (u _).mp b
    rw [eq,eq]
    exact (table_order k _ _).mp l
  intro zs l sub h
  have ex : ∃ is : List ι, is.map w = zs := by
    clear h
    induction zs with
    | nil => exact ⟨[],rfl⟩
    | cons x zs ih =>
      obtain ⟨i,rfl⟩ := (u _).mp (sub x List.mem_cons_self)
      obtain ⟨is,e⟩ := ih (fun _ j => sub _ (List.mem_cons_of_mem _ j))
      exact ⟨i::is,by rw [List.map_cons,e]⟩
  obtain ⟨is,rfl⟩ := ex
  rw [List.map_map,show f ∘ w = v from funext eq]
  exact table_fact k _ h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.table_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.table_map
