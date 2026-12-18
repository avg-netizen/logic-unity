import LogicUnity.CrossRepo.DotRelativeUpProject
import LogicUnity.CrossRepo.CompressAtLimit

namespace LogicUnity.CrossRepo.DotRelativeFiniteEnvelope
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le)

theorem finite_dominated_representatives {A : Type*} [PartialOrder A] [WellQuasiOrderedLE A]
    (S : Set A) : ∃ F : Finset A, (∀ x∈F,x∈S) ∧ ∀ x∈S, ∃ y∈F,y≤x := by
  let N : Set A := {x | x∈S ∧ ∀ y∈S, y≤x → x≤y}
  have Nfin : N.Finite := by
    by_contra! inf
    haveI : Infinite N := Set.infinite_coe_iff.2 inf
    let f := Infinite.natEmbedding N
    obtain ⟨i,j,ij,le⟩ := wellQuasiOrdered_le (fun n=>((f n):A))
    have e : f i=f j := Subtype.ext (le_antisymm le ((f j).2.2 _ (f i).2.1 le))
    exact ij.ne (f.injective e)
  refine ⟨Nfin.toFinset,fun x xm=>(Nfin.mem_toFinset.1 xm).1,?_⟩
  intro x xm
  haveI : WellFoundedLT A := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨y,⟨ys,yx⟩,min⟩ := wellFounded_lt.has_min {y | y∈S ∧ y≤x} ⟨x,xm,le_rfl⟩
  refine ⟨y,Nfin.mem_toFinset.2 ⟨ys,?_⟩,yx⟩
  intro z zs zy
  by_contra non
  exact min z ⟨zs,zy.trans yx⟩ (lt_of_le_not_ge zy non)

/-- A finite signature may carry arbitrary constraints on each of its
ordinal vectors. There is a common finite coordinate palette that
retains one pointwise-smaller legal vector of every realized type. -/
theorem finite_vector_palette {I A : Type*} [Fintype I] [Fintype A]
    (ok : A→(I→O)→Prop) {k : O} (k0 : 0<k)
    (bound : ∀ a f,ok a f → ∀ i,f i<k) :
    ∃ W : Finset O, 0∈W ∧ (∀ w∈W,w<k) ∧
      ∀ a f,ok a f → ∃ g,ok a g ∧ g≤f ∧ ∀ i,g i∈W := by
  let F (a : A) : Finset (I→O) := Classical.choose (finite_dominated_representatives {f | ok a f})
  have use (a : A) := Classical.choose_spec (finite_dominated_representatives {f | ok a f})
  let W := insert 0 (Finset.univ.biUnion fun a : A=>(F a).biUnion fun f=>Finset.univ.image f)
  refine ⟨W,Finset.mem_insert_self _ _,?_,?_⟩
  · intro w wm
    rcases Finset.mem_insert.1 wm with rfl|wm
    · exact k0
    · obtain ⟨a,_,wa⟩ := Finset.mem_biUnion.1 wm
      obtain ⟨f,fm,wf⟩ := Finset.mem_biUnion.1 wa
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 wf
      exact bound a f ((use a).1 _ fm) i
  · intro a f hf
    obtain ⟨g,gm,gf⟩ := (use a).2 _ hf
    refine ⟨g,(use a).1 _ gm,gf,fun i=>?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a,Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨g,gm,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩)

#print axioms finite_dominated_representatives
#print axioms finite_vector_palette
end LogicUnity.CrossRepo.DotRelativeFiniteEnvelope
