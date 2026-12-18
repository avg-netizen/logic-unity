import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Basic

namespace LogicUnity.CrossRepo.DotLinkSixFiniteDiagram
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 Cover)
open RnCarlson2016Part1Sec2

structure Shape (n : ℕ) where
  floor : Fin n→Fin n
  pins : Finset (Fin n)
  move : Finset (Fin n)
  want₁ : Finset (Fin n × Fin n)
  want₂ : Finset (Fin n × Fin n)
  tagged : Finset (Fin n)

instance (n : ℕ) : Finite (Shape n) := by
  apply Finite.of_injective (fun s : Shape n =>
    (s.floor,s.pins,s.move,s.want₁,s.want₂,s.tagged))
  intro a b h
  cases a; cases b; simpa using h

/-- The ordinal parameters (base, residues, fixed points, and lower
bound) are inputs, not labels in the countable shape language. -/
def Places {n : ℕ} (ρ ambient cut u : O) (s : Shape n)
    (v pin : Fin n→O) (g : Fin n→O) : Prop :=
  StrictMono g ∧ (∀ i,g i<cut) ∧
  (∀ i,fOp ρ 0 (g i)=g (s.floor i)) ∧
  (∀ i,rem ρ (g i)=v i) ∧
  (∀ i∈s.pins,g i=pin i) ∧
  (∀ i∈s.move,u<g i) ∧
  (∀ ij∈s.want₁,rel1 ρ (g ij.1) (g ij.2)) ∧
  (∀ ij∈s.want₂,rel2 ρ (g ij.1) (g ij.2)) ∧
  (∀ i∈s.tagged,rel1 ρ (g i) ambient)

noncomputable def grid {n : ℕ} {ρ : O} (f : Fin n→O)
    (cl : ∀ i, ∃ j,fOp ρ 0 (f i)=f j) (X Y : Finset O)
    (tag : O→Prop) : Shape n where
  floor i := Classical.choose (cl i)
  pins := Finset.univ.filter fun i=>f i∈X
  move := Finset.univ.filter fun i=>f i∈Y
  want₁ := Finset.univ.filter fun ij=>rel1 ρ (f ij.1) (f ij.2)
  want₂ := Finset.univ.filter fun ij=>rel2 ρ (f ij.1) (f ij.2)
  tagged := Finset.univ.filter fun i=>tag (f i)

theorem grid_places {ρ ambient cut u : O} {n : ℕ} {f : Fin n→O}
    (cl : ∀ i, ∃ j,fOp ρ 0 (f i)=f j) {X Y : Finset O} {tag : O→Prop}
    (g : O→O) (G : Cover ρ (rel1 ρ) (rel2 ρ) X Y g)
    (p : 0<ρ) (S : StrictMono f) (R : Set.range f=↑(X∪Y))
    (bd : ∀ z∈X∪Y,g z<cut) (low : ∀ y∈Y,u<g y)
    (flags : ∀ i,tag (f i) → rel1 ρ (g (f i)) ambient) :
    Places ρ ambient cut u (grid f cl X Y tag) (fun i=>rem ρ (f i)) f (g ∘ f) := by
  have mf (i) : f i∈X∪Y := by
    change f i∈(↑(X∪Y):Set O)
    rw [←R]
    exact Set.mem_range_self i
  have em := (lemma_2_4_tfae p G.1.1 G.1.2.1.1).1.1 G.1.2.1
  have rs := (lemma_2_4_tfae p G.1.1 G.1.2.1.1).2.1 em
  refine ⟨fun i j h=>G.1.2.1.1 (mf i) (mf j) (S h),fun i=>bd _ (mf i),
    ?_,fun i=>(rs.2 _ (mf i)).symm,?_,?_,?_,?_,?_⟩
  · intro i
    exact (G.1.2.1.2 _ (mf i) _ (mf _) 0 p).1 (Classical.choose_spec (cl i))
  · intro i hi
    exact G.2 _ (Finset.mem_filter.1 hi).2
  · intro i hi
    exact low _ (Finset.mem_filter.1 hi).2
  · intro ij hj
    exact (G.1.2.2 _ (mf _) _ (mf _)).1 (Finset.mem_filter.1 hj).2
  · intro ij hj
    exact (G.1.2.2 _ (mf _) _ (mf _)).2 (Finset.mem_filter.1 hj).2
  · intro i hi
    exact flags _ (Finset.mem_filter.1 hi).2

theorem places_to_cover {ρ ambient cut u : O} {n : ℕ} {f : Fin n→O}
    (cl : ∀ i, ∃ j,fOp ρ 0 (f i)=f j) {X Y : Finset O} {tag : O→Prop}
    (p : 0<ρ) (S : StrictMono f) (R : Set.range f=↑(X∪Y))
    (hf : IsRhoClosed ρ (↑(X∪Y):Set O))
    {g : Fin n→O} (G : Places ρ ambient cut u (grid f cl X Y tag) (fun i=>rem ρ (f i)) f g) :
    ∃ h : O→O, Cover ρ (rel1 ρ) (rel2 ρ) X Y h ∧ (∀ z∈X∪Y,h z<cut) ∧
      (∀ y∈Y,u<h y) ∧ ∀ y∈X∪Y,tag y → rel1 ρ (h y) ambient := by
  let h : O→O := fun z=>if H:z∈Set.range f then g (Classical.choose H) else 0
  have hh (i) : h (f i)=g i := by
    rw [show h (f i)=_ from dif_pos (Set.mem_range_self i)]
    exact congrArg g (S.injective (Classical.choose_spec (Set.mem_range_self i)))
  have hf' (z) (hz : z∈X∪Y) : ∃ i,f i=z := by
    change z∈Set.range f
    rw [R]
    exact hz
  obtain ⟨GM,GC,GF,GR,GP,GY,G₁,G₂,GT⟩ := G
  have homo : StrictMonoOn h (↑(X∪Y):Set O) := by
    intro a ha b hb ab
    obtain ⟨i,rfl⟩ := hf' a ha
    obtain ⟨j,rfl⟩ := hf' b hb
    rw [hh,hh]
    exact GM (S.lt_iff_lt.1 ab)
  have image : IsRhoClosed ρ (h '' (↑(X∪Y):Set O)) := by
    apply (lemma_2_2_3_f0 p).2
    rintro a ⟨x,xm,rfl⟩
    obtain ⟨i,rfl⟩ := hf' x xm
    rw [hh,GF]
    exact ⟨f ((grid f cl X Y tag).floor i), R ▸ Set.mem_range_self _, hh _⟩
  have res : ∀ a∈(↑(X∪Y):Set O),rem ρ a=rem ρ (h a) := by
    intro a ha
    obtain ⟨i,rfl⟩ := hf' a ha
    rw [hh]; exact (GR i).symm
  refine ⟨h,⟨⟨hf,lemma_2_4_3_imp_1 p hf homo ⟨image,res⟩,?_⟩,?_⟩,?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := hf' a ha
    obtain ⟨j,rfl⟩ := hf' b hb
    rw [hh,hh]
    exact ⟨fun e=>G₁ (i,j) (Finset.mem_filter.2 ⟨Finset.mem_univ _,e⟩),
      fun e=>G₂ (i,j) (Finset.mem_filter.2 ⟨Finset.mem_univ _,e⟩)⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := hf' a (Finset.mem_union_left _ ha)
    rw [hh]
    exact GP i (Finset.mem_filter.2 ⟨Finset.mem_univ _,ha⟩)
  · intro a ha
    obtain ⟨i,rfl⟩ := hf' a ha
    rw [hh]; exact GC i
  · intro a ha
    obtain ⟨i,rfl⟩ := hf' a (Finset.mem_union_right _ ha)
    rw [hh]
    exact GY i (Finset.mem_filter.2 ⟨Finset.mem_univ _,ha⟩)
  · intro a ha ht
    obtain ⟨i,rfl⟩ := hf' a ha
    rw [hh]
    exact GT i (Finset.mem_filter.2 ⟨Finset.mem_univ _,ht⟩)

#print axioms grid_places
#print axioms places_to_cover
end LogicUnity.CrossRepo.DotLinkSixFiniteDiagram
