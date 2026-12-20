import LogicUnity.CrossRepo.BOPathIntervalGap
import LogicUnity.CrossRepo.ImageCoreLocalCopy

/-!
# Reflection with outputs strictly below the input roof
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}

open Projection (calls rank_le_calls)
open JointPinsFullDemandReduction
open SubtleOmega (imageSystem)

def Inside (R : List O → ℕ → Prop) : Prop :=
  ∀ (xs : List O) (top : O) (l : ℕ), R (xs ++ [top]) l →
    ∀ F : Finset O, (∀ y ∈ F, y < top) →
    ∃ h : O → O, (∀ y ∈ F, h y < top) ∧
      (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
      (∀ ys m, R ys m → (∀ y ∈ ys, y ∈ F) → R (ys.map h) m)

theorem native_inside : Inside (imageSystem O).Fact := by
  intro xs top l h F e
  have r := (SubtleOmega.fact_unfold (by simp : (xs++[top]).getLast?=some top) h).1
  have t : ∀ x∈xs, x<top := fun _ v =>
    (List.pairwise_append.mp r.1.1).2.2 _ v _ (by simp)
  have k := r.2.1
  rw [List.dropLast_concat] at k
  exact ImageCoreBlocks.bounded_refl t k e

theorem Inside.tail (a : O) (h : Inside T.Fact) : Inside (imageTail T a).Fact := by
  intro xs top l v F e
  change T.Fact ((xs++[top]).map (up a)) l at v
  classical
  let G := insert a (F.image (up a))
  have cell : a∈G := Finset.mem_insert_self ..
  have mem (y : O) (u : y∈F) : up a y∈G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ u)
  have low : ∀ z∈G,z<up a top := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|v
    · exact above _ _
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp v
    exact strict _ (e y j)
  rw [List.map_append,List.map_singleton] at v
  obtain ⟨g,s,o,t,p,r⟩ := h _ _ _ v G low
  have fix : g a=a := by
    apply t _ cell
    intro z u
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    exact above _ _
  let f := fun z=>down a (g (up a z))
  have act (y) (u : y∈F) : up a (f y)=g (up a y) :=
    raise (fix.symm.trans_lt (o _ cell _ (mem _ u) (above _ _)))
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro y u
    apply (strict a).lt_iff_lt.mp
    rw [act _ u]
    exact s _ (mem _ u)
  · intro y u z v k
    apply (strict a).lt_iff_lt.mp
    rw [act _ u,act _ v]
    exact o _ (mem _ u) _ (mem _ v) (strict _ k)
  · intro y u k
    apply (strict a).injective
    rw [act _ u]
    apply t _ (mem _ u)
    intro z v
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp v
    exact strict _ (k _ j)
  · intro i x y b c u
    apply (strict a).injective
    rw [act _ u]
    exact p i _ _ (by simp [b]) (by simp [c]) (mem _ u)
  · intro ys m H V
    have m' : ∀ y∈ys.map (up a),y∈G := by
      intro y u
      obtain ⟨z,w,rfl⟩ := List.mem_map.mp u
      exact mem _ (V _ w)
    have J := r _ _ H m'
    change T.Fact ((ys.map f).map (up a)) m
    rw [List.map_map] at J ⊢
    have eq : ys.map (up a ∘ f)=ys.map (g ∘ up a) := List.map_congr_left (fun y u=>act y (V _ u))
    rwa [eq]

end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.native_inside
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Inside.tail
