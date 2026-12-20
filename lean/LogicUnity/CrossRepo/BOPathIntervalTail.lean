import LogicUnity.CrossRepo.BOPathProjectionCalls
import LogicUnity.CrossRepo.ImageCoreRanks

/-!
# Reflection above an arbitrary point of an ordinal system

The additional point is fixed in the reflected finite set. Every
other input stays strictly above it, so the entire response can be
read in the translated tail.
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


noncomputable def up (a t : O) := a+1+t
noncomputable def down (a t : O) := t-(a+1)

theorem strict (a : O) : StrictMono (up a) := (isNormal_add_right _).strictMono

theorem above (a x : O) : a<up a x := (lt_add_one a).trans_le le_self_add

theorem lower (a x : O) : down a (up a x)=x := Ordinal.add_sub_cancel _ _

theorem raise (h : a<x) : up a (down a x)=x :=
  Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt h)

theorem lifted_map (h : ∀ x∈xs, a<x) : (xs.map (down a)).map (up a)=xs := by
  rw [List.map_map]
  exact List.map_congr_left (g:=id) (fun x hx=>raise (h x hx)) |>.trans (List.map_id _)

theorem on_tail (S : Sys O) (a : O) (xs : List O) (top : O) (l : ℕ)
    (h : S.Fact ((xs++[top]).map (up a)) l)
    (F : Finset O) (e : ∀ y∈F, y<top) :
    ∃ f : O → O, (∀ y∈F, ∀ z∈F, y<z → f y<f z) ∧
      (∀ y∈F, (∀ z∈xs, y<z) → f y=y) ∧
      (∀ i x y, xs[i]?=some x → xs[i+l]?=some y → y∈F → f y=x) ∧
      (∀ (ys : List O) m, S.Fact (ys.map (up a)) m → (∀ y∈ys,y∈F) →
        S.Fact ((ys.map f).map (up a)) m) := by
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
  rw [List.map_append,List.map_singleton] at h
  obtain ⟨g,o,t,p,r⟩ := S.reflect _ _ _ h G low
  have fix : g a=a := by
    apply t _ cell
    intro z u
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    exact above _ _
  let f := fun z=>down a (g (up a z))
  have act (y) (u : y∈F) : up a (f y)=g (up a y) :=
    raise (fix.symm.trans_lt (o _ cell _ (mem _ u) (above _ _)))
  refine ⟨f,?_,?_,?_,?_⟩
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
    rw [List.map_map] at J ⊢
    have eq : ys.map (up a ∘ f)=ys.map (g ∘ up a) := List.map_congr_left (fun y u=>act y (V _ u))
    rwa [eq]

noncomputable def tail (S : Sys O) (a : O) : Sys O where
  Fact xs l := S.Fact (xs.map (up a)) l
  reflect := on_tail S a
  pointer _ _ _ _ _ _ := S.pointer _ _ _ _ _ _

end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.strict
#print axioms LogicUnity.CrossRepo.BOPath.Interval.lower
#print axioms LogicUnity.CrossRepo.BOPath.Interval.raise
#print axioms LogicUnity.CrossRepo.BOPath.Interval.lifted_map
#print axioms LogicUnity.CrossRepo.BOPath.Interval.on_tail
#print axioms LogicUnity.CrossRepo.BOPath.Interval.tail
