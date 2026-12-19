import LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation

/-!
# A uniform bound for each block of shifted pins

For a fixed parameter cut a, each failed positive covering below
posNext a is witnessed by a single finite test already inside the cut.
That same test bounds every shift, at every index and every stride.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


theorem pin_copy (h : Fact zs l) (v : i+l+1 < zs.length)
    (e : ∀ x ∈ F, x < zs[i+l]'(by omega)) :
    ∃ f, PosCopy (zs[0]'(by omega)) F f ∧ ∀ x ∈ F, f x < zs[i]'(by omega) := by
  classical
  have m := (fact_shape h).1
  have nz : zs ≠ [] := by intro k; simp [k] at v
  let c := zs.getLast nz
  have last : zs.getLast? = some c := List.getLast?_eq_some_getLast nz
  let b := zs[i+l]'(by omega)
  have t : b < c := by
    unfold c b
    rw [List.getLast_eq_getElem nz]
    exact List.pairwise_iff_getElem.mp m _ _ _ _ (by omega)
  have d : ∀ y ∈ insert b F, y < c := by
    intro y k
    rcases Finset.mem_insert.mp k with rfl|s
    exacts [t,(e _ s).trans t]
  obtain ⟨f,u,r,o',w⟩ := (fact_unfold last h).1.2.1 _ d
  have z (j : ℕ) (s : j+1 < zs.length) :
      zs.dropLast[j]? = some (zs[j]'(by omega)) := by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  have fb : f b = zs[i]'(by omega) :=
    o' i _ _ (z i (by omega)) (z _ v) (Finset.mem_insert_self b F)
  have sub : F ⊆ insert b F := Finset.subset_insert _ _
  refine ⟨f,⟨fun _ s _ k l => u _ (sub s) _ (sub k) l,?_,
    fun as' r' g h' => below_map d w as' r' h' (fun _ k => sub (g _ k))⟩,?_⟩
  · intro y s p
    apply r y (sub s)
    intro a j
    obtain ⟨k,t,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast j)
    rcases Nat.eq_zero_or_pos k with rfl|k
    · exact p
    exact p.trans (List.pairwise_iff_getElem.mp m 0 _ _ _ k)
  exact fun x s => (u x (sub s) _ (Finset.mem_insert_self _ _) (e x s)).trans_eq fb

include reg

theorem inside_failure (ca : (Set.Iio a).Countable) (h : p < posNext a) :
    ∃ G : Finset Ω, (∀ y ∈ G, y < posNext a) ∧
      ∀ f, PosCopy a G f → ∃ y ∈ G, p ≤ f y := by
  classical
  have k := posNext_spec reg ca
  have t : ¬ PosCovers a p := fun v => h.not_ge (k.2.2.1 p v)
  unfold PosCovers at t
  push Not at t
  obtain ⟨F,v⟩ := t
  obtain ⟨g,d,b⟩ := k.2.1 F
  refine ⟨F.image g,?_,?_⟩
  · intro y i
    obtain ⟨x,r,rfl⟩ := Finset.mem_image.mp i
    exact b x r
  intro f l
  have m (p) (w : p ∈ F) := Finset.mem_image_of_mem g w
  obtain ⟨x,w,u⟩ := v _ (posCopy_comp le_rfl d m l)
  exact ⟨g x,m x w,u⟩

def BlockBound (a p q : Ω) : Prop :=
  ∀ {zs : List Ω} {l i : ℕ} (h : Fact zs l) (v : i+l+1 < zs.length),
    a ≤ zs[0]'(by omega) → zs[i]'(by omega) ≤ p → zs[i+l]'(by omega) ≤ q

theorem next_block (ca : (Set.Iio a).Countable) (h : p < posNext a) :
    ∃ q < posNext a, p ≤ q ∧ BlockBound a p q := by
  classical
  obtain ⟨G,b,e⟩ := inside_failure reg ca h
  let H := insert p G
  have n : H.Nonempty := ⟨p,Finset.mem_insert_self _ _⟩
  have r : ∀ x ∈ H, x < posNext a := by
    intro x v
    exact (Finset.mem_insert.mp v).elim (fun t => t.trans_lt h) (b x)
  refine ⟨_,r _ (H.max'_mem n),Finset.le_max' _ _ (Finset.mem_insert_self p G),?_⟩
  intro zs l i w v ha d
  by_contra! t
  obtain ⟨f,u,y⟩ := pin_copy (F:=G) w v (fun x s =>
    (Finset.le_max' H x (Finset.mem_insert_of_mem s)).trans_lt t)
  obtain ⟨z,s,j⟩ := e _ (posCopy_mono_param ha u)
  exact (y _ s).not_ge (d.trans j)


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.pin_copy
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.inside_failure
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.next_block
