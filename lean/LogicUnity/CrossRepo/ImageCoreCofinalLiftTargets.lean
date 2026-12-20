import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomRecovery

/-!
# Lowering roofs while fixing only the destinations

After solving a reflection request, the second positive map
only needs to fix the aligned destinations and the points
below the head. Source labels for the alignments may be far
above the parameter bound. The pointer clause uses its own
destinations.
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


def Targets (q : Ω) (xs : List Ω) (l : ℕ) :=
  (∃ t ∈ xs, t ≤ q) ∧ ∀ i a b, xs[i]? = some a → xs[i+l]? = some b → a < q

omit [WellFoundedLT Ω] in
theorem targets_weak (pw : xs.Pairwise (· < ·)) (ne : xs ≠ []) (u : 0 < l)
    (k : ∀ a ∈ xs, a ≤ q) : Targets q xs l := by
  have i := List.head_mem ne
  refine ⟨⟨_,i,k _ i⟩,?_⟩
  intro j a b t w
  obtain ⟨e,rfl⟩ := List.getElem?_eq_some_iff.mp t
  obtain ⟨r,rfl⟩ := List.getElem?_eq_some_iff.mp w
  exact (List.pairwise_iff_getElem.mp pw _ _ e r (by omega)).trans_le (k _ (List.getElem_mem _))

omit [WellFoundedLT Ω] in
theorem targets_pivot (pw : xs.Pairwise (· < ·)) (m : xs.length ≤ 2*l)
    (n : l < xs.length) (v : xs[l] ≤ q) : Targets q xs l := by
  refine ⟨⟨_,List.getElem_mem _,v⟩,?_⟩
  intro j a b t w
  obtain ⟨e,rfl⟩ := List.getElem?_eq_some_iff.mp t
  have r := (List.getElem?_eq_some_iff.mp w).1
  exact (List.pairwise_iff_getElem.mp pw _ _ e n (by omega)).trans_le v

theorem Targets.refl (k : Targets q xs l) (v : ∀ y ∈ xs, y < p)
    (pz : p ≤ z) (u : Local q p z) (r : Refl (BelowR Fact z) xs z l) :
    Refl (BelowR Fact p) xs p l := by
  intro F t
  obtain ⟨f,g,m,h,j,w⟩ := bounded_refl
    (fun _ i => (v _ i).trans_le pz) r (F:=F) (fun _ i => (t _ i).trans_le pz)
  have sub (y) (i : y ∈ F) := Finset.mem_image_of_mem f i
  obtain ⟨s,a,b⟩ := u (F.image f) (fun _ i => by
    obtain ⟨y,o,rfl⟩ := Finset.mem_image.mp i
    exact g _ o)
  refine ⟨s ∘ f,fun _ i _ o l => a.1 _ (sub _ i) _ (sub _ o) (m _ i _ o l),?_,?_,?_⟩
  · intro y i l
    obtain ⟨c,o,e⟩ := k.1
    exact (a.2.1 _ (sub _ i) ((h _ i l).trans_lt ((l _ o).trans_le e))).trans (h _ i l)
  · intro n c d t w i
    have e := j _ _ _ t w i
    exact (a.2.1 _ (sub _ i) (e.trans_lt (k.2 _ _ _ t w))).trans e
  intro ys n old lim
  refine ⟨?_,?_⟩
  · rw [← List.map_map]
    apply a.2.2 _ _ _ (w _ _ old.1 lim)
    intro y i
    obtain ⟨y,o,rfl⟩ := List.mem_map.mp i
    exact sub _ (lim _ o)
  intro y i
  obtain ⟨y,o,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? i)
  exact b _ (sub _ (lim _ o))

theorem Targets.basic (k : Targets q xs l)
    (ptr : l = 3 → xs.length = 5 → Targets q (xs.drop 3) 1) (v : ∀ y ∈ xs, y < p)
    (pz : p ≤ z) (u : Local q p z) (r : Basic (BelowR Fact z) z (xs ++ [z]) l) :
    Basic (BelowR Fact p) p (xs ++ [p]) l := by
  obtain ⟨a,b,c⟩ := r
  refine ⟨shape_smaller a v,?_,?_⟩
  · rw [List.dropLast_concat] at b ⊢
    exact k.refl v pz u b
  intro l3 six
  have len : xs.length = 5 := by simp at six;omega
  obtain ⟨s,w⟩ := c l3 (by simpa using six)
  rw [List.drop_append_of_le_length (by omega)] at s w ⊢
  have t (y) (i : y ∈ xs.drop 3) := v y (List.mem_of_mem_drop i)
  refine ⟨shape_smaller s t,?_⟩
  rw [List.dropLast_concat] at w ⊢
  exact (ptr l3 len).refl t pz u w

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.targets_pivot
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Targets.refl
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Targets.basic
