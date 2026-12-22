import LogicUnity.CrossRepo.ImageCoreExchangeProfiles

/-!
# No finite set of lower labels can witness the comparison failure

Uniformity includes every finite selection of labels above the cut
below d, with no bound on their size or distance from the cut.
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
variable {U V W : List Ω} {s t o : Ω}


omit [WellFoundedLT Ω] in
theorem list_of_image (k : ∀ z ∈ xs, z ∈ F.image f) :
    ∃ ys : List Ω, (∀ y ∈ ys, y ∈ F) ∧ ys.map f = xs := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨y,b,rfl⟩ := Finset.mem_image.mp (k _ List.mem_cons_self)
    obtain ⟨ys,s,rfl⟩ := ih (fun z i => k z (List.mem_cons_of_mem _ i))
    exact ⟨y::ys,fun _ l => (List.mem_cons.mp l).elim (fun t => t.symm ▸ b)
      (fun i => s _ i),rfl⟩

theorem Dominates.preserves (v : Dominates q d F f (h ∘ f)) (c : Cut q)
    (j : StrictMono h) (k : ∀ x, q ≤ x → h x = x)
    (low : ∀ z ∈ xs, z < d) (sub : ∀ z ∈ xs, z < q → z ∈ F.image f)
    (t : Fact xs l) : Fact (xs.map h) l := by
  rcases lt_or_ge xs.length (l+2) with n|n
  · apply (fact_iff_shape_of_len_lt (by simpa using n)).mpr
    exact (shape_map_iff_of_strictMonoOn (F:=xs.toFinset)
      (fun _ _ _ _ a => j a) (fun _ i => List.mem_toFinset.mpr i)).mp (fact_shape t)
  by_cases e : ∃ x ∈ xs, x < q
  · have pre := c t n e
    obtain ⟨ys,w,u⟩ := list_of_image (fun z i =>
      sub z (List.mem_of_mem_dropLast i) (pre z i))
    have ne := List.ne_nil_of_length_pos (show 0 < xs.length by omega)
    let z := xs.getLast ne
    have eq : ys.map f ++ [z] = xs := by rw [u];exact List.dropLast_append_getLast ne
    rcases lt_or_ge z q with a|a
    · obtain ⟨y,m,r⟩ := Finset.mem_image.mp (sub _ (List.getLast_mem ne) a)
      have eq' : (ys ++ [y]).map f = xs := by rw [List.map_append,List.map_singleton,r]; exact eq
      rw [←eq',List.map_map]
      exact (v _ l (fun _ i => (List.mem_append.mp i).elim (w _)
        (fun b => (List.mem_singleton.mp b).symm ▸ m))).1 (by rwa [eq'])
    rw [←eq,List.map_append,List.map_singleton,k _ a,List.map_map]
    exact (v _ l w).2 z a (low _ (List.getLast_mem ne)) (by rwa [eq])
  push Not at e
  rwa [List.map_congr_left (g:=id) (fun z i => k z (e z i)),List.map_id]

theorem Dominates.positive (v : Dominates q d F f (h ∘ f)) (c : Cut q)
    (s : IntervalShift a t b h) (v₁ : p ≤ a) (v₂ : b ≤ q)
    (low : ∀ z ∈ G, z < d) (sub : ∀ z ∈ G, z < q → z ∈ F.image f) :
    PosCopy p G h :=
  ⟨fun _ _ _ _ i => s.strict i, fun _ _ i => s.fixed _ (.inl (i.trans_le v₁)),
    fun _ _ u => v.preserves c s.strict (fun _ i => s.fixed _ (.inr (v₂.trans i)))
      (fun _ j => low _ (u _ j)) (fun _ j => sub _ (u _ j))⟩

theorem Dominates.fresh (v : Dominates q d F f (h ∘ f)) (c : Cut q)
    (s : IntervalShift a t b h) (v₂ : b ≤ q)
    (loss : LostOn a b r h xs n) (bound : r ≤ d) :
    ∃ z ∈ xs, z < q ∧ z ∉ F.image f := by
  by_contra! k
  exact loss.2.2.2 (v.preserves c s.strict (fun _ i => s.fixed _ (.inr (v₂.trans i)))
    (fun _ i => (loss.1 _ i).trans_le bound) k loss.2.2.1)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.list_of_image
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Dominates.preserves
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Dominates.positive
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Dominates.fresh
