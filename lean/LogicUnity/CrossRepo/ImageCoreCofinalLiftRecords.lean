import LogicUnity.CrossRepo.ImageCoreCofinalLiftDichotomy

/-!
# Positive and signed first occurrences at a fixed last point

The only requirements for lowering a last point with its prefix
fixed are order and terminal tests. This works at an arbitrary point,
including inside a reached interval.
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


def endpoint (p q : Ω) (x : Ω) := if x = p then q else x

omit [WellFoundedLT Ω] in
theorem endpoint_eq : endpoint p q p = q := if_pos rfl

omit [WellFoundedLT Ω] in
theorem endpoint_fix (h : x < p) : endpoint p q x = x := if_neg h.ne

theorem Tests.subset (v : Tests F p q) (s : G ⊆ F) : Tests G p q :=
  fun _ _ t => ⟨t.1,(v _ _ ⟨fun _ i => s (t.1 _ i),t.2⟩).2⟩

theorem Tests.endpoint (v : Tests F p q) (low : ∀ x ∈ F, x < p)
    (up : ∀ x ∈ F, x < q) :
    PosCopy p (insert p F) (ImageCoreCofinalLift.endpoint p q) := by
  have max (x) (i : x ∈ insert p F) : x ≤ p :=
    (Finset.mem_insert.mp i).elim Eq.le fun t => (low _ t).le
  refine ⟨?_,fun _ _ h => endpoint_fix h,?_⟩
  · intro x i y j h
    have l := h.trans_le (max _ j)
    rw [endpoint_fix l]
    rcases (max _ j).lt_or_eq with b|rfl
    · rwa [endpoint_fix b]
    rw [endpoint_eq]
    exact up _ ((Finset.mem_insert.mp i).resolve_left l.ne)
  intro zs l sub t
  obtain ⟨z,last⟩ := top_exists t
  rcases (max _ (sub _ (List.mem_of_getLast? last))).lt_or_eq with h|rfl
  · rwa [List.map_congr_left (f:=ImageCoreCofinalLift.endpoint p q) (g:=id) (fun _ i => endpoint_fix ((all_le t last _ i).trans_lt h)),
      List.map_id]
  have ne : zs ≠ [] := by intro h; simp [h] at last
  have eq : zs.dropLast ++ [z] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  have t' : Fact (zs.dropLast ++ [z]) l := by rwa [eq]
  have pre (x) (i : x ∈ zs.dropLast) : x ∈ F :=
    (Finset.mem_insert.mp (sub _ (List.mem_of_mem_dropLast i))).resolve_left
      (before_last t' _ i).ne
  rw [←eq,List.map_append,List.map_singleton,endpoint_eq,
    List.map_congr_left (f:=ImageCoreCofinalLift.endpoint z q) (g:=id) (fun _ i => endpoint_fix (before_last t' _ i)),List.map_id]
  exact (v _ _ ⟨pre,t'⟩).2

theorem endpoint_copy (eq : TerminalType F p = TerminalType F q)
    (low : ∀ x ∈ F, x < p) (up : ∀ x ∈ F, x < q) :
    Copy p (insert p F) (endpoint p q) := by
  have a : Tests F p q := by unfold Tests; rw [eq]; exact fun _ _ => id
  have b : Tests F q p := by unfold Tests; rw [eq]; exact fun _ _ => id
  have t := a.endpoint low up
  have u := b.endpoint up low
  have sub (x) (i : x ∈ insert p F) :
      endpoint p q x ∈ insert q F ∧ endpoint q p (endpoint p q x) = x := by
    rcases Finset.mem_insert.mp i with rfl|j
    · rw [endpoint_eq,endpoint_eq]; exact ⟨Finset.mem_insert_self _ _,rfl⟩
    rw [endpoint_fix (low _ j),endpoint_fix (up _ j)]
    exact ⟨Finset.mem_insert_of_mem j,rfl⟩
  refine ⟨t.1,t.2.1,fun zs l onF => ⟨t.2.2 _ _ onF,fun v => ?_⟩⟩
  have pre (y) (i : y ∈ zs.map (endpoint p q)) : y ∈ insert q F := by
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
    exact (sub _ (onF _ j)).1
  have k := u.2.2 _ _ pre v
  rwa [List.map_map,List.map_congr_left (f:=endpoint q p ∘ endpoint p q) (g:=id) (fun _ i => (sub _ (onF _ i)).2),List.map_id] at k

def Fresh (p : Ω) (F : Finset Ω) : Prop :=
  (∀ x ∈ F, x < p) ∧ ∀ y < p, (∀ x ∈ F, x < y) → TerminalType F p ≠ TerminalType F y

def FreshPos (p : Ω) (F : Finset Ω) : Prop :=
  (∀ x ∈ F, x < p) ∧ ∀ y < p, (∀ x ∈ F, x < y) → ¬ Tests F p y

theorem FreshPos.fresh (v : FreshPos p F) : Fresh p F :=
  ⟨v.1,fun _ i j e => v.2 _ i j (by unfold Tests; rw [e];exact fun _ _ => id)⟩

theorem Active.lower (v : Active p) (low : ∀ x ∈ F, x < p) :
    ∃ y < p, (∀ x ∈ F, x < y) ∧ Tests F p y := by
  obtain ⟨z,l,r⟩ := v
  have sub : F ⊆ insert p F := Finset.subset_insert _ _
  have i : p ∈ insert p F := Finset.mem_insert_self _ _
  have lim (x) (j : x ∈ insert p F) : x < z :=
    (Finset.mem_insert.mp j).elim (fun t => t.trans_lt l) (fun t => (low _ t).trans l)
  obtain ⟨f,k,u⟩ := r.2 _ lim
  exact ⟨_,u _ i,fun _ j => (k.2.1 _ (sub j) (low _ j)).symm.trans_lt
    (k.1 _ (sub j) _ i (low _ j)),
    fun _ _ t => ⟨t.1,positive_type low k sub i _ _ t.1 t.2⟩⟩

theorem FreshPos.inactive (t : FreshPos p F) : ¬Active p := by
  intro h
  obtain ⟨_,i,j,k⟩ := h.lower t.1
  exact t.2 _ i j k

theorem inactive_iff (reg : Reg Ω) : ¬Active p ↔ ∃ F, FreshPos p F := by
  refine ⟨fun no => ?_,fun ⟨_,h⟩ => h.inactive⟩
  by_contra k
  apply no
  have step := cov_step reg p
  refine ⟨_,step.1,step.1.le,?_⟩
  intro G lim
  let F := G.erase p
  have low (x) (i : x ∈ F) : x < p := by
    obtain ⟨j,t⟩ := Finset.mem_erase.mp i
    exact lt_of_le_of_ne (le_of_not_gt fun h => step.2 h (lim _ t)) j
  have yes : ∃ y < p, (∀ x ∈ F, x < y) ∧ Tests F p y := by
    by_contra! h
    exact k ⟨_,low,h⟩
  obtain ⟨y,b,u,v⟩ := yes
  have sub : G ⊆ insert p F := by
    intro x i
    by_cases e : x = p
    exacts [Finset.mem_insert.mpr (.inl e),Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,i⟩)]
  refine ⟨_,posCopy_mono_subset (v.endpoint low u) sub,?_⟩
  intro x i
  rcases Finset.mem_insert.mp (sub i) with rfl|j
  · rwa [endpoint_eq]
  rw [endpoint_fix (low _ j)]
  exact low _ j

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.endpoint_copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Active.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.inactive_iff

