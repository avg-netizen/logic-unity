import LogicUnity.CrossRepo.ImageCoreCofinalCompletion

/-!
# The exact obstruction to closing a terminal sign from below

On a positive core, failure of closure requires one fixed request
whose successful answers eventually leave every finite pool of points.
At the least positive core they must do this in a bounded interval.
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


omit [WellFoundedLT Ω] in
theorem finite_tail {ι : Type*} (T : Finset ι) (v : p < d) (A : ι → Ω → Prop)
    (h : ∀ i ∈ T, ∃ b < d, ∀ y, b < y → y < d → A i y) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d → ∀ i ∈ T, A i y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨_,v,le_rfl,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨b,t,k⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨q,w,u,g⟩ := ih (fun _ m => h _ (Finset.mem_insert_of_mem m))
    refine ⟨max q b,max_lt w t,u.trans (le_max_left ..),?_⟩
    intro y z e j m
    rcases Finset.mem_insert.mp m with rfl|r
    · exact k y ((le_max_right ..).trans_lt z) e
    exact g _ ((le_max_left ..).trans_lt z) e _ r

omit [WellFoundedLT Ω] in
theorem sorted_test (t : ys.Pairwise (· < ·)) (v : ∀ y ∈ ys, y ∈ F) :
    ys ∈ (F.sort (· ≤ ·)).sublists.toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_sublists.mpr
  exact List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (t.imp ne_of_lt) fun _ h => (Finset.mem_sort _).mpr (v _ h))
    t F.sortedLT_sort.pairwise

theorem Recurs.above (h : Recurs d xs l) (b : p < d) :
    ∃ y < d, p < y ∧ Fact (xs ++ [y]) l := by
  obtain ⟨y,v,w,e⟩ := h {p} (by simpa)
  exact ⟨y,v,w _ (Finset.mem_singleton_self _),e⟩

theorem absent (v : p < d) (h : ¬ Recurs d xs l) :
    ∃ b < d, ∀ y, b < y → y < d → ¬Fact (xs ++ [y]) l := by
  unfold Recurs at h
  push Not at h
  obtain ⟨F,s,u⟩ := h
  have m : (insert p F).Nonempty := ⟨p,Finset.mem_insert_self _ _⟩
  have t : ∀ y ∈ insert p F, y < d := by
    intro y i
    exact (Finset.mem_insert.mp i).elim (fun e => e.trans_lt v) (s _)
  exact ⟨_,t _ (Finset.max'_mem _ m),fun _ w e => u _ e
    (fun x j => (Finset.le_max' _ x (Finset.mem_insert_of_mem j)).trans_lt w)⟩

def Reply (z : Ω) (xs : List Ω) (l : ℕ) (us ys : List Ω) :=
  Answer (BelowR Fact z) (xs ++ [z]) l us ys ∧
    Fact (expand xs us ys l ++ [z]) (l + us.length)

def Escapes (d : Ω) (xs : List Ω) (l : ℕ) (us : List Ω) :=
  ∀ F : Finset Ω, ∃ b < d, ∀ y, b < y → y < d → ∀ ys, Reply y xs l us ys → ∃ z ∈ ys, z ∉ F

theorem escaping (v : p < d) (n : xs.length = 2*l) (h : ¬ ∃ ys,
    Answer (BelowR Fact d) (xs ++ [d]) l us ys ∧ Recurs d (expand xs us ys l) (l+us.length)) :
    Escapes d xs l us := by
  classical
  intro F
  let T := (F.sort (· ≤ ·)).sublists.toFinset
  have k (ys : List Ω) : ∃ b < d, ∀ y, b < y → y < d → ¬Reply y xs l us ys := by
    by_cases a : Answer (BelowR Fact d) (xs ++ [d]) l us ys
    · obtain ⟨b,u,t⟩ := absent (xs:=expand xs us ys l) (l:=l+us.length) v
        (fun r => h ⟨_,a,r⟩)
      exact ⟨_,u,fun _ w e s => t _ w e s.2⟩
    exact ⟨_,v,fun _ _ t s => a (answer_smaller n s.1
      (fun _ i => (before_last s.2 _ i).trans t))⟩
  obtain ⟨b,t,_,g⟩ := finite_tail T v (fun ys y => ¬Reply y xs l us ys) (fun _ _ => k _)
  refine ⟨b,t,?_⟩
  intro y r a ys e
  by_contra! f
  exact g y r a ys (sorted_test e.1.2.1 f) e

theorem Escapes.unstable (h : Escapes d xs l us) (n : xs.length = 2*l)
    (a : Answer (BelowR Fact d) (xs ++ [d]) l us ys) :
    ¬Recurs d (expand xs us ys l) (l+us.length) := by
  intro r
  obtain ⟨b,t,g⟩ := h ys.toFinset
  obtain ⟨y,w,v,e⟩ := r.above t
  obtain ⟨z,i,j⟩ := g _ v w ys ⟨answer_smaller n a (before_last e),e⟩
  exact j (List.mem_toFinset.mpr i)

def EscapeAt (d p : Ω) := ∃ (xs : List Ω) (l : ℕ) (us : List Ω), xs.head? = some p ∧
  Recurs d xs l ∧ Suitable (xs ++ [d]) l ∧ ReqAt (xs ++ [d]) l us ∧ Escapes d xs l us

theorem escape_iff (v : PosCoreI d) (u : p < d) : EscapeAt d p ↔ ¬ClosedHead d p := by
  rw [closed_iff_stable v]
  constructor
  · rintro ⟨xs,l,us,e,r,s,t,k⟩ h
    obtain ⟨ys,y,w⟩ := h xs l e r s us t
    exact k.unstable (by simpa using s.1) y w
  intro h
  unfold StableAnswers at h
  push Not at h
  obtain ⟨xs,l,e,r,s,us,t,k⟩ := h
  exact ⟨xs,l,us,e,r,s,t,escaping u (by simpa using s.1) (by
    rintro ⟨ys,y,w⟩
    exact k ys y w)⟩


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.finite_tail
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.sorted_test
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Recurs.above
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.absent
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.escaping
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Escapes.unstable
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.escape_iff
