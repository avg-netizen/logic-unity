import LogicUnity.CrossRepo.ImageCoreLocalCopy
import LogicUnity.CrossRepo.ImageCoreLiftAndInvariance

/-!
# Changing the last element of a completion list

The intermediate lists do not contain the terminal point. The
new final list has the same prefix at either terminal point.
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


def expand (xs us ys : List Ω) (l : ℕ) :=
  xs.take l ++ us ++ xs.drop l ++ ys

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem final_eq (n : xs.length = 2*l) :
    fList (xs ++ [c]) us ys l = expand xs us ys l ++ [c] := by
  have d : (xs ++ [c]).drop (2*l) = [c] := by rw [← n];simp
  unfold fList expand
  rw [d,List.take_append_of_le_length (by omega),List.drop_append_of_le_length (by omega),
    List.dropLast_concat]

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem expand_head (u : 0 < l) (h : xs.head? = some p) :
    (expand xs us ys l).head? = some p := by
  unfold expand
  rw [List.append_assoc,List.append_assoc,List.head?_append,List.head?_take,if_neg u.ne',h]
  rfl

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem expand_len (n : xs.length = 2*l) (h : ys.length = us.length) :
    (expand xs us ys l).length = 2*(l+us.length) := by
  simp [expand,n,h]
  omega

omit [WellFoundedLT Ω] in
theorem req_change (n : xs.length = 2*l) (v : 0 < l) (b : ∀ y ∈ xs, y < c)
    (h : ReqAt (xs ++ [d]) l us) :
    ReqAt (xs ++ [c]) l us := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x u
  obtain ⟨s,t⟩ := h.2.2 _ u
  rw [List.take_append_of_le_length (by omega)] at s ⊢
  rw [List.drop_append_of_le_length (by omega)] at t ⊢
  refine ⟨s,?_⟩
  intro q v
  rcases List.mem_append.mp v with z|z
  · exact t _ (List.mem_append_left _ z)
  rw [List.mem_singleton.mp z]
  have k : xs[l]'(by omega) ∈ xs.drop l := by
    have j := List.getElem_mem (l:=xs.drop l) (n:=0) (by simp [n];omega)
    simpa using j
  exact (t _ (List.mem_append_left _ k)).trans (b _ (List.getElem_mem _))

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem intermediate_eq (n : xs.length = 2*l) :
    kList (xs ++ [c]) us ys l i = xs.take l ++ us.take (i+1) ++ xs.drop l ++ ys.take (i+1) := by
  unfold kList
  rw [List.take_append_of_le_length (by omega),List.drop_append_of_le_length (by omega),
    List.dropLast_concat]

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem intermediate_mem (n : xs.length = 2*l) (h : z ∈ kList (xs ++ [c]) us ys l i) :
    z ∈ expand xs us ys l := by
  rw [intermediate_eq n] at h
  simp only [expand,List.mem_append] at h ⊢
  rcases h with ((u|u)|u)|u
  · exact .inl (.inl (.inl u))
  · exact .inl (.inl (.inr (List.mem_of_mem_take u)))
  · exact .inl (.inr u)
  exact .inr (List.mem_of_mem_take u)

theorem answer_smaller (n : xs.length = 2*l)
    (h : Answer (BelowR Fact c) (xs ++ [c]) l us ys)
    (v : ∀ x ∈ expand xs us ys l, x < d) :
    Answer (BelowR Fact d) (xs ++ [d]) l us ys := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro y s
    have l' := (h.2.2.1 _ s).1
    rw [List.dropLast_concat] at l' ⊢
    refine ⟨l',?_⟩
    intro x t
    rw [← n,List.drop_left,List.mem_singleton] at t
    exact (v _ (List.mem_append_right _ s)).trans_eq t.symm
  intro i z
  refine ⟨?_,fun _ t => v _ (intermediate_mem n (List.mem_of_getLast? t))⟩
  rw [intermediate_eq n,←intermediate_eq (c:=c) n]
  exact (h.2.2.2 _ z).1

omit [WellFoundedLT Ω] in
theorem shape_smaller (h : ShapedFacts.Shape (xs ++ [c]) l) (v : ∀ x ∈ xs, x < d) :
    ShapedFacts.Shape (xs ++ [d]) l := by
  refine ⟨List.pairwise_append.mpr ⟨(List.pairwise_append.mp h.1).1,
    List.pairwise_singleton _ _,?_⟩,h.2.1,by simpa using h.2.2⟩
  exact fun x r _ t => (v x r).trans_eq (List.mem_singleton.mp t).symm

theorem refl_change (ne : xs ≠ []) (v : ∀ x ∈ xs, x < a)
    (u : PosCovers a c) (k : PosCovers a d) (w : Refl (BelowR Fact c) xs c l) :
    Refl (BelowR Fact d) xs d l :=
  Local.refl v ne (le_of_posCovers u) (.of_covers u) (.of_covers k) w

theorem Local.basic (h : Basic (BelowR Fact c) c (xs ++ [c]) l)
    (v : ∀ x ∈ xs, x < a) (d' : a ≤ d) (b : a ≤ c) (uc : Local a c d) (k : Local a d c) :
    Basic (BelowR Fact d) d (xs ++ [d]) l := by
  obtain ⟨s,u,r⟩ := h
  have ne : xs ≠ [] := by
    rintro e
    have := s.2.1
    have z := s.2.2
    simp [e] at z
    omega
  refine ⟨shape_smaller s (fun x y => (v x y).trans_le d'),?_,?_⟩
  · rw [List.dropLast_concat] at u ⊢
    exact Local.refl v ne b uc k u
  intro t m
  have g : xs.length = 5 := by simp at m;omega
  obtain ⟨z,w⟩ := r t (by simpa using m)
  rw [List.drop_append_of_le_length (by omega)] at z w ⊢
  have q : ∀ y ∈ xs.drop 3, y < a := fun y j => v _ (List.mem_of_mem_drop j)
  refine ⟨shape_smaller z (fun x y => (q x y).trans_le d'),?_⟩
  rw [List.dropLast_concat] at w ⊢
  exact Local.refl q (by intro a;have := congrArg List.length a;simp [g] at this)
    b uc k w

theorem basic_change (h : Basic (BelowR Fact c) c (xs ++ [c]) l)
    (v : ∀ x ∈ xs, x < a) (k : PosCovers a d) (b : PosCovers a c) :
    Basic (BelowR Fact d) d (xs ++ [d]) l :=
  Local.basic h v (le_of_posCovers k) (le_of_posCovers b) (.of_covers b) (.of_covers k)


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.final_eq
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.expand_head
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.expand_len
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.req_change
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.intermediate_eq
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.intermediate_mem
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.answer_smaller
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.shape_smaller
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.refl_change
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.basic
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.basic_change
