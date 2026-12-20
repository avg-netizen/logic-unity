import LogicUnity.CrossRepo.ImageCoreCofinalLiftStageRoot

/-!
# Adding the parameters of one stopped component

Once the parameters before a stopped component are fixed, the
component boundary can be enforced by a finite positive test. The
only new tests required to freeze the entire component are changes
of sign at a terminal point outside it with every proper point in
that one component.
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


open ImageCoreSignedRestart ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg
local notation "B" => reachBound reg

def Flip (a d : Ω) : Prop :=
  ∃ (xs : List Ω) (l : ℕ) (y z : Ω), (∀ x ∈ xs, a ≤ x ∧ x < d) ∧ d ≤ y ∧ d ≤ z ∧
    Fact (xs ++ [y]) l ∧ ¬Fact (xs ++ [z]) l

theorem no_flip_eq (v : ¬Flip a d) (s : Stopped a)
    (k : Copy a H f) (sub : ∀ x ∈ xs, x ∈ H) (iy : y ∈ H)
    (low : ∀ x ∈ xs, x < d) (u : d ≤ y) (w : d ≤ f y)
    (n : l+2 ≤ (xs ++ [y]).length) :
    Fact (xs ++ [y]) l ↔ Fact (xs ++ [f y]) l := by
  by_cases small : ∀ x ∈ xs, x < a
  · have h := k.2.2 (xs ++ [y]) l (fun _ i =>
      (List.mem_append.mp i).elim (sub _) (fun j => (List.mem_singleton.mp j).symm ▸ iy))
    have e : xs.map f = xs :=
      (List.map_congr_left (g:=id) (fun _ i => k.2.1 _ (sub _ i) (small _ i))).trans
        (List.map_id _)
    rwa [List.map_append,e,List.map_singleton] at h
  by_cases large : ∀ x ∈ xs, a ≤ x
  · have m (x) (i : x ∈ xs) := And.intro (large _ i) (low _ i)
    exact ⟨fun h => of_not_not (fun j => v ⟨xs,l,_,_,m,u,w,h,j⟩),
      fun h => of_not_not (fun j => v ⟨xs,l,_,_,m,w,u,h,j⟩)⟩
  push Not at large
  obtain ⟨x,i,t⟩ := large
  have impossible (z) (h : Fact (xs ++ [z]) l) : False := by
    have j := Stopped.below s h (by simpa using n) ⟨x,List.mem_append_left _ i,t⟩
    rw [List.dropLast_concat] at j
    exact small j
  exact iff_of_false (impossible _) (impossible _)

theorem no_flip_mixed (v : ¬Flip a d) (s : Stopped a) (t : Stopped d)
    (k : Copy a H f) (part : F ∪ G = H) (low : ∀ x ∈ F, x < d)
    (up : ∀ x ∈ G, d ≤ f x) :
    MixedFactPreserved d f F G := by
  let g (x) := if x < d then x else f x
  have left {x} (w : x < d) : g x = x := if_pos w
  have right {x} (i : x ∈ F ∪ G) (w : d ≤ x) : d ≤ f x :=
    up _ ((Finset.mem_union.mp i).resolve_left (fun j => w.not_gt (low _ j)))
  intro zs l sub _ n lo hi
  change Fact zs l ↔ Fact (zs.map g) l
  obtain ⟨x,i,xl⟩ := lo
  by_cases all : ∀ y ∈ zs.dropLast, y < d
  · have ne : zs ≠ [] := by intro e; simp [e] at n
    have bound : d ≤ zs.getLast ne := by
      obtain ⟨y,j,r⟩ := hi
      rw [← List.dropLast_append_getLast ne] at j
      rcases List.mem_append.mp j with m|m
      · exact (r.not_gt (all _ m)).elim
      exact r.trans_eq (List.mem_singleton.mp m)
    have eq : zs.dropLast.map g = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun _ i => left (all _ i))).trans (List.map_id _)
    have y := sub _ (List.getLast_mem ne)
    have h := no_flip_eq (l:=l) v s k
      (fun _ p => part ▸ sub _ (List.mem_of_mem_dropLast p))
      (part ▸ y) all bound (right y bound) (by rwa [List.dropLast_append_getLast ne])
    rw [List.dropLast_append_getLast ne] at h
    refine h.trans ?_
    conv_rhs => rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton,
      show g (zs.getLast ne) = _ from if_neg bound.not_gt]
  push Not at all
  obtain ⟨y,j,u⟩ := all
  have lt : g x < d := (left xl).trans_lt xl
  have ge : d ≤ g y := (right (sub _ (List.mem_of_mem_dropLast j)) u).trans_eq
    (if_neg u.not_gt).symm
  exact iff_of_false
    (fun h => u.not_gt (Stopped.below t h n ⟨_,i,xl⟩ _ j))
    (fun h => ge.not_gt (Stopped.below t h (by simpa using n) ⟨_,List.mem_map_of_mem i,lt⟩ _
        (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)))

theorem block_restart (s : Stopped a) (ad : a < D) (k : Covers a b)
    (le : B a ≤ b) (v : ¬Flip a (B a)) : Covers (B a) b := by
  intro H
  obtain ⟨W,w⟩ := exists_wall ad
  obtain ⟨f,t,m⟩ := k (H ∪ W)
  let F := H.filter (· < B a)
  let G := H.filter (B a ≤ ·)
  have r := stopped_reachBound_of_stopped reg ad s
  have boundary := reachMax_covBy_reachBound reg ad
  have sh : H ⊆ H ∪ W := Finset.subset_union_left
  have low (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have high (x) (i : x ∈ G) := (Finset.mem_filter.mp i).2
  have sg : G ⊆ H := Finset.filter_subset _ _
  have up (x) (i : x ∈ G) : B a ≤ f x :=
    le_of_not_gt (fun j => boundary.2 (w.prevent (posCopy_of_copy t)
      Finset.subset_union_right (sh (sg i)) (boundary.1.trans_le (high _ i))) j)
  have eq : F ∪ G = H := by ext x; simp [F,G,← and_or_left,lt_or_ge x (B a)]
  have h := copy_splice_of_mixedFactPreserved low high
    (copy_mono_subset t (sg.trans sh))
    (fun _ i _ j => (low _ i).trans_le (up _ j))
    (no_flip_mixed v s r (copy_mono_subset t sh) eq low up)
  rw [eq] at h
  refine ⟨_,h,?_⟩
  intro x i
  split
  · exact lt_of_lt_of_le (by assumption) le
  exact m _ (sh i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_flip_mixed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.block_restart
