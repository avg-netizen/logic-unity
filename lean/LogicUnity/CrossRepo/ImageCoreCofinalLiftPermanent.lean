import LogicUnity.CrossRepo.ImageCoreCofinalLiftMarked

/-!
# Consequences of a split strictly above the positive core

A split restricted to the high language already produces global
separation at its original cut d. If d is above D, some pair
strictly between D and d makes a true triple at every endpoint
from d onwards. Moreover finite diagrams through d occur cofinally
below D with the endpoint sent exactly to D.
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


open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem TailSplit.separates (t : TailSplit reg d) (le : D ≤ d) : Separates d Set.univ := by
  have s := separates_D reg
  have u := botI_lt_leastPosCoreI reg
  constructor
  · intro zs l _ h n m
    by_cases low : ∃ x ∈ zs, x < D
    · exact fun _ i => (s.below (fun _ _ => trivial) h n low _ i).trans_le le
    push Not at low
    obtain ⟨f,k,_,v⟩ := t zs.toFinset (fun _ i => low _ (List.mem_toFinset.mp i)) _ u
    have sub (w) (b : w ∈ zs) := List.mem_toFinset.mpr b
    obtain ⟨x,i,e⟩ := m
    intro y j
    apply (v _ (sub _ (List.mem_of_mem_dropLast j))).mpr
    exact s.below (fun _ _ => trivial) ((k.2.2 _ _ sub).mp h) (by simpa using n)
      ⟨_,List.mem_map_of_mem i,(v _ (sub _ i)).mp e⟩ _
      (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)
  intro xs l low y z e _ b _
  by_cases high : ∀ x ∈ xs, D ≤ x
  · let F := insert y (insert z xs.toFinset)
    have iy : y ∈ F := by simp [F]
    have iz : z ∈ F := by simp [F]
    have sub (x) (i : x ∈ xs) : x ∈ F := by simp [F,i]
    have all (x) (i : x ∈ F) : D ≤ x := by
      rcases Finset.mem_insert.mp i with rfl|j
      · exact le.trans e
      rcases Finset.mem_insert.mp j with rfl|j
      · exact le.trans b
      exact high _ (List.mem_toFinset.mp j)
    obtain ⟨f,k,_,v⟩ := t F all _ u
    have h (w) (i : w ∈ F) : Fact (xs ++ [w]) l ↔ Fact (xs.map f ++ [f w]) l := by
      simpa only [List.map_append,List.map_singleton] using k.2.2 (xs ++ [w]) l
        (fun _ j => (List.mem_append.mp j).elim (sub _)
          (fun e => (List.mem_singleton.mp e).symm ▸ i))
    rw [h y iy,h z iz]
    refine s.terminal ?_ (le_of_not_gt (fun t => e.not_gt ((v _ iy).mpr t))) trivial
      (le_of_not_gt (fun t => b.not_gt ((v _ iz).mpr t))) trivial
    intro x i
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp i
    exact (v _ (sub _ j)).mp (low _ j)
  push Not at high
  obtain ⟨x,i,lx⟩ := high
  have transfer (p q) (a : d ≤ p) (b : d ≤ q) (h : Fact (xs ++ [p]) l) :
      Fact (xs ++ [q]) l := by
    rcases lt_or_ge (xs ++ [p]).length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
        (shape_smaller (fact_shape h) (fun _ i => (low _ i).trans_le b))
    have m := s.below (fun _ _ => trivial) h n ⟨_,List.mem_append_left _ i,lx⟩
    rw [List.dropLast_concat] at m
    exact (s.terminal m (le.trans a) trivial (le.trans b) trivial).mp h
  exact ⟨transfer y z e b,transfer z y b e⟩

theorem TailSplit.anchor (t : TailSplit reg d) (le : D ≤ d)
    (inside : ∀ x ∈ H, D ≤ x ∧ x < d) (v : b < D) :
    ∃ f, Copy O (insert d H) f ∧ f d = D ∧ ∀ x ∈ H, b < f x ∧ f x < D := by
  have hi (x) (i : x ∈ insert d H) : D ≤ x :=
    (Finset.mem_insert.mp i).elim (fun j => j ▸ le) (fun j => (inside _ j).1)
  obtain ⟨g,k,l,m⟩ := t _ hi _ v
  have sub := Finset.subset_insert d H
  have gd : D ≤ g d := le_of_not_gt (fun e =>
    lt_irrefl d ((m _ (Finset.mem_insert_self _ _)).mpr e))
  have low (x) (i : x ∈ H) : g x < D := (m _ (sub i)).mp (inside _ i).2
  have lim (x) (i : x ∈ H.image g) : x < D := by
    obtain ⟨w,j,rfl⟩ := Finset.mem_image.mp i
    exact low _ j
  have p := endpoint_copy (least_type reg lim gd) (fun _ i => (lim _ i).trans_le gd) lim
  have inc (x) (i : x ∈ insert d H) : g x ∈ insert (g d) (H.image g) := by
    rcases Finset.mem_insert.mp i with rfl|j
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j)
  refine ⟨_,k.comp inc (copy_param p (botI_le reg _)),endpoint_eq,?_⟩
  intro x i
  rw [Function.comp_apply,endpoint_fix ((low _ i).trans_le gd)]
  exact ⟨l _ (sub i),low _ i⟩

def Permanent (d x y : Ω) : Prop :=
  y < d ∧ ∀ z, d ≤ z → Fact [x,y,z] 1

theorem Separates.permanent (s : Separates d Set.univ) (e : D < d) :
    ∃ x y, D < x ∧ Permanent d x y := by
  have k := (least_blocks reg).stopped reg
  have m : ∃ x, D ≤ x ∧ ∃ y, Fact [x,y,d] 1 := by
    by_contra! j
    have h := triple_at_next k e (cov_step reg _)
      ⟨e.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩ j
    exact (lt_irrefl d) (s.below (fun _ _ => trivial) h (by simp)
      ⟨D,by simp,e⟩ d (by simp))
  obtain ⟨x,t,y,h⟩ := m
  obtain ⟨xy,yd⟩ := triple_shape h
  have p : Permanent d x y := ⟨yd,fun z u =>
    (s.terminal (xs:=[x,y]) (by simp [xy.trans yd,yd]) le_rfl trivial u trivial).mp h⟩
  refine ⟨x,y,t.lt_of_ne ?_,p⟩
  intro eq
  have w := (sparse_of_stopped k).triple_covBy (eq.symm ▸ p.2 _ (cov_step reg d).1.le)
  exact w.2 yd (cov_step reg d).1

theorem TailSplit.permanent_pairs (t : TailSplit reg d) (e : D < d) (v : b < D) :
    ∃ x y, b < x ∧ Fact [x,y,D] 1 := by
  obtain ⟨x,y,h,j⟩ := (t.separates reg e.le).permanent reg e
  have r := j.2 _ le_rfl
  obtain ⟨xy,yd⟩ := triple_shape r
  have s (w) (i : w ∈ ({x,y} : Finset Ω)) : D ≤ w ∧ w < d := by
    rcases Finset.mem_insert.mp i with rfl|m
    · exact ⟨h.le,xy.trans yd⟩
    rw [Finset.mem_singleton.mp m]
    exact ⟨h.le.trans xy.le,yd⟩
  obtain ⟨f,k,l,m⟩ := t.anchor reg e.le s v
  have a := (k.2.2 [x,y,d] 1 (by simp)).mp r
  exact ⟨f x,f y,(m _ (by simp)).1,by simpa [l] using a⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TailSplit.separates
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TailSplit.anchor
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.permanent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TailSplit.permanent_pairs

