import LogicUnity.CrossRepo.ImageCoreCofinalLiftThresholds

/-!
# Transferring a signed separation across a threshold

In the part of a stopped component that it reaches, a low head can
have only its last entry high, and all such last entries give the
same sign. Pulling back a split sends this local property to one
holding at all heights in the original order.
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


open ImageCoreSignedRestart
variable {reg : Reg Ω}
local notation "S" => stageOneI reg

structure Separates (a : Ω) (B : Set Ω) : Prop where
  below : ∀ {zs l}, (∀ x ∈ zs, x ∈ B) → Fact zs l → l + 2 ≤ zs.length →
    (∃ x ∈ zs, x < a) → ∀ x ∈ zs.dropLast, x < a
  terminal : ∀ {xs l}, (∀ x ∈ xs, x < a) → ∀ {y z}, a ≤ y → y ∈ B → a ≤ z → z ∈ B →
    (Fact (xs ++ [y]) l ↔ Fact (xs ++ [z]) l)

theorem Separates.restrict (v : Separates a Set.univ) (B : Set Ω) : Separates a B :=
  ⟨fun _ => v.below (fun _ _ => trivial),
    fun h _ _ x _ y _ => v.terminal h x trivial y trivial⟩

theorem separates_reached (s : Stopped a) (t : Reach a b) : Separates a (Set.Iic b) := by
  refine ⟨fun _ h n v => Stopped.below s h n v,?_⟩
  intro xs l low y z ay yb az zb
  have k : TerminalType xs.toFinset y = TerminalType xs.toFinset z :=
    (low_type s (fun _ i => low _ (List.mem_toFinset.mp i)) t ay yb).trans
      (low_type s (fun _ i => low _ (List.mem_toFinset.mp i)) t az zb).symm
  have v (w) : Fact (xs ++ [w]) l ↔ TerminalType xs.toFinset w xs l :=
    ⟨fun h => ⟨fun _ i => List.mem_toFinset.mpr i,h⟩,fun h => h.2⟩
  rw [v y,v z,k]

theorem Split.separates (t : Split reg a d) (s : Separates a (Set.Iic S)) :
    Separates d Set.univ := by
  constructor
  · rintro zs l _ u n ⟨x,i,e⟩ y j
    obtain ⟨f,k,m,v⟩ := t zs.toFinset
    have sub (w) (b : w ∈ zs) := List.mem_toFinset.mpr b
    have lim (w) (b : w ∈ zs.map f) : w ∈ Set.Iic S := by
      obtain ⟨z,u,rfl⟩ := List.mem_map.mp b
      exact (m _ (sub _ u)).le
    apply (v _ (sub _ (List.mem_of_mem_dropLast j))).mpr
    exact s.below lim ((k.2.2 _ _ sub).mp u) (by simpa using n)
      ⟨_,List.mem_map_of_mem i,(v _ (sub _ i)).mp e⟩ _
      (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)
  intro xs l low y z e _ b _
  let F := insert y (insert z xs.toFinset)
  obtain ⟨f,k,m,v⟩ := t F
  have iy : y ∈ F := by simp [F]
  have iz : z ∈ F := by simp [F]
  have sub (x) (i : x ∈ xs) : x ∈ F := by simp [F,i]
  have h (w) (i : w ∈ F) : Fact (xs ++ [w]) l ↔ Fact (xs.map f ++ [f w]) l := by
    simpa only [List.map_append,List.map_singleton] using k.2.2 (xs ++ [w]) l
      (fun _ j => (List.mem_append.mp j).elim (sub _)
        (fun e => (List.mem_singleton.mp e).symm ▸ i))
  rw [h y iy,h z iz]
  refine s.terminal ?_ (le_of_not_gt (fun u => e.not_gt ((v _ iy).mpr u))) (m _ iy).le
    (le_of_not_gt (fun u => b.not_gt ((v _ iz).mpr u))) (m _ iz).le
  intro x i
  obtain ⟨w,j,rfl⟩ := List.mem_map.mp i
  exact (v _ (sub _ j)).mp (low _ j)

theorem Separates.mixed (s : Separates a Set.univ)
    (low : ∀ x ∈ F, x < a) (high : ∀ x ∈ H, a ≤ x) (up : ∀ x ∈ H, a ≤ f x) :
    MixedFactPreserved a f F H := by
  let g (x) := if x < a then x else f x
  have left {x} (w : x < a) : g x = x := if_pos w
  have right {x} (i : x ∈ F ∪ H) (w : a ≤ x) : a ≤ g x := by
    have ih := (Finset.mem_union.mp i).resolve_left (fun j => w.not_gt (low _ j))
    exact (up _ ih).trans_eq (if_neg (high _ ih).not_gt).symm
  intro zs l sub _ n lo hi
  change Fact zs l ↔ Fact (zs.map g) l
  obtain ⟨x,i,xl⟩ := lo
  by_cases all : ∀ y ∈ zs.dropLast, y < a
  · have ne : zs ≠ [] := by intro e; simp [e] at n
    have bound : a ≤ zs.getLast ne := by
      obtain ⟨y,j,t⟩ := hi
      rw [← List.dropLast_append_getLast ne] at j
      rcases List.mem_append.mp j with k|k
      · exact (t.not_gt (all _ k)).elim
      exact t.trans_eq (List.mem_singleton.mp k)
    have eq : zs.dropLast.map g = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun _ i => left (all _ i))).trans (List.map_id _)
    have h := s.terminal (l:=l) all bound trivial
      (right (sub _ (List.getLast_mem ne)) bound) trivial
    rw [List.dropLast_append_getLast ne] at h
    refine h.trans ?_
    conv_rhs => rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  push Not at all
  obtain ⟨y,j,t⟩ := all
  have lt : g x < a := (left xl).trans_lt xl
  exact iff_of_false
    (fun h => t.not_gt (s.below (fun _ _ => trivial) h n ⟨_,i,xl⟩ _ j))
    (fun h => (right (sub _ (List.mem_of_mem_dropLast j)) t).not_gt
      (s.below (fun _ _ => trivial) h (by simpa using n) ⟨_,List.mem_map_of_mem i,lt⟩ _
        (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.separates_reached
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Split.separates
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.mixed
