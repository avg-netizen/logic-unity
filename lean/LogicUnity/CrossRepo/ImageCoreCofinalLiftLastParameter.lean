import LogicUnity.CrossRepo.ImageCoreCofinalLiftStrictReach

/-!
# The last point before a stopped cut as a parameter

A predecessor of a stopped cut below the positive core cannot
occur in any proper position of a nontrivial true row. A positive
or signed copy already fixing all lower parameters can therefore
be adjusted to fix it as well, provided it did not move down.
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


open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg

def NoProper (p : Ω) : Prop :=
  ∀ {zs : List Ω} {l : ℕ}, Fact zs l → l+2 ≤ zs.length → p ∉ zs.dropLast

theorem noProper_before_stopped (s : Stopped q) (e : p ⋖ q) (qd : q ≤ D) :
    NoProper p := by
  intro zs l h n j
  have t := Stopped.below s h n ⟨p,List.mem_of_mem_dropLast j,e.1⟩
  have ne : zs ≠ [] := by intro g; simp [g] at n
  have u : zs.dropLast ≠ [] := by
    intro g;have := congrArg List.length g; simp at this;omega
  have hd := List.head?_eq_some_head u
  have a := t _ (List.head_mem u)
  have v : Fact (zs.dropLast ++ [zs.getLast ne]) l := by rwa [List.dropLast_append_getLast]
  have r := proper_strict v (by rw [List.length_dropLast];omega) hd (a.trans_le qd) _ j
  exact s _ a ((reach_reachMax reg (a.trans_le qd)).trim a.le
    (le_of_not_gt (fun l => e.2 r l)))

theorem NoProper.last (k : NoProper p) (h : Fact xs l) (n : l+2 ≤ xs.length)
    (i : p ∈ xs) : ∀ y ∈ xs, y ≤ p := by
  have ne : xs ≠ [] := by intro g; simp [g] at n
  rw [← List.dropLast_append_getLast ne] at i
  have t := List.mem_singleton.mp ((List.mem_append.mp i).resolve_left (k h n))
  have w := (fact_shape h).1
  rw [← List.dropLast_append_getLast ne] at w ⊢
  intro y j
  exact (List.mem_append.mp j).elim
    (fun u => ((List.pairwise_append.mp w).2.2 _ u _ (List.mem_singleton.mpr t)).le)
    (fun u => (List.mem_singleton.mp u).le.trans t.ge)

def restore (p : Ω) (f : Ω → Ω) (x : Ω) := if x ≤ p then x else f x

omit [WellFoundedLT Ω] in
theorem restore_mono (k : ∀ x ∈ H, ∀ y ∈ H, x < y → f x < f y)
    (i : p ∈ H) (up : p ≤ f p) :
    ∀ x ∈ H, ∀ y ∈ H, x < y → restore p f x < restore p f y := by
  intro x a y b t
  unfold restore
  split <;> split
  · exact t
  · next u v => exact u.trans_lt (up.trans_lt (k _ i _ b (lt_of_not_ge v)))
  · next u v => exact (u (t.le.trans v)).elim
  exact k _ a _ b t

theorem NoProper.restore_pos (s : NoProper p) (e : p ⋖ q)
    (k : PosCopy p H f) (i : p ∈ H) (up : p ≤ f p) :
    PosCopy q H (restore p f) := by
  have m := restore_mono k.1 i up
  refine ⟨m,fun _ _ l => if_pos (le_of_not_gt (fun r => e.2 r l)),?_⟩
  intro xs l sub v
  by_cases j : p ∈ xs
  · rcases lt_or_ge xs.length (l+2) with t|t
    · exact (fact_iff_shape_of_len_lt (by simpa using t)).mpr
        ((shape_map_iff_of_strictMonoOn m sub).mp (fact_shape v))
    rw [List.map_congr_left (f:=restore p f) (g:=id) (fun _ a => if_pos (s.last v t j _ a)),List.map_id]
    exact v
  have eq (x) (a : x ∈ xs) : restore p f x = f x := by
    unfold restore
    split
    · next r => exact (k.2.1 _ (sub _ a) (r.lt_of_ne (fun h => j (h ▸ a)))).symm
    rfl
  rw [List.map_congr_left eq]
  exact k.2.2 _ _ sub v

theorem NoProper.restore_signed (s : NoProper p) (e : p ⋖ q)
    (k : Copy p H f) (i : p ∈ H) (up : p ≤ f p) :
    Copy q H (restore p f) := by
  have w := s.restore_pos e (posCopy_of_copy k) i up
  refine ⟨w.1,w.2.1,fun xs l sub => ⟨w.2.2 _ _ sub,?_⟩⟩
  intro v
  by_cases j : p ∈ xs
  · rcases lt_or_ge xs.length (l+2) with t|t
    · exact (fact_iff_shape_of_len_lt t).mpr
        ((shape_map_iff_of_strictMonoOn w.1 sub).mpr (fact_shape v))
    have r : restore p f p = p := if_pos le_rfl
    have a := s.last v (by simpa using t)
      (show p ∈ xs.map (restore p f) from List.mem_map.mpr ⟨p,j,r⟩)
    have fix (x) (b : x ∈ xs) : restore p f x = id x :=
      if_pos (le_of_not_gt fun h =>
        (a _ (List.mem_map_of_mem b)).not_gt (r.symm.trans_lt (w.1 _ i _ (sub _ b) h)))
    rwa [List.map_congr_left fix,List.map_id] at v
  have eq (x) (a : x ∈ xs) : restore p f x = f x := by
    unfold restore
    split
    · next r => exact (k.2.1 _ (sub _ a) (r.lt_of_ne (fun h => j (h ▸ a)))).symm
    rfl
  rw [List.map_congr_left eq] at v
  exact (k.2.2 _ _ sub).mpr v

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.noProper_before_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NoProper.restore_pos
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NoProper.restore_signed
