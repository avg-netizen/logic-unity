import LogicUnity.CrossRepo.ImageCoreCofinalLiftSliceGuards

/-!
# Width bounds at the first missing signed diagram

A width n predecessor supplies a signed downward copy through the
first n successors when every earlier tested label lies below the
predecessor. Hence a first missing endpoint n steps above a base
forces a global cap n at that base. At the endpoint itself the
incoming pins are bounded.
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

variable {reg : Reg Ω} {I : Set Ω}

theorem Width.down (w : Width reg n a b) (top : ∀ x ∈ G, x ≤ run reg b n)
    (cut : ∀ x ∈ G, x < b → x < a) :
    ∃ f, Copy a G f ∧ (∀ x ∈ G, f x ≤ run reg a n) ∧
      ∀ x ∈ G, x < a ∨ a ≤ f x := by
  obtain ⟨g,t⟩ := translate_exists reg w.lt
  have lim (x) (j : x ∈ G) := (top _ j).trans_lt (run_cov reg _ _).1
  obtain ⟨f,k,_,back⟩ := w.pull t lim
  have out (x) (j : x ∈ G) :
      f x ≤ run reg a n ∧ g (f x) = x ∧ (x < a ∨ a ≤ f x) := by
    rcases lt_or_ge x b with e|e
    · have h := cut _ j e
      rw [k.2.1 _ j h,t.fix _ h]
      exact ⟨h.le.trans (run_ge reg _ _),rfl,.inl h⟩
    obtain ⟨m,u,q⟩ := run_member e (top _ j)
    have l := ((run_strict reg a).monotone u).trans_lt (run_cov reg _ _).1
    have m' := (t.move m).trans q
    have r := back _ l (m'.symm ▸ j)
    rw [m'] at r
    rw [r]
    exact ⟨(run_strict reg _).monotone u,m',.inr (run_ge reg _ _)⟩
  have v := w.copy t (F:=G.image f) (by
    intro x i
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (out _ j).1)
  refine ⟨f,⟨k.1,k.2.1,fun xs l m => ⟨k.2.2 _ _ m,?_⟩⟩,fun _ j => (out _ j).1,
    fun _ j => (out _ j).2.2⟩
  intro h
  have sub (x) (j : x ∈ xs.map f) : x ∈ G.image f := by
    obtain ⟨_,i,rfl⟩ := List.mem_map.mp j
    exact Finset.mem_image_of_mem _ (m _ i)
  have u := (v.2.2 _ _ sub).mp h
  rwa [List.map_map,List.map_congr_left (f:=g ∘ f) (g:=id)
    (fun _ j => (out _ (m _ j)).2.1),List.map_id] at u

theorem FirstGap.bounded (v : FirstGap d a I (run reg x n)) (dx : d < x) (ax : a < x) :
    ¬Accum x (fun r => Width reg n r x) := by
  intro u
  obtain ⟨G,s,no⟩ := v.1
  let L := insert d (insert a (G.filter (· < x)))
  have low (y) (j : y ∈ L) : y < x :=
    (Finset.mem_insert.mp j).elim (fun e => e.trans_lt dx) fun w =>
      (Finset.mem_insert.mp w).elim (fun e => e.trans_lt ax) fun i => (Finset.mem_filter.mp i).2
  obtain ⟨r,l,h,w⟩ := u _ low
  have dr := h d (by simp [L])
  have ar := h a (by simp [L])
  have cut (y) (i : y ∈ G) (e : y < x) : y < r := h y (by simp [L,i,e])
  obtain ⟨f,k,t,b⟩ := w.down (fun _ i => (s _ i).2) cut
  apply v.2 _ (run_lt reg l n)
  apply Gap.after_copy _ no (copy_param k ar.le)
  intro y i
  refine ⟨?_,t _ i⟩
  rcases b _ i with m|m
  · exact (s _ i).1.trans_eq (k.2.1 _ i m).symm
  exact dr.le.trans m

theorem FirstGap.cap (v : FirstGap d a I (run reg x n)) (dx : d < x) (ax : a < x) :
    Cap reg n x := fun _ w => v.bounded dx ax w.incoming

theorem FirstGap.sparse (reg : Reg Ω) (v : FirstGap d a I p) (dp : d < p) (ap : a < p) :
    Sparse p := by
  by_contra h
  apply FirstGap.bounded (reg:=reg) (n:=0) (x:=p) v dp ap
  intro L t
  obtain ⟨r,k,u,w⟩ := not_sparse_iff.mp h L t
  exact ⟨_,k,u,(pin_iff_width reg).mp w⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.down
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstGap.bounded
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstGap.cap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstGap.sparse

