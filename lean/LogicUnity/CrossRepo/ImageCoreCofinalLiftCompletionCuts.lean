import LogicUnity.CrossRepo.ImageCoreCofinalLiftMatrices


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# Finite roofs of completion rows force abutting intervals

Every request between the last low entry and the pivot needs equally
many replies between the last upper entry and the roof. At a finite
roof the offsets of these two entries agree. The remaining spaces
must agree too, since the width already gives the opposite inequality.
For stride two the first intermediate reply would have a finite
pointer row, hence there can be no request at all.
-/

variable {reg : Reg Ω} {ys us : List Ω}

theorem room_lower (reg : Reg Ω) (pw : ys.Pairwise (· < ·))
    (low : ∀ y ∈ ys, x < y) (up : ∀ y ∈ ys, y < z) (xz : x < z) :
    run reg x ys.length < z := by
  induction ys generalizing x with
  | nil => exact xz
  | cons y ys ih =>
    obtain ⟨i,t⟩ := List.pairwise_cons.mp pw
    have xy := low _ List.mem_cons_self
    have u := le_of_not_gt fun l => (cov_step reg x).2 xy l
    have h := ih t i (fun _ j => up _ (List.mem_cons_of_mem _ j)) (up _ List.mem_cons_self)
    rw [List.length_cons,run,Function.iterate_succ_apply]
    exact (run_mono reg u _).trans_lt h

theorem room_request (reg : Reg Ω) (s : ShapedFacts.Shape zs l)
    (v : 0 < n) (u : run reg (zs[l-1]'(by have := s.2; omega)) n <
      zs[l]'(s.2.2)) :
    ∃ us, ReqAt zs l us ∧ us.length = n := by
  have pos := s.2.1
  have len := s.2.2
  let x := zs[l-1]'(by omega)
  let f (i) := run reg x (i+1)
  have m : StrictMono f := fun _ _ t => run_strict reg x (Nat.succ_lt_succ t)
  have eq : ((List.range n).map f).length = n := by simp
  refine ⟨_,⟨List.length_pos_iff.mp (eq.symm ▸ v),?_,?_⟩,eq⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun t => m t)
  intro y i
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp i
  have ju := List.mem_range.mp k
  have upper := ((run_strict reg _).monotone (Nat.succ_le_of_lt ju)).trans_lt u
  have lower : x < f j := run_strict reg x (show 0 < j+1 by omega)
  constructor
  · intro z j
    obtain ⟨r,h,rfl⟩ := List.mem_iff_getElem.mp j
    rw [List.getElem_take]
    simp at h
    rcases lt_or_eq_of_le (show r ≤ l-1 by omega) with e|e
    · exact (List.pairwise_iff_getElem.mp s.1 _ _ _ _ e).trans lower
    subst r; exact lower
  intro z j
  obtain ⟨r,h,rfl⟩ := List.mem_iff_getElem.mp j
  rw [List.getElem_drop]
  rcases Nat.eq_zero_or_pos r with e|e
  · subst r; exact upper
  exact upper.trans (List.pairwise_iff_getElem.mp s.1 _ _ _ _ (by omega))

theorem room_response (reg : Reg Ω) (s : Suitable zs l) (last : zs.getLast? = some c)
    (h : Fact zs l) (u : ReqAt zs l us) :
    run reg (zs[2*l-1]'(by have := s.1; have := s.2; omega)) us.length < c := by
  obtain ⟨ys,v,_⟩ := (fact_unfold last h).2 s us u
  have len := s.1
  have pos := s.2
  have j : zs[2*l-1]'(by omega) ∈ zs.dropLast := by
    have i := List.getElem_mem (l:=zs.dropLast) (n:=2*l-1) (by simp;omega)
    simpa using i
  have i : c ∈ zs.drop (2*l) := by
    apply List.mem_of_getLast?
    rw [List.getLast?_drop,if_neg (by omega),last]
  have ne : zs ≠ [] := by intro e; simp [e] at last
  have eq : zs.dropLast ++ [c] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  rw [← v.1]
  exact room_lower reg v.2.1 (fun _ t => (v.2.2.1 _ t).1 _ j)
    (fun _ t => (v.2.2.1 _ t).2 _ i)
    (before_last (xs:=zs.dropLast) (l:=l) (by rwa [eq]) _ j)

theorem finite_completion_adjacent (h : Fact zs l) (s : Suitable zs l)
    (last : zs.getLast? = some (run reg (zs[l]'(by have := s.1; omega)) (n+1))) :
    run reg (zs[0]'(by have := s.1; omega)) (n+1) =
      zs[l]'(by have := s.1; omega) := by
  have len := s.1
  have pos := s.2
  have w := width_iff.mpr (pivot_triple h (by omega) last)
  have i (j : ℕ) (u : j < 2*l) : zs.dropLast[j]? = some (zs[j]'(by omega)) := by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  have t : zs.dropLast[l-1+l]? = some (zs[2*l-1]'(by omega)) := by
    rw [show l-1+l = 2*l-1 by omega]
    exact i _ (by omega)
  obtain ⟨j,u,e,k⟩ := aligned h last (by omega) rfl _ _ _ (i (l-1) (by omega)) t
  refine (le_of_not_gt fun r => (run_cov reg _ _).2 w.gap r).antisymm ?_
  by_contra! lt
  let m := n+1-j
  have plus : m+j = n+1 := by unfold m; omega
  have sum (a : Ω) : run reg (run reg a j) m = run reg a (n+1) := by
    rw [← plus,run,run,run,Function.iterate_add_apply]
  have q : run reg (zs[l-1]'(by omega)) m < zs[l]'(by omega) := by
    rw [e,sum]; exact lt
  obtain ⟨us,req,eq⟩ := room_request reg (fact_shape h) (by unfold m;omega) q
  have l := room_response reg s last h req
  rw [k,eq,sum] at l
  exact lt_irrefl _ l

theorem finite_completion_low (h : Fact zs l) (s : Suitable zs l)
    (last : zs.getLast? = some c) (e : c ≤ run reg b n)
    (u : zs[0]'(by have := s.1; omega) < b) (t : ∀ y, ¬ y ⋖ b) :
    zs[l]'(by have := s.1; omega) < b := by
  by_contra! j
  have len := s.1
  have pos := s.2
  obtain ⟨i,_,q⟩ := run_index (pivot_order h (by omega) last).2
    (e.trans (run_mono reg j _))
  rw [← q] at last
  exact ((finite_completion_adjacent h s last).symm.trans_lt (run_below reg u t _)).not_ge j

theorem finite_two_adjacent (h : Fact [a,x,b,y,z] 2) (e : z ≤ run reg b n) : x ⋖ b := by
  have pw := (fact_shape h).1
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at pw
  have ax := pw.1.1
  have xb := pw.2.1.1
  have by' := pw.2.2.1.1
  have yz := pw.2.2.2.1
  have s : Suitable [a,x,b,y,z] 2 := by simp [Suitable]
  refine ⟨xb,?_⟩
  intro u xu ub
  have req : ReqAt [a,x,b,y,z] 2 [u] := by
    simp [ReqAt,xu,ax.trans xu,ub,ub.trans by',(ub.trans by').trans yz]
  obtain ⟨ys,v,_⟩ := (fact_unfold (c:=z) rfl h).2 s _ req
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp v.1
  have pz : p < z := (v.2.2.1 p (by simp)).2 z (by simp)
  have row : Fact [a,x,u,b,y,p] 3 := (v.2.2.2 0 (by simp)).1
  exact no_finite_pointer row (c:=p) rfl rfl (pz.le.trans e)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.room_response
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_completion_adjacent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_completion_low
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_two_adjacent
