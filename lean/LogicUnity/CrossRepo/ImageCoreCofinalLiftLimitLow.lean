import LogicUnity.CrossRepo.ImageCoreCofinalLiftOmega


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
# The first limit over a pivot at a completion row

With a roof at the first limit after a pivot, every point strictly
between the last lower entry and that pivot must be a successor.
A request for any limit point in that gap would have to be paired
to a finite successor of the pivot and therefore itself be a successor.
This forces the pivot to be exactly the first limit over the head
whenever the pivot is a limit.
-/

variable {reg : Reg Ω}

theorem offset_below_crest (h : Fact zs l) (last : zs.getLast? = some c)
    (u : m+l+2 ≤ zs.length) (e : 0 < m)
    (v : c ≤ crest reg (zs[l]'(by omega))) :
    ∃ n, zs[m]'(by omega) = run reg (zs[0]'(by omega)) (n+1) := by
  have ne : zs ≠ [] := by intro q; simp [q] at u
  have pw := List.pairwise_iff_getElem.mp (fact_shape h).1
  have lt := pw l (m+l) (by omega) (by omega) (by omega)
  have upper : zs[m+l]'(by omega) < c := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.getLast_eq_getElem ne]
    exact pw _ _ _ _ (by omega)
  obtain ⟨_,k⟩ := before_crest (upper.trans_le v)
  obtain ⟨n,_,j⟩ := run_index lt k
  exact ⟨n,finite_offset h last u j.symm⟩

theorem crest_mono (reg : Reg Ω) (u : a ≤ b) : crest reg a ≤ crest reg b :=
  crest_le (fun n => (run_mono reg u n).trans_lt (run_lt_crest reg _ _))

theorem completion_request_succ (h : Fact zs l) (last : zs.getLast? = some c)
    (s : Suitable zs l) (u : ReqAt zs l [r])
    (v : c ≤ crest reg (zs[l]'(by have := s.1; omega))) :
    ∃ y, y ⋖ r := by
  have len := s.1
  have pos := s.2
  have ne : zs ≠ [] := by intro t; simp [t] at last
  have eq : zs.dropLast ++ [c] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  obtain ⟨ys,j,t⟩ := (fact_unfold last h).2 s _ u
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp j.1
  have n : zs.dropLast.length = 2*l := by simp [len]
  let z := expand zs.dropLast [r] [y] l ++ [c]
  have k : Fact z (l+1) := by
    rw [show z = _ from (final_eq n).symm,eq]
    exact t
  have lt : z.getLast? = some c := by simp [z]
  have nz : z.length = 2*(l+1)+1 := by
    unfold z
    rw [List.length_append,expand_len n (by rfl)]
    rfl
  have na : (zs.dropLast.take l).length = l := by simp [n];omega
  have nb : (zs.dropLast.drop l).length = l := by simp [n];omega
  have j : z[l]'(by omega) = r := by
    unfold z expand
    rw [List.getElem_append_left (by simp [na,nb]),
      List.getElem_append_left (by simp [na,nb]),
      List.getElem_append_left (by simp [na]),
      List.getElem_append_right (by omega)]
    simp [na]
  have p : z[l+1]'(by omega) = zs[l]'(by omega) := by
    unfold z expand
    rw [List.getElem_append_left (by simp [na,nb]),
      List.getElem_append_left (by simp [na,nb];omega),
      List.getElem_append_right (by simp [na])]
    simp [na]
  obtain ⟨m,q⟩ := offset_below_crest (reg:=reg) k lt (m:=l) (by omega) (by omega)
    (by rw [p];exact v)
  rw [← j,q]
  exact ⟨_,run_cov reg _ _⟩

omit [WellFoundedLT Ω] in
theorem one_request (s : ShapedFacts.Shape zs l)
    (u : zs[l-1]'(by have := s.2;omega) < r) (v : r < zs[l]'(s.2.2)) :
    ReqAt zs l [r] := by
  have len := s.2.2
  have pos := s.2.1
  have pw := List.pairwise_iff_getElem.mp s.1
  refine ⟨by simp,by simp,?_⟩
  intro x i
  rw [List.mem_singleton.mp i]
  constructor
  · intro z j
    obtain ⟨a,b,rfl⟩ := List.mem_iff_getElem.mp j
    rw [List.getElem_take]
    simp at b
    rcases lt_or_eq_of_le (show a ≤ l-1 by omega) with e|e
    · exact (pw _ _ _ _ e).trans u
    subst a; exact u
  intro z j
  obtain ⟨a,b,rfl⟩ := List.mem_iff_getElem.mp j
  rw [List.getElem_drop]
  rcases Nat.eq_zero_or_pos a with e|e
  · subst a; exact v
  exact v.trans (pw _ _ _ _ (by omega))

theorem completion_limit_adjacent (h : Fact zs l) (last : zs.getLast? = some c)
    (s : Suitable zs l)
    (lim : ∀ y, ¬y ⋖ zs[l]'(by have := s.1;omega))
    (v : c ≤ crest reg (zs[l]'(by have := s.1;omega))) :
    crest reg (zs[0]'(by have := s.1;omega)) = zs[l]'(by have := s.1;omega) := by
  have len := s.1
  have pos := s.2
  have lt := (pivot_order h (by omega) last).1
  refine (crest_le (fun n => run_below reg lt lim n)).antisymm ?_
  by_contra! j
  obtain ⟨i,q⟩ := offset_below_crest h last (m:=l-1) (by omega) (by omega) v
  have t := one_request (fact_shape h) (q.trans_lt (run_lt_crest reg _ _)) j
  obtain ⟨y,k⟩ := completion_request_succ h last s t v
  exact crest_limit reg _ _ k

theorem Wide.blank (k : Wide reg b c) (u : b ≤ x) (v : z ≤ crest reg b) :
    ¬Fact [x,y,z] 1 := by
  intro t
  obtain ⟨xy,yz⟩ := triple_shape t
  obtain ⟨n,l⟩ := before_crest (yz.trans_le v)
  rcases u.eq_or_lt with e|e
  · rw [← e] at t; exact (k n).no_short_pin l ⟨_,t⟩
  obtain ⟨r,m⟩ := run_limit reg e (xy.le.trans l)
  exact no_triple_succ m _ _ t

theorem Wide.upper_blank (k : Wide reg b c) (u : c ≤ x) (v : z ≤ crest reg c) :
    ¬Fact [x,y,z] 1 := by
  intro t
  obtain ⟨xy,yz⟩ := triple_shape t
  obtain ⟨n,l⟩ := before_crest (yz.trans_le v)
  rcases u.eq_or_lt with e|e
  · rw [← e] at t; exact (k n).no_upper_pin l ⟨_,t⟩
  obtain ⟨r,m⟩ := run_limit reg e (xy.le.trans l)
  exact no_triple_succ m _ _ t

theorem Wide.completion_low (k : Wide reg b c)
    (h : Fact zs l) (last : zs.getLast? = Option.some (crest reg b)) (s : Suitable zs l) :
    zs[l]'(by have := s.1;omega) < b := by
  have len := s.1
  have pos := s.2
  have x : zs[0]'(by omega) < b := lt_of_not_ge fun u =>
    k.blank u le_rfl (pivot_triple h (by omega) last)
  by_contra! e
  have w := crest_mono reg e
  obtain ⟨i,q⟩ := offset_below_crest h last (m:=l-1) (by omega) (by omega) w
  have u := q.trans_lt (run_below reg x k.pin.no_prev _)
  obtain ⟨r,rb,j,t⟩ := (k 1).incoming {zs[l-1]'(by omega)} (by simpa using u)
  have v := one_request (fact_shape h) (j _ (Finset.mem_singleton_self _)) (rb.trans_le e)
  obtain ⟨y,m⟩ := completion_request_succ h last s v w
  exact t.pin.no_prev y m

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.completion_request_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.completion_limit_adjacent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.blank
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.completion_low
