import LogicUnity.CrossRepo.ImageCoreCofinalLiftSegments

/-!
# Capping an entire finite diagram

Move the base of each successor segment by the width approximation
and translate its marked successors by the same offsets. The space
reserved between segments prevents every new finite gap of a size
observable by a capped triple.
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


structure SliceMap (reg : Reg Ω) (G : Finset Ω) (n : ℕ) (B : Ω → Ω) (i : Ω → ℕ)
    (Q f : Ω → Ω) : Prop where
  seg : Segments reg G n B i
  choose : ∀ a, Replacement reg n G (G.image (fun y => run reg y (n+1))) a (Q a)
  eq : ∀ x, f x = run reg (Q (B x)) (i x)

theorem slices (reg : Reg Ω) (G : Finset Ω) :
    ∃ n B i Q f, SliceMap reg G n B i Q f := by
  obtain ⟨n,B,i,t⟩ := segments reg G
  let F := G.image (fun y => run reg y (n+1))
  choose Q h using (fun x => cap_approx reg x n G F)
  exact ⟨n,B,i,Q,fun x => run reg (Q (B x)) (i x),t,h,fun _ => rfl⟩

variable {reg : Reg Ω} {i : Ω → ℕ} {B Q : Ω → Ω}

namespace SliceMap

variable (v : SliceMap reg G n B i Q f)
include v

theorem le (j : x ∈ G) : f x ≤ x := by
  rw [v.eq]
  exact (run_mono reg (v.choose _).le _).trans_eq (v.seg.run_eq _ j)

theorem cap (x : Ω) : Cap reg n (f x) := by
  rw [v.eq]
  cases i x with
  | zero => exact (v.choose _).cap
  | succ m =>
    rintro y ⟨z,_,h⟩
    exact no_triple_succ (run_cov reg _ m) _ _ h

theorem at_base (j : x ∈ G) (b : B x = x) : f x = Q x := by
  have t := v.seg.run_eq _ j
  rw [b] at t
  have e : i x = 0 := (run_strict reg x).injective t
  rw [v.eq,b,e]
  rfl

theorem fixed_start (j : x ∈ G) (l : ∀ y ∈ G, x ≤ y) (s : Cap reg n x) : f x = x :=
  (v.at_base j ((v.seg.base_le j).antisymm (l _ (v.seg.mem _ j)))).trans ((v.choose _).fixed s)

theorem before (j : x ∈ G) (k : y ∈ G) (t : B x < B y) :
    run reg x (n+1) < Q (B y) :=
  (v.choose _).above _ (Finset.mem_image_of_mem _ j) (v.seg.before j k t _)

theorem far (j : x ∈ G) (k : y ∈ G) (t : B x < B y) :
    run reg (f x) (n+1) < f y := by
  rw [v.eq y]
  exact ((run_mono reg (v.le j) _).trans_lt (v.before j k t)).trans_le (run_ge reg _ _)

theorem strict (j : x ∈ G) (k : y ∈ G) (l : x < y) : f x < f y := by
  rcases (v.seg.mono j k l.le).eq_or_lt with t|t
  · have u := v.seg.run_eq _ j
    rw [t] at u
    have r := (run_strict reg (B y)).lt_iff_lt.mp
      (u.trans_lt (l.trans_eq (v.seg.run_eq _ k).symm))
    rw [v.eq x,v.eq y,t]
    exact run_strict reg _ r
  exact (run_ge reg _ _).trans_lt (v.far j k t)

theorem mono (j : x ∈ G) (k : y ∈ G) (l : x ≤ y) : f x ≤ f y := by
  rcases l.eq_or_lt with e|e
  exacts [(congrArg f e).le,(v.strict j k e).le]

theorem reflect (j : x ∈ G) (k : y ∈ G) (l : f x < f y) : x < y :=
  lt_of_not_ge fun w => l.not_ge (v.mono k j w)

theorem offset (j : x ∈ G) (k : y ∈ G) (u : m ≤ n+1) :
    y = run reg x m ↔ f y = run reg (f x) m := by
  rcases lt_or_ge y x with e|e
  · exact iff_of_false (fun h => e.not_ge ((run_ge reg x _).trans_eq h.symm))
      (fun h => (v.strict k j e).not_ge ((run_ge reg _ _).trans_eq h.symm))
  rcases (v.seg.mono j k e).eq_or_lt with t|t
  · have a := v.seg.run_eq _ j
    rw [t] at a
    rw [v.eq y,v.eq x,t]
    conv_lhs =>
      lhs; rw [← v.seg.run_eq _ k]
    conv_lhs =>
      rhs; rw [← a]
    rw [run_plus,run_plus,(run_strict reg _).injective.eq_iff,(run_strict reg _).injective.eq_iff]
  have l := (v.seg.before j k t m).trans_le (v.seg.base_le k)
  have r := ((run_strict reg _).monotone u).trans_lt (v.far j k t)
  exact iff_of_false l.ne' r.ne'

theorem same_of_close (j : x ∈ G) (k : y ∈ G) (l : x ≤ y)
    (e : f y ≤ run reg (f x) (n+1)) : B x = B y :=
  (v.seg.mono j k l).eq_of_not_lt (fun t => (v.far j k t).not_ge e)

end SliceMap

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.slices
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.cap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.strict
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.offset

