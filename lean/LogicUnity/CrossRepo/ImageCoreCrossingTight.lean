import LogicUnity.CrossRepo.ImageCoreCofinalLiftFourTests
import LogicUnity.CrossRepo.ImageCoreCofinalLiftTightRows

/-!
# One last proper coordinate controls the whole interval of terminal points
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

/-- A nontrivial fact at the immediate successor of its last proper coordinate. -/
def MarkAt (t : Ω) : Prop :=
  ∃ (xs : List Ω) (l : ℕ), l ≤ xs.length ∧ Fact (xs ++ [t] ++ [stepUp reg t]) l

theorem Pin.markAt (h : Pin a t) : MarkAt reg t := ⟨[a],1,by simp,h.at_succ (cov_step reg t)⟩

theorem MarkAt.tight (k : Fact (xs ++ [a] ++ [t,z]) l) : a < t :=
  (List.pairwise_append.mp (fact_shape k).1).2.2 _ (by simp) _ (by simp)

structure TailStart (p d : Ω) : Prop where
  le : p ≤ d
  before : ∀ t, t < d → MarkAt reg t → t < p
  dense : ∀ x, x < p → ∃ t, x ≤ t ∧ t < p ∧ MarkAt reg t

theorem tail_start (d : Ω) : ∃ p, TailStart reg p d := by
  let S := {p | ∀ t, t < d → MarkAt reg t → t < p}
  have h : d ∈ S := fun _ l _ => l
  let p := wellFounded_lt.min S ⟨d,h⟩
  have w : p ∈ S := wellFounded_lt.min_mem S _
  refine ⟨p,wellFounded_lt.min_le h,w,?_⟩
  intro x u
  by_contra! v
  have k : x ∈ S := by
    intro t l m
    exact lt_of_not_ge fun i => v t i (w _ l m) m
  exact wellFounded_lt.not_lt_min S k u

namespace TailStart

variable (B : TailStart reg p d)
include B

theorem cut (C : Cut d) : Cut p := by
  apply ShortCut.cut
  have a (x : Ω) : Reach x x := ⟨le_rfl,Local.of_le le_rfl⟩
  constructor
  · intro b y z l h
    exact B.before _
      (C h (by simp) ⟨b,by simp,l.trans_le B.le⟩ y (by simp))
      (Pin.markAt reg ⟨z,h⟩)
  · intro b t c y z l v h
    have w := C h (by simp) ⟨b,by simp,l.trans_le B.le⟩ y (by simp)
    have e := MarkAt.tight (xs := [b,t]) (a := c) (t := y) (z := z) (l := 2) h
    exact B.before _ w ⟨[b,t,c],2,by simp,tight_gap reg h v e (a y)⟩
  · intro b t v w c y z l h
    have u := C h (by simp) ⟨b,by simp,l.trans_le B.le⟩ y (by simp)
    have e := MarkAt.tight (xs := [b,t,v,w]) (a := c) (t := y) (z := z) (l := 4) h
    exact B.before _ u ⟨[b,t,v,w,c],4,by simp,tight_two reg h e (a y)⟩
  intro b v t w e c y z l h
  have u := C h (by simp) ⟨b,by simp,l.trans_le B.le⟩ y (by simp)
  have k := MarkAt.tight (xs := [b,v,t,w,e]) (a := c) (t := y) (z := z) (l := 4) h
  exact B.before _ u ⟨[b,v,t,w,e,c],4,by simp,tight_three reg h k (a y)⟩

theorem proper (C : Cut d) (h : Fact (xs ++ [z]) l)
    (v : l < xs.length) (a : ∀ t ∈ xs, t < d) : ∀ t ∈ xs, t < p := by
  have n : l+2 ≤ (xs ++ [z]).length := by simp;omega
  have k := pivot_triple h n (c := z) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left v] at k
  have m := B.before _ (a xs[l] (List.getElem_mem _)) (Pin.markAt reg ⟨_,k⟩)
  have t := B.cut reg C h n ⟨_,List.mem_append_left _ (List.getElem_mem _),m⟩
  rwa [List.dropLast_concat] at t

end TailStart

#print axioms tail_start
#print axioms TailStart.cut
#print axioms TailStart.proper

end LogicUnity.CrossRepo.ImageCoreCofinalLift
