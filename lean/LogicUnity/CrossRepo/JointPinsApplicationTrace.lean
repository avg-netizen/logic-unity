import LogicUnity.CrossRepo.JointPinsClosedApplication

/-!
# Where the third map sends old points

The projection puts two nested native copies inside the old iterate.
Membership in the smaller one is a genuine restriction. Agreement on
that copy and the missing interval both have exact tests.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M
local notation "Iffact" => SubtleOmega.Fact

def packet (R : I → I) := [s 0,s 1,s 2,R (s 1),s 3]

namespace ClosedApplication
variable (v : ClosedApplication A R)
include v

theorem low {x : I} (a : x < s 0) : R x = x := by
  have l := (skip_mover M).fix x (a.trans (seed_strictMono M (by decide : 0 < 1)))
  simpa only [l,(up_mover M).fix x a] using v.eq x

theorem zero : R (s 0) = s 2 := by
  have u : j (s 0) = s 1 := shift_seed M _ succ_strict 0
  simpa only [k_seed0,u,k_seed_succ M 0] using v.eq (s 0)

theorem later (n : ℕ) : R (s (n+2)) = s (n+3) := by
  have u : j (s (n+1)) = s (n+2) := shift_seed M _ succ_strict (n+1)
  simpa only [k_seed_succ M n,u,k_seed_succ M (n+1)] using v.eq (s (n+1))

theorem gap : s 2 < R (s 1) ∧ R (s 1) < s 3 := by
  have m (i z : ℕ) (l : i < z) := (v.diagram.order (v.seeds i) (v.seeds z)).mp
    (seed_strictMono M l)
  exact ⟨v.zero.symm.trans_lt (m 0 1 (by decide)),(m 1 2 (by decide)).trans_eq (v.later 0)⟩

theorem triple : Iffact [s 2,R (s 1),s 3] 1 := by
  have a : Iffact [s 0,s 1,s 2] 1 :=
    seed_fact (M:=M) (L:=[0,1,2]) (by decide) (by decide) (by decide)
  have t := (v.diagram.facts [s 0,s 1,s 2] 1 (by simp [v.seeds])).mp a
  simpa only [List.map_cons,List.map_nil,v.zero,v.later 0] using t

end ClosedApplication

theorem old_k_eq (M : NormalMeasure Ω) :
    AlgebraBetweenSeedObstruction.kMap M = kShift M := by
  have e : AlgebraBetweenSeedObstruction.kShift = skipSecond := by
    funext n
    cases n <;> rfl
  funext x
  exact Blocks.word_shift x AlgebraBetweenSeedObstruction.kShift_strictMono skipSecond_strict
    (congrArg (Blocks.word x) e)

namespace Inside
variable (v : Inside p H f) (w : Spacing p)
    (a : ∀ x, R (f x) = f (v.toSeedHull.act (third_mono p) x))
include v w a

theorem graph {x y : I} (u : x ∈ H) (b : y ∈ H) :
    R x = y ↔ ∃ z, x = k z ∧ y = k (j z) := by
  let i := v.toSeedHull.act w.mono
  let r := v.toSeedHull.act (third_mono p)
  have l : R x = f (r (i ⟨x,u⟩)) := (congrArg R (v.back ⟨x,u⟩).symm).trans (a _)
  have t : y = f (i ⟨y,b⟩) := (v.back ⟨y,b⟩).symm
  refine Iff.trans (show R x = y ↔ r (i ⟨x,u⟩) = i ⟨y,b⟩ by
    exact ⟨fun e => v.elementary.mono.injective (l.symm.trans (e.trans t)),
      fun e => l.trans ((congrArg f e).trans t.symm)⟩) ?_
  rw [←Subtype.val_injective.eq_iff,←old_k_eq M]
  exact (iterate M).graph w.canonical x y

theorem high {x : I} (i : x ∈ H) (l : x < s 3) : x < R (s 1) := by
  have b := ((iterate M).realize w.canonical).cut l
  have z := v.elementary.mono (show v.toSeedHull.act w.mono ⟨x,i⟩ <
    v.toSeedHull.act (third_mono p) (v.toSeedHull.act w.mono (v.point 1)) from b)
  have t : f (v.toSeedHull.act w.mono (v.point 1)) = s 1 := v.back _
  rw [←a,t] at z
  exact (v.back ⟨x,i⟩).symm.trans_lt z

end Inside


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.ClosedApplication.zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ClosedApplication.later
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ClosedApplication.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ClosedApplication.triple
#print axioms LogicUnity.CrossRepo.JointPinsRoom.old_k_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.high
