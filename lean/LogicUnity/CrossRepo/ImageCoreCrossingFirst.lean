import LogicUnity.CrossRepo.ImageCoreCrossingSweep

/-!
# The first loss limit with new positive information
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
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

/-- The least failure of eventual descent above a cut. No hypothesis
on the very first cut after D, or on unit loss there, is needed. -/
structure FirstJump (r d : Ω) : Prop where
  start : Cut r
  above : D < r
  past : r < d
  upper : d ≤ P
  supply : LossLimit reg d
  prior : ∀ e, r < e → e < d → LossLimit reg e → EventuallyBelow e
  fails : ¬EventuallyBelow d

theorem first_jump (C : Cut r) (dr : D < r) (rp : r < P) (no : ¬PosCoreI P) :
    ∃ d, FirstJump reg r d := by
  let S := {d | r < d ∧ LossLimit reg d ∧ ¬EventuallyBelow d}
  have w : P ∈ S :=
    ⟨rp,loss_limit_next reg,fun e => no ((loss_limit_next reg).core reg
      (loss_stage_cut reg C dr rp) e (posNext_spec reg (after_D_countable reg)).2.1)⟩
  have h : S.Nonempty := ⟨P,w⟩
  let d := wellFounded_lt.min S h
  obtain ⟨a,b,c⟩ : d ∈ S := wellFounded_lt.min_mem S h
  refine ⟨d,C,dr,a,le_of_not_gt (wellFounded_lt.not_lt_min S w),b,?_,c⟩
  intro e re ed j
  by_contra t
  exact wellFounded_lt.not_lt_min S (show e ∈ S from ⟨re,j,t⟩) ed

theorem FirstJump.cut (H : FirstJump reg r d) : Cut d :=
  H.supply.cut_after reg H.start H.above H.past

theorem FirstJump.decrease (H : FirstJump reg r d) (U : UnitLoss reg T q)
    (rq : r ≤ q) (qx : q ≤ x) (xy : x ≤ y) (yd : y < d)
    (lo : ∀ t ∈ xs, t < q) (h : Fact (xs ++ [y]) n) : Fact (xs ++ [x]) n :=
  U.decrease reg (U.cut_above reg H.start H.above rq) (H.above.trans_le rq)
    (d := y) (fun e i j => H.prior e (rq.trans_lt i) (j.trans_lt yd)) qx xy le_rfl lo h

theorem FirstJump.crest (H : FirstJump reg r d) (U : UnitLoss reg T q)
    (rq : r ≤ q) (qd : q < d) : crest reg q < d := by
  have i := U.crest_eventual reg (U.cut_above reg H.start H.above rq) (H.above.trans_le rq)
  exact (crest_le (run_below reg qd (H.supply.limit reg))).lt_of_ne
    (fun h => H.fails (h ▸ i))

theorem FirstJump.gaps (H : FirstJump reg r d) (td : t < d) :
    ∃ x, t < x ∧ x < d ∧ ¬Cut x := by
  by_contra h
  apply H.fails
  obtain ⟨q,j,k,_⟩ := H.supply t td
  apply eventually_cuts reg k
  intro x i m
  rcases m.lt_or_eq with u|rfl
  · have Z : Cut x := by
      by_contra w
      exact h ⟨x,j.trans_le i,u,w⟩
    exact @Z
  exact H.cut reg

#print axioms first_jump
#print axioms FirstJump.cut
#print axioms FirstJump.decrease
#print axioms FirstJump.crest
#print axioms FirstJump.gaps

end LogicUnity.CrossRepo.ImageCoreCofinalLift
