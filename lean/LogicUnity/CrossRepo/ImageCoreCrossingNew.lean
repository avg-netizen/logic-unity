import LogicUnity.CrossRepo.ImageCoreCrossingFirst

/-!
# A permanent failure on a fixed prefix before the first jump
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

/-- The same finite prefix fails on the whole preceding interval. -/
structure NewAt (q d : Ω) (xs : List Ω) (l : ℕ) : Prop where
  lo : ∀ t ∈ xs, t < q
  long : l < xs.length
  here : Fact (xs ++ [d]) l
  gone : ∀ t, q ≤ t → t < d → ¬Fact (xs ++ [t]) l

theorem NewAt.not_recurs (N : NewAt q d xs l) (k : q < d) : ¬Recurs d xs l := by
  intro v
  obtain ⟨t,u,i,m⟩ := v.above k
  exact N.gone _ i.le u m

theorem FirstJump.new_at (H : FirstJump reg r d) :
    ∃ q xs l, r < q ∧ q < d ∧ UnitLoss reg T q ∧ NewAt q d xs l := by
  classical
  by_contra no
  apply H.fails
  intro F lim
  let G := insert r F
  have e : G.Nonempty := Finset.insert_nonempty _ _
  have j : G.max' e < d :=
    (Finset.mem_insert.mp (G.max'_mem e)).elim (fun u => u.trans_lt H.past) (lim _)
  obtain ⟨q,k,a,U⟩ := H.supply _ j
  have rq := (G.le_max' _ (Finset.mem_insert_self ..)).trans_lt k
  refine ⟨q,a,?_⟩
  intro t qt td xs l h
  have s (x) (i : x ∈ xs) :=
    (G.le_max' _ (Finset.mem_insert_of_mem (h.1 _ i))).trans_lt k
  refine ⟨h.1,?_⟩
  rcases lt_or_ge l xs.length with u|u
  · by_contra w
    obtain ⟨p,m,b,V⟩ := H.supply _ td
    refine no ⟨p,xs,l,rq.trans (qt.trans m),b,V,fun _ x =>
      (s _ x).trans (qt.trans m),u,h.2,?_⟩
    intro y py yd h
    exact w (H.decrease reg U rq.le qt.le (m.le.trans py) yd s h)
  exact (fact_iff_shape_of_len_lt (by simp;omega)).mpr
    (shape_smaller (fact_shape h.2) (fun _ j => (s _ j).trans qt))

theorem new_at_of_not_core (C : Cut r) (dr : D < r) (rp : r < P) (h : ¬PosCoreI P) :
    ∃ d q xs l, FirstJump reg r d ∧ r < q ∧ q < d ∧ UnitLoss reg T q ∧
      NewAt q d xs l ∧ ¬Recurs d xs l := by
  obtain ⟨d,H⟩ := first_jump reg C dr rp h
  obtain ⟨q,xs,l,m,k,U,N⟩ := H.new_at reg
  exact ⟨d,q,xs,l,H,m,k,U,N,N.not_recurs k⟩

#print axioms NewAt.not_recurs
#print axioms FirstJump.new_at
#print axioms new_at_of_not_core

end LogicUnity.CrossRepo.ImageCoreCofinalLift
