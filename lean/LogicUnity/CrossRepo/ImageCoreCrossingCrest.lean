import LogicUnity.CrossRepo.ImageCoreCrossingRoof
import LogicUnity.CrossRepo.ImageCoreCrossingUpgrade

/-!
# All local positive copies lift across a crest, even with crossings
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

include reg in
theorem eventually_cuts (qd : q < d) (K : ∀ t, q ≤ t → t ≤ d → Cut t) :
    EventuallyBelow d := by
  classical
  intro F lo
  let A := insert q F
  have u : A.Nonempty := Finset.insert_nonempty _ _
  have v : A.max' u < d :=
    (Finset.mem_insert.mp (A.max'_mem u)).elim (fun e => e.trans_lt qd) (lo _)
  refine ⟨_,v,?_⟩
  intro t w a xs n v
  have i := (A.le_max' _ (Finset.mem_insert_self ..)).trans_lt w
  exact ⟨v.1,descend_cuts reg (fun _ j l => K _ (i.le.trans j) l) a.le le_rfl
    (fun _ r => (A.le_max' _ (Finset.mem_insert_of_mem (v.1 _ r))).trans_lt w) v.2⟩

theorem CrossingZone.eventual (J : CrossingZone reg r b q d) : EventuallyBelow d :=
  eventually_cuts reg (J.right_lt reg) (fun _ => J.cuts reg)

theorem FirstLossCrossing.eventual (H : FirstLossCrossing reg r d) : EventuallyBelow d := by
  obtain ⟨_,_,_,_,J,_⟩ := H.full_roofs reg
  exact J.eventual reg

theorem FirstLossCrossing.upgrade (H : FirstLossCrossing reg r d)
    (h : d ≤ z) (k : Local T d z) : Reach d z :=
  H.supply.upgrade reg (H.supply.cut reg H.first H.past) (H.eventual reg) h k

theorem FirstLossCrossing.at_next (H : FirstLossCrossing reg r P) : PosCoreI P :=
  H.supply.core reg (H.supply.cut reg H.first H.past) (H.eventual reg)
    (posNext_spec reg (after_D_countable reg)).2.1

theorem UnitLoss.crest_cuts (s : Cut r) (l : D < r)
    (rq : r ≤ q) (U : UnitLoss reg T q) (qt : q ≤ t) (tc : t ≤ crest reg q) : Cut t := by
  intro zs m
  rcases tc.lt_or_eq with k|e
  · obtain ⟨n,h⟩ := before_crest k
    obtain ⟨i,_,rfl⟩ := run_member qt h
    exact (U.steps reg i).cut_above reg s l (rq.trans qt)
  subst t
  rintro W n ⟨x,i,h⟩ y j
  obtain ⟨p,k,u,A⟩ := U.limit_crest reg _ (max_lt
    (rq.trans_lt (lt_crest reg q)) h)
  obtain ⟨rp,xp⟩ := max_lt_iff.mp k
  exact (A.cut_above reg s l rp.le W n ⟨x,i,xp⟩ y j).trans u

theorem UnitLoss.crest_eventual (s : Cut q) (dq : D < q) (U : UnitLoss reg T q) :
    EventuallyBelow (crest reg q) :=
  eventually_cuts reg (lt_crest reg q) (fun _ => U.crest_cuts reg s dq le_rfl)

theorem UnitLoss.crest_upgrade (s : Cut q) (dq : D < q) (U : UnitLoss reg T q)
    (m : crest reg q ≤ z) (v : Local T (crest reg q) z) : Reach (crest reg q) z :=
  (U.limit_crest reg).upgrade reg (U.crest_cuts reg s dq le_rfl (lt_crest reg _).le le_rfl)
    (U.crest_eventual reg s dq) m v

#print axioms FirstLossCrossing.upgrade
#print axioms FirstLossCrossing.at_next
#print axioms UnitLoss.crest_eventual
#print axioms UnitLoss.crest_upgrade

end LogicUnity.CrossRepo.ImageCoreCofinalLift
