import LogicUnity.CrossRepo.ImageCoreCrossingHit
import LogicUnity.CrossRepo.ImageCoreCrossingDescent

/-!
# The entire final sequence of roofs of the crossing pair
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

theorem CrossingZone.cuts (J : CrossingZone reg r b q d) (m : q ≤ t) (n : t ≤ d) :
    Cut t := by
  rcases n.lt_or_eq with x|rfl
  · obtain ⟨i,w⟩ := before_crest (x.trans_eq J.end_eq)
    obtain ⟨j,_,e⟩ := run_member m w
    have k : UnitLoss reg T t := by rw [← e];exact J.loss.steps reg _
    intro zs l
    exact k.cut_above reg J.cross.first.right J.cross.first.lt
      ((J.left_lt reg).le.trans m)
  exact J.cut reg

theorem CrossingZone.descend (J : CrossingZone reg r b q d)
    (qv : q ≤ v) (vy : v ≤ y) (yd : y ≤ d)
    (lo : ∀ a ∈ xs, a < v) (h : Fact (xs ++ [y]) l) : Fact (xs ++ [v]) l :=
  descend_cuts reg (fun _ m n => J.cuts reg (qv.trans m) n) vy yd lo h

theorem CrossingZone.roof (J : CrossingZone reg r b q d)
    (xy : Fact [x,y,d] 1) (yq : y < q) (t : Ω) (v : q ≤ t) (w : t ≤ d) :
    Fact [x,y,t] 1 :=
  J.descend reg (xs:=[x,y]) v w le_rfl
    (by simp [yq.trans_le v,(triple_shape xy).1.trans (yq.trans_le v)]) xy

theorem at_crest (q : Ω)
    (h : ∀ n, ∃ k, n ≤ k ∧ Fact [x,y,run reg q k] 1) :
    Fact [x,y,crest reg q] 1 := by
  obtain ⟨n,_,m⟩ := h 0
  have k := triple_shape m
  refine (triple_iff k.1 (k.2.trans (run_lt_crest reg _ _))).mpr ?_
  intro F i low
  obtain ⟨j,u⟩ := crest_bound low
  obtain ⟨t,l,y'⟩ := h (j+1)
  have e := (run_strict reg q) (lt_of_lt_of_le (Nat.lt_succ_self j) l)
  obtain ⟨f,w,r,g⟩ := (triple_iff k.1 (triple_shape y').2).mp y' F i
    (fun _ h => (u _ h).trans_lt e)
  exact ⟨f,w,r,fun _ i => (g _ i).trans (run_lt_crest reg _ _)⟩

theorem CrossingZone.sequence_iff (J : CrossingZone reg r b q d) (yq : y < q) :
    Fact [x,y,d] 1 ↔ ∀ n, Fact [x,y,run reg q n] 1 := by
  refine ⟨fun k n => J.roof reg k yq _ (run_ge reg _ _)
    ((run_lt_crest reg _ _).le.trans J.end_eq.ge),?_⟩
  intro h
  rw [J.end_eq]
  exact at_crest reg q (fun n => ⟨n,le_rfl,h n⟩)

theorem FirstLossCrossing.full_roofs (H : FirstLossCrossing reg r d) :
    ∃ b q x y, CrossingZone reg r b q d ∧ b < x ∧ crest reg x ≤ y ∧
      crest reg y ≤ q ∧ ∀ t, q ≤ t → t ≤ d → Fact [x,y,t] 1 := by
  obtain ⟨x,y,k,l,h⟩ := H.at_limit reg
  obtain ⟨b,q,B,bx,i,yq,e,R,U⟩ := H.zone reg k l le_rfl h
  have J : CrossingZone reg r b q d := ⟨H,B,R,U,e⟩
  exact ⟨b,q,x,y,J,bx,i,yq,J.roof reg h ((lt_crest reg _).trans_le yq)⟩

#print axioms CrossingZone.descend
#print axioms at_crest
#print axioms CrossingZone.sequence_iff
#print axioms FirstLossCrossing.full_roofs

end LogicUnity.CrossRepo.ImageCoreCofinalLift
