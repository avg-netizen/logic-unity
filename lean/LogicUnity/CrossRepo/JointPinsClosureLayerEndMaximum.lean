import LogicUnity.CrossRepo.JointPinsClosureLayerEndMotion

/-!
# Exact maximum at the first unbounded start

A later motion would carry the new limiting motion into
an earlier common start. Its copied input would have a
nontrivial reach while still lying finitely many successors
above that earlier start.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {r : Ω}

theorem LayerEnd.bound (L : LayerEnd d a) (U : UnboundedStart hreg q d t)
    (v : a ≤ t) (N : Motion (o) b d r) (l : r ≤ t) : r ≤ a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra! k
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨z,h⟩ := exists_covBy_of_noMaxOrder d
  have s := (le_of_not_gt (w.2 k)).trans_lt N.hi
  have M := L.motion hreg U v w
  have R := (next_iff w).mpr (L.recurrent hreg U.limit v U.base.bound)
  have I := U.limit.rigid hreg U.lt U.base.bound
  have Y := (U.limit.reach hreg U.lt.le).2.lower N.1.le l
  let F := ({o,d,a,p,r} : Finset Ω)
  obtain ⟨f,H,fo,fr,g,j,W⟩ := motion_response_above hreg I h Y N U.limit.1 F (by
    intro x m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [N.lo.trans (N.1.trans N.hi),N.1.trans N.hi,w.lt.trans s,s,N.hi])
  have A : a ∈ F := by simp [F]
  have P : p ∈ F := by simp [F]
  have G := U.below _ g j W
  have M' := M.map H (by simp [F]) (by simp [F]) A P
  rw [fo] at M'
  have x := (H.mono _ A _ (by simp [F]) k).trans_eq fr
  have B := G.finite hreg M' (x.trans U.lt).le
  have Z : Reach (f a) (f p) := H.keep _ _ _ R (fun _ _ => ⟨A,P⟩)
  exact B.no_reach M'.1 (H.mono _ A _ P w.lt) Z

theorem LayerEnd.maximum (L : LayerEnd d a) (U : UnboundedStart hreg q d t)
    (v : a ≤ t) :
    IsGreatest {r | r ≤ t ∧ AnyMotion (o) d r} a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder a
  refine ⟨⟨v,p,L.motion hreg U v w⟩,?_⟩
  rintro r ⟨k,b,N⟩
  exact L.bound hreg U v N k

theorem first_unbounded_maximum (gap : S < C) :
    ∃ q d a t, MinimalMixed t S ∧ UnboundedStart hreg q d t ∧ ¬FixedBetween d t S ∧
      LayerEnd d a ∧ Recurrent a ∧ IsGreatest {r | r ≤ t ∧ AnyMotion (o) d r} a := by
  obtain ⟨q,d,t,K,U,J⟩ := unbounded_in_gap hreg gap
  obtain ⟨a,v,L⟩ := layer_end U.far
  exact ⟨q,d,a,t,K,U,J,L,L.recurrent hreg U.limit v U.base.bound,L.maximum hreg U v⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_unbounded_maximum
