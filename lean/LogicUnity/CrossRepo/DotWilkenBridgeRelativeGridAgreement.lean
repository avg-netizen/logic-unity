import LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd
import LogicUnity.CrossRepo.DotWilkenBridgeGridCoordinates
import LogicUnity.CrossRepo.DotWilkenBridgeNextEpsilonCone

namespace LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridAgreement
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W180PositiveKappa (local_kappa_positive)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeDepthCone (local_kappa_depth_below)
open DotWilkenBridgeNextEpsilonCone (epsilon_scope_local_principal_before_next)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 1200000

theorem principal_above_epsilon_grid_factor {a x : O} (A : IsEps a)
    (P : IsAddPrincipal x) (AX : a<x) :
    0 < log ω (x/a) ∧ x=a*(ω:O)^(log ω (x/a)) := by
  obtain ⟨g,G⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 P.1).resolve_left P.2
  change (ω:O)^g=x at G
  have EA : (ω:O)^a=a := A
  have ag : a<g := (opow_lt_opow_iff_right one_lt_omega0).1
    (EA.trans_lt (AX.trans_eq G.symm))
  let b := g-a
  have b0 : 0<b := pos_iff_ne_zero.2 (fun h => ag.not_ge (Ordinal.sub_eq_zero_iff_le.1 h))
  have F : a*(ω:O)^b=x := by
    rw [←show (ω:O)^a=a from A,←opow_add,Ordinal.add_sub_cancel_of_le ag.le,G]
  have D : x/a=(ω:O)^b := by
    rw [←F,Ordinal.mul_div_cancel _ (one_lt_of_eps A).pos.ne']
  rw [D,log_opow one_lt_omega0]
  exact ⟨b0,F.symm⟩

/-- Only the part of the repaired local depth visible on the
native a-grid is compared. The two evaluators may disagree
on the size of a positive residual below a. -/
theorem relativeWall_repaired_same_grid {C : Block} {a : O}
    (l : C.limit=0) (w : C.width=0) (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (s : State C) (S : s.stack=.push .unit a) (X : s.x < nextEps a) :
    SameGrid a (localCountableFix s).total (relativeWallIndex a s.x) := by
  have floor : C.floor=1 := by simp [Block.floor,l,w,upsilon_zero]
  induction s using wfCalls.induction with
  | h s IH =>
    have base : s.stack.base=a := by rw [S]; rfl
    have ap := (one_lt_of_eps A).pos
    by_cases low : s.x<a
    · let u : State C := ⟨.unit,s.x,trivial,
          by change s.x ≤ infOp C.floor; rw [floor]; exact (low.trans (eps_first_sector_bho_inf H)).le,
          by change s.x < infOp C.floor; rw [floor]; exact low.trans (eps_first_sector_bho_inf H)⟩
      have Ev := repaired_erase_above s.x s u a rfl rfl S low
      have ub : u.stack.base < a := by change C.floor < a; rw [floor]; exact one_lt_of_eps A
      obtain ⟨k,dp⟩ := local_kappa_depth_below floor A H u low ub
      have lt : (localCountableFix u).total<a := (principal_of_eps A) k dp
      rw [Ev,relativeWall_lt_base A low]
      unfold SameGrid
      refine ⟨by rw [Ordinal.div_eq_zero_of_lt lt,Ordinal.div_eq_zero_of_lt low],?_⟩
      rw [Ordinal.mod_eq_of_lt lt,Ordinal.mod_eq_of_lt low]
      by_cases z : s.x=0
      · have uz : u.x=0 := z
        have P : localCountableFix u=(0,0) := by
          rw [localCountableFix,localFix_unfold,repairedBody,body]
          simp [selectPlan,uz,first,IsAddPrincipal]
        simp [P,Pair.total,z]
      · have U := (local_kappa_positive u z).trans_le
          (show (localCountableFix u).1 ≤ (localCountableFix u).total from le_self_add)
        exact ⟨fun h => (U.ne' h).elim,fun h => (z h).elim⟩
    · have ax : a≤s.x := le_of_not_gt low
      by_cases P : IsAddPrincipal s.x
      · by_cases hit : s.x=a
        · have SB : s.x=s.stack.base := hit.trans base.symm
          have v : (localCountableFix s).1=a := by
            let u : State C := ⟨s.stack,s.stack.base,s.legal,stack_base_cap s.legal,lt_infOp (s.stack.baseE s.legal)⟩
            have ext : s=u := by
              obtain ⟨stack,x,legal,cap,inside⟩ := s
              change x=stack.base at SB
              subst x
              rfl
            have F : s.stack.fullRefs=[a] := by
              rw [S]; simp [Stack.fullRefs,Stack.refs,l,w,segPrefix]
            have K := local_kappa_at_stack_base s.stack s.legal (by rw [F]; simp) (base.symm ▸ A)
            change (localCountableFix u).1=eval s.stack.fullRefs at K
            rw [←ext,F] at K
            exact K.trans ((DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval
              (epsP₁₉ A) (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H))
          have z : (localCountableFix s).2=0 := by
            rw [localCountableFix,localFix_unfold,repairedBody,body]
            simp [selectPlan,hit,ap.ne',epsP₁₉ A,base]
          have R := relativeWall_add_base (x:=0) A (ap.trans (HeightStopsTerminalCaps.lt_nextEps a))
          rw [relativeWall_lt_base A ap,zero_add] at R
          change relativeWallIndex a a=a at R
          rw [Pair.total,v,z,add_zero,hit,R]
          exact ⟨rfl,Iff.rfl⟩
        · have U : a<s.x := ax.lt_of_ne (Ne.symm hit)
          have up : s.stack.base<s.x := base ▸ U
          have no : ¬IsEps s.x := fun e => X.not_ge (nextEps_le_of_lt_eps U e)
          let Q := Wilken2021W44CanonicalCallGuards.current_quotient_guard
            (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
            (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside P no
          let t := cutCall s _ Q.1 Q.2
          have dh := IH t.dst t.smaller S (Q.1.trans_lt X)
          have k := epsilon_scope_local_principal_before_next l w S A H P U X
          have depth := congrArg Prod.snd (fixed_log
            (fun y h => (globalFix y (h.trans C.small)).2) s P up no)
          change (localCountableFix s).2=(localCountableFix t.dst).total at depth
          rw [Pair.total,k,depth]
          have T : t.dst.x=log ω (s.x/a) := by
            change log ω (s.x/s.stack.base)=_; rw [base]
          have ⟨_,F⟩ := principal_above_epsilon_grid_factor A P U
          have F' : a*(ω:O)^t.dst.x=s.x := by rw [T,←F]
          have B := relativeWall_principal_grid A (F'.trans_lt X)
          rw [F'] at B
          rw [B]
          exact sameGrid_add A ⟨rfl,Iff.rfl⟩ dh
      · have x0 : s.x≠0 := (ap.trans_le ax).ne'
        let K := chosenCut s x0 P
        let g := cutCall s K.g K.gle K.g_smaller
        let d := cutCall s K.d K.dle K.d_smaller
        have L := IH g.dst g.smaller S (K.gle.trans_lt X)
        have R := IH d.dst d.smaller S (K.dle.trans_lt X)
        have F : (localCountableFix s).total=(localCountableFix g.dst).total+(localCountableFix d.dst).total := by
          rw [Pair.total,localCountableFix,fixed_sum _ s x0 P,add_assoc]
          rfl
        have N : relativeWallIndex a s.x=relativeWallIndex a K.g+relativeWallIndex a K.d := by
          calc
            _ = relativeWallIndex a (K.g+K.d) := congrArg (relativeWallIndex a) K.sum_eq.symm
            _ = _ := relativeWall_add A (K.sum_eq.symm ▸ X)
        rw [F,N]
        exact sameGrid_add A L R

#print axioms relativeWall_repaired_same_grid
end
end LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridAgreement
