import LogicUnity.CrossRepo.Wilken2021W199KappaConservation
namespace LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
noncomputable section

private theorem state_eq {C : Block} {s t : State C} (R : s.stack=t.stack) (X : s.x=t.x) : s=t := by
  rcases s with ⟨a,x,L,B,I⟩
  rcases t with ⟨b,y,L',B',I'⟩
  change a=b at R
  change x=y at X
  subst b
  subst y
  rfl

private theorem local_kappa_one {C : Block} (s : State C) (E : s.x=1) :
    (localCountableFix s).1=1 := by
  let S : Scope s.stack.fullRefs := ⟨C,s.stack,s.legal,rfl⟩
  have K := tracking_finite_kappa S 1 ((natCast_lt_omega0 1).trans omega0_lt_omega_one)
  have O1 : fixedOps.kappa s.stack.fullRefs 1=1 := by simpa only [Nat.cast_one] using K
  rw [← public_pair_from_any_state s,E]
  exact O1

private theorem log_same_at_succ (x : O) (N : x≠0) : log ω (x+1)=log ω x := by
  apply (log_eq_iff one_lt_omega0 (lt_add_one x).bot_lt.ne' _).2
  refine ⟨(opow_log_le_self ω N).trans (lt_add_one x).le,?_⟩
  have B : 1 < ω^(log ω x+1) := one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one (log ω x)).bot_lt.ne'⟩
  have L := isSuccLimit_of_isPrincipal_add B (isPrincipal_add_omega0_opow _)
  simpa [Order.succ_eq_add_one] using L.succ_lt (lt_opow_succ_log_self one_lt_omega0 x)

theorem local_kappa_succ_exact (x : O) :
    ∀ {C : Block} (s t : State C), s.x=x+1 → t.x=x → s.stack=t.stack → x≠0 →
      (localCountableFix s).1=(localCountableFix t).total+1 := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro C s t sx tx R nz
    have one : 1 ≤ x := one_le_iff_pos.2 nz.bot_lt
    have x1 : 1 < x+1 := one.trans_lt (lt_add_one _)
    have S0 : s.x≠0 := sx.symm ▸ (lt_add_one x).bot_lt.ne'
    have NP : ¬IsAddPrincipal s.x := by
      intro P
      rw [sx] at P
      exact (lt_irrefl _) (P.1 (lt_add_one x) x1)
    let K := chosenCut s S0 NP
    have L := intrinsic_cut s S0 NP
    have kg : K.g=ω^log ω x := by rw [L.1,sx,log_same_at_succ x nz]
    have kd : K.d=x+1-K.g := by
      have Q := congrArg (fun a : O => a-K.g) K.sum_eq
      rw [Ordinal.add_sub_cancel] at Q
      exact Q.trans (congrArg (fun a : O => a-K.g) sx)
    have F := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) s S0 NP
    let g := s.cut K.g K.gle
    let d := s.cut K.d K.dle
    change localCountableFix s=((localCountableFix g).total+(localCountableFix d).1,(localCountableFix d).2) at F
    by_cases P : IsAddPrincipal x
    · obtain ⟨e,ee⟩ := principal_eq_opow P.1 P.2
      have X : ω^log ω x=x := by rw [← ee,log_opow one_lt_omega0]
      have ge : K.g=x := kg.trans X
      have de : K.d=1 := by rw [kd,ge,Ordinal.add_sub_cancel]
      have q : g=t := state_eq R (ge.trans tx.symm)
      rw [F,q,local_kappa_one d de]
    · have tn : t.x≠0 := tx ▸ nz
      have tp : ¬IsAddPrincipal t.x := tx ▸ P
      let J := chosenCut t tn tp
      have IL := intrinsic_cut t tn tp
      have gj : K.g=J.g := by rw [kg,IL.1,tx]
      have dj : K.d=J.d+1 := by
        rw [kd,gj]
        have Q : x=J.g+J.d := tx.symm.trans J.sum_eq.symm
        conv_lhs => arg 1; arg 1; rw [Q]
        rw [add_assoc,Ordinal.add_sub_cancel]
      let g' := t.cut J.g J.gle
      let d' := t.cut J.d J.dle
      have ge : g=g' := state_eq R gj
      have dlt : J.d < x := (intrinsic_cut_children_lt t tn tp).2.trans_eq tx
      have DE := ih J.d dlt d d' dj rfl R J.dpos.ne'
      have F' := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) t tn tp
      change localCountableFix t=((localCountableFix g').total+(localCountableFix d').1,(localCountableFix d').2) at F'
      rw [F,F',ge,DE]
      simp only [Pair.total,add_assoc]

theorem scope_kappa_succ_exact {r : List O} (S : Scope r) {x : O} (N : x≠0)
    (B : x+1≤S.stack.cap) (I : x+1 < infOp S.stack.base) :
    fixedOps.kappa r (x+1)=(trackingPair r x).total+1 := by
  let s : State S.block := ⟨S.stack,x+1,S.legal,B,I⟩
  let t : State S.block := ⟨S.stack,x,S.legal,(lt_add_one x).le.trans B,(lt_add_one x).trans I⟩
  have R := local_kappa_succ_exact x s t rfl rfl rfl N
  have Es := public_pair_from_any_state s
  have Et := public_pair_from_any_state t
  change trackingPair S.stack.fullRefs (x+1)=localCountableFix s at Es
  change trackingPair S.stack.fullRefs x=localCountableFix t at Et
  rw [S.refs] at Es Et
  change (trackingPair r (x+1)).1=_
  rw [Es,Et]
  exact R

#print axioms local_kappa_succ_exact
#print axioms scope_kappa_succ_exact
end
end LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
