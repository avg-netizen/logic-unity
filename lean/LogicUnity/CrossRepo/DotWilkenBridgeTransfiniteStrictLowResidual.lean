import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
import LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth
import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictLowResidual
open Ordinal Order Set OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open Wilken2021
open Wilken2021W26PrincipalComponents (kappaPrincipal)
open Wilken2021W82CountableBlockKappaDepth Wilken2021W84CorrectedGlobalKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa Wilken2021W197PublicScopeProjection
open Wilken2021W177CriticalKappaEvaluation
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W99UniformFiniteKappaTail (global_nat)
open Wilken2021W40ReferencePolicy (reference_policy)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor)
open DotWilkenBridgeTransfiniteStrictArithmetic DotWilkenBridgeTransfiniteStrictNative
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeStrictRoomOvershootSolved
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open Wilken2021W102IntrinsicCountableAdditiveCut (intrinsic_additive_cut)
open private principal_eps0 log_lt_eps0 from LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth
noncomputable section
set_option maxHeartbeats 2500000

local notation "K₀" => Wilken2021W30InitialKappaDepth.kappaDepth

theorem unit_state_small_principal_first {x : O} (B : x<ε₀) (X : IsAddPrincipal x) :
    paperGlobalPrincipal x=kappaPrincipal x := by
  have XI : x < upsilon 1 := by rw [upsilon_one]; exact B.trans (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le)
  have S : upsilonSeg x=(0,0) := upsilonSeg_eq_zero_iff.2 XI
  have N : x∉range upsilon := by
    rintro ⟨i,rfl⟩
    have I := upsilon_strictMono.lt_iff_lt.1 XI
    rw [Order.lt_one_iff.1 I,upsilon_zero] at X
    exact X.2 rfl
  rw [paperGlobalPrincipal,if_neg N,S]
  rfl

theorem unit_state_below_eps0_matches_initial_recursion
    {R : Rows} (hR : presents (·≤2) false R) :
    ∀ x : O,x<ε₀→∀ s : State primaryBlock,s.stack=.unit→s.x=x→
      localCountableFix s=K₀ x := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x IH =>
    intro XE s SU SX
    have SX₁ : s.x < (ω₁:O) := (SX.trans_lt XE).trans
      ((Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le).trans
        (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)))
    have B : s.stack.base=1 := by rw [SU]; exact primary_floor
    have Full : s.stack.fullRefs=[] := by rw [SU]; simp [Stack.fullRefs,Stack.refs,primaryBlock,segPrefix]
    have GX := virtual_state_is_global s SU SX₁
    by_cases XZ : x=0
    · rw [GX,globalFix.eq_def,dif_pos (SX.trans XZ),XZ,Wilken2021W30InitialKappaDepth.kappaDepth_zero]
    by_cases P : IsAddPrincipal x
    · by_cases X1 : x=1
      · have SX1 : s.x=1 := SX.trans X1
        have L : K₀ (1:O)=(1,0) := by
          have V := Wilken2021W30InitialKappaDepth.kappaDepth_principal (X1 ▸ P) (X1 ▸ XE)
          rw [log_one_right,Wilken2021W30InitialKappaDepth.kappaDepth_zero,
            principal_eps0 (X1 ▸ P) (X1 ▸ XE)] at V
          simpa only [Prod.fst,Prod.snd,add_zero] using V
        have K (y : O) (Y : y < (ω₁:O)) (E : y=1) : globalFix y Y=(1,0) := by
          subst y
          simpa only [Nat.cast_one] using global_nat 1 (by simpa only [Nat.cast_one] using Y)
        have Z := K s.x SX₁ SX1
        rw [GX,Z,X1,L]
      have A1 : 1 < x := (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 XZ)).lt_of_ne (Ne.symm X1)
      have Q := log_lt_eps0 P XE
      have EP : ¬IsEps s.x := fun E=>XE.not_ge (epsilon_zero_le_of_omega0_opow_le
        (show (ω:O)^x≤x from SX ▸ E.le))
      have H : IsAddPrincipal s.x := SX.symm ▸ P
      have U : s.stack.base < s.x := by rw [B,SX]; exact A1
      let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
        (s.stack.baseE s.legal) (s.stack.countable_base s.legal) U s.inside H EP
      have T : (s.cut _ J.1).x=log ω x := by
        change log ω (s.x/s.stack.base)=log ω x
        rw [B,SX,Ordinal.div_one]
      have D := IH (log ω x) Q (Q.trans XE) (s.cut _ J.1) SU T
      rw [Wilken2021W30InitialKappaDepth.kappaDepth_principal P XE]
      have V := fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2) s H U EP
      change localCountableFix s=(first s (principalκ s),(localCountableFix (s.cut _ J.1)).total) at V
      rw [V,D,first,if_pos ⟨Full,H⟩,SX,unit_state_small_principal_first XE P]
    · have N : ¬ IsAddPrincipal s.x := fun Q=>P (SX ▸ Q)
      have Z : s.x≠0 := fun E=>XZ (SX.symm.trans E)
      let C := chosenCut s Z N
      have Sum : C.g+C.d=x := C.sum_eq.trans SX
      have CG : C.g < x := (lt_add_of_pos_right _ C.dpos).trans_eq Sum
      have DL : C.d < x := by
        refine C.dle.lt_of_ne (fun Eq=>?_) |>.trans_eq SX
        let p := (ω:O)^(log ω s.x)
        have G : C.g=p := (intrinsic_additive_cut s Z N).1
        have P0 : p≠0 := opow_ne_zero _ omega0_pos.ne'
        have W : p+s.x=s.x :=
          (congrArg₂ (·+·) G.symm Eq.symm).trans C.sum_eq
        have H0 : s.x < p*ω := by
          rw [←opow_add_one]
          exact ((log_eq_iff one_lt_omega0 Z _).1 (rfl : log ω s.x=log ω s.x)).2
        obtain ⟨n,NE⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt P0).1 H0)
        let t := s.x%p
        have A : p+s.x=p*(1+(s.x/p))+t := by
          conv_lhs => rw [←Ordinal.div_add_mod s.x p]
          rw [←add_assoc,mul_add,mul_one]
        have E : (p+s.x)/p=1+s.x/p := by
          rw [A,Ordinal.mul_add_div _ P0,Ordinal.div_eq_zero_of_lt (Ordinal.mod_lt _ P0),add_zero]
        have D : (1:O)+(n:O)=(n:O) :=
          by simpa only [NE] using E.symm.trans (congrArg (·/p) W)
        have NN : 1+n=n := by exact_mod_cast D
        omega
      have A := IH C.g CG (CG.trans XE) (s.cut C.g C.gle) SU rfl
      have D := IH C.d DL (DL.trans XE) (s.cut C.d C.dle) SU rfl
      have F := fixed_sum (fun y h=>(globalFix y (h.trans primaryBlock.small)).2) s Z N
      change localCountableFix s=((localCountableFix (s.cut C.g C.gle)).total+
        (localCountableFix (s.cut C.d C.dle)).1,(localCountableFix (s.cut C.d C.dle)).2) at F
      rw [F,A,D,←Sum,Wilken2021W30InitialKappaDepth.arbitrary_initial_cut hR (by rwa [Sum]) C.dpos]

theorem native_repaired_wall_below_epsilon_zero {R : Rows} (hR : presents (·≤2) false R)
    {x : O} (XE : x<ε₀) : lhVal x=(trackingPair [] x).total := by
  have H : x < infOp 1 := XE.trans (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le)
  have XC : x < (ω₁:O) := H.trans
    (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  let s : State primaryBlock :=
    ⟨.unit,x,trivial,by change x ≤ infOp primaryBlock.floor; rw [primary_floor]; exact H.le,
      by change x < infOp primaryBlock.floor; rw [primary_floor]; exact H⟩
  have U := virtual_state_is_global s rfl XC
  have W := unit_state_below_eps0_matches_initial_recursion hR x XE s rfl rfl
  rw [trackingPair,if_pos rfl,dif_pos XC,←U,W]
  exact (Wilken2021W30InitialKappaDepth.complete_initial_agreement hR XE).2.symm

theorem transfinite_strict_full_agreement_for_low_residual {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (C : strictBranch i < secondCoefficientPoint)
    (I : logend i<ε₀) :
    let a := strictBranch i
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  obtain ⟨K,M,N⟩ := transfinite_strict_common_kappa_mu_nu hR C
  exact ⟨K,M,N,(transfinite_strict_wall_iff_smaller_residual hR C).2
    (native_repaired_wall_below_epsilon_zero hR I)⟩

section Numeric
open R1Calculator
private def uOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def uTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def uOmegaSq : NONote := ⟨.oadd uTwo.val 1 .zero, by decide⟩
private def uOmegaSqTwo : NONote := ⟨.oadd uTwo.val 1 uTwo.val, by decide⟩
theorem residual_one_endpoint : endpoint uOne.val=uOne.val := by decide
theorem residual_one_interval : intervalCheck uOne uTwo=false := by decide
theorem residual_squared_endpoint : endpoint uOmegaSq.val=uOmegaSqTwo.val := by decide
theorem residual_squared_interval : intervalCheck uOmegaSq uOmegaSqTwo=true := by decide
end Numeric

#print axioms residual_one_endpoint
#print axioms residual_one_interval
#print axioms residual_squared_endpoint
#print axioms residual_squared_interval
#print axioms native_repaired_wall_below_epsilon_zero
#print axioms transfinite_strict_full_agreement_for_low_residual
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictLowResidual
