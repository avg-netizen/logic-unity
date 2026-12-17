import LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
import LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth

namespace LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (kappaPrincipal kappaCut localKappaPrincipal)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal rootState)
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock (mu_data)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section

private theorem I1 : (1:O) < infOp 1 := lt_infOp (.inl rfl)
private theorem one_seg : upsilonSeg (1:O)=(0,0) :=
  upsilonSeg_eq_zero_iff.2 (I1.trans_eq upsilon_one.symm)
private theorem one_not_root : (1:O) ∉ range upsilon := by
  rintro ⟨l,e⟩
  by_cases z : l=0
  · simp [z,upsilon_zero] at e
  · exact (one_lt_of_eps (upsilon_eps l z)).ne e.symm

private theorem ev_one : LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO [1]=1 := by
  have T : tsExt (1:O)=[1] := by
    unfold tsExt
    rw [one_seg]
    simp [upsilon_zero,tsBase,tsAt,tsBase_self]
  exact T ▸ (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _
    ⟨isPrincipal_add_one,one_ne_zero⟩

private theorem paper_one : paperGlobalPrincipal (1:O)=1 := by
  unfold paperGlobalPrincipal kappaPrincipal
  simp [one_seg,segPrefix,ev_one]

private theorem principal_one_scope {C : Block} (s : State C) (h : s.x=1) : principalκ s=1 := by
  rw [principalκ,h]
  split
  · simp [kappaPrincipal,one_seg,segPrefix,ev_one]
  · have M : ¬(evalLast (segPrefix C.limit C.width++s.stack.refs) < (1:O) ∧ s.stack.refs≠[]) := by
      rcases s with ⟨r,x,ok,cap,inI⟩
      cases r with
      | unit => simp [Stack.refs]
      | push r a =>
        have le := (Stack.push r a).base_one_le ok
        change 1 ≤ a at le
        simp [Stack.refs,evalLast,List.getLast?_append,le.not_gt]
    have H : ¬ 1+upsilon (C.limit+(C.width:O)) < (1:O) := (show (1:O)≤1+upsilon (C.limit+(C.width:O)) from le_self_add).not_gt
    have q : kappaCut C.limit C.width s.stack.refs 1=[] := by
      unfold kappaCut
      rw [if_neg M,if_neg H,one_seg]
    simp [localKappaPrincipal,q,ev_one]

private theorem fixed_one {C : Block} (d : (x : O) → x < C.floor → O)
    (s : State C) (h : s.x=1) : localFix d s=(1,0) := by
  have p : IsAddPrincipal (1:O) := ⟨isPrincipal_add_one,one_ne_zero⟩
  rw [localFix_unfold,repairedBody,body]
  simp [selectPlan,h,p,first,principal_one_scope s h,paper_one]

private theorem finite_principal_one {x : O} (p : IsAddPrincipal x) (h : x < ω) : x=1 := by
  obtain ⟨e,rfl⟩ := principal_eq_opow p.1 p.2
  have a : e < 1 := (opow_lt_opow_iff_right one_lt_omega0).1 (h.trans_eq (opow_one _).symm)
  rw [Order.lt_one_iff.mp a,opow_zero]

theorem fixed_nat {C : Block} (d : (x : O) → x < C.floor → O) (n : ℕ) (s : State C)
    (h : s.x=(n:O)) : localFix d s=((n:O),0) := by
  induction n generalizing s with
  | zero =>
    have e : s.x=0 := by simpa using h
    rw [localFix_unfold,repairedBody,body]
    simp [first,selectPlan,e,IsAddPrincipal]
  | succ n ih =>
    cases n with
    | zero => simpa using fixed_one d s (by simpa using h)
    | succ n =>
      have z : s.x≠0 := by rw [h]; simp
      have prime : ¬ IsAddPrincipal s.x := by
        intro p
        have e := finite_principal_one p (h.symm ▸ natCast_lt_omega0 _)
        have E0 : (((n+1+1:ℕ):O))=((1:ℕ):O) := h.symm.trans (e.trans Nat.cast_one.symm)
        have E := Nat.cast_inj.1 E0
        omega
      let K := chosenCut s z prime
      have G : K.g=1 := finite_principal_one K.principal (K.gle.trans_lt (h.symm ▸ natCast_lt_omega0 _))
      have eq : (1:O)+(n+1:ℕ)=((n+1+1:ℕ):O) := by
        rw [← Nat.cast_one,← Nat.cast_add]
        congr 1
        omega
      have D : K.d=(n+1:ℕ) := by
        have sum : 1+K.d=((n+1+1:ℕ):O) := (congrArg (·+K.d) G).symm.trans (K.sum_eq.trans h)
        exact add_left_cancel (sum.trans eq.symm)
      rw [fixed_sum d s z prime]
      change ((localFix d (s.cut K.g K.gle)).total+(localFix d (s.cut K.d K.dle)).1,
        (localFix d (s.cut K.d K.dle)).2)=_
      rw [fixed_one d _ G,ih _ D]
      simpa only [Pair.total,add_zero] using (congrArg (fun x : O => (x,(0:O))) eq)

private theorem cap_ge_omega {C : Block} {r : Stack C} (h : r.Legal) : ω ≤ r.cap := by
  cases r with
  | unit => exact omega0_le_of_opow_self (opow_infOp C.floorE)
  | push p a =>
    let s : State C := ⟨p,a,h.1,h.2.2.2.2.2,h.2.2.2.1⟩
    have b := (mu_data s h.2.1 h.2.2.1).2.2.2.1
    exact (omega0_le_of_opow_self h.2.1).trans b

theorem scope_nat {r : List O} (S : Scope r) (n : ℕ) :
    scopeFix S (n:O)=((n:O),0) := by
  have h : (n:O) ≤ S.stack.cap := (natCast_lt_omega0 n).le.trans (cap_ge_omega S.legal)
  have p : (n:O) < infOp S.stack.base :=
    (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self (opow_infOp (S.stack.baseE S.legal)))
  rw [scopeFix,dif_pos ⟨h,p⟩,localCountableFix]
  exact fixed_nat _ n _ rfl

theorem global_nat (n : ℕ) (h : (n:O) < ω₁) : globalFix (n:O) h=((n:O),0) := by
  cases n with
  | zero => rw [globalFix.eq_def]; simp
  | succ n =>
    rw [globalFix_unfold h (by simp),localCountableFix]
    exact fixed_nat _ _ _ rfl

theorem tracking_finite_kappa {r : List O} (S : Scope r) (n : ℕ) (h : (n:O) < ω₁) :
    fixedOps.kappa r (n:O)=(n:O) := by
  change (trackingPair r (n:O)).1=_
  by_cases z : r=[]
  · subst r
    simp [trackingPair,h,global_nat]
  · rw [trackingPair,if_neg z,dif_pos (show Nonempty (Scope r) from ⟨S⟩)]
    rw [scope_nat]

section Numeric
open R1Calculator
private def two : NONote := ⟨.oadd .zero 2 .zero,by decide⟩
private def three : NONote := ⟨.oadd .zero 3 .zero,by decide⟩
theorem numeric_two_endpoint : endpoint two.val=two.val := by decide
theorem numeric_two_three_gap : intervalCheck two three=false := by decide
end Numeric

end
end LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
#print axioms fixed_nat
#print axioms scope_nat
#print axioms global_nat
#print axioms tracking_finite_kappa
#print axioms numeric_two_endpoint
#print axioms numeric_two_three_gap
