import LogicUnity.CrossRepo.DotWilkenBridgeRepairedLowRho
import LogicUnity.CrossRepo.DotWilkenHeightCycleRho
namespace LogicUnity.CrossRepo.DotWilkenBridgeCycleKappa
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W82CountableBlockKappaDepth (Stack Pair Pair.total)
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W211KappaPrincipalRays (public_kappa_finite_ray public_same_principal_band_sum)
open DotWilkenBridgeLowKappaLinear DotWilkenBridgeEpsilonGridIdentity
noncomputable section

private theorem square_principal {a : O} (A : IsEps a) : IsAddPrincipal (a*a) :=
  eval_mul_principal (epsP₁₉ A) (epsP₁₉ A)

private theorem positive_square_mul_absorbs_base {a : O} (A : IsEps a) {n : O}
    (N : n≠0) : a+a*a*n=a*a*n := by
  have K : a < a*a := by simpa only [mul_one] using
    mul_lt_mul_of_pos_left (one_lt_of_eps A) (one_lt_of_eps A).pos
  exact principal_add_mul_absorb (square_principal A).1 K N

private theorem scope_valid {a x : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (C : x ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap)
    (I : x < infOp a) : ValidKappa [a] x :=
  .inr ⟨singletonScope a A (eps_first_sector_bho_inf H),by simp,.inl ⟨C,I⟩⟩

private theorem square_repeated_offset_ord {a : O} (A : IsEps a) (n : ℕ) :
    (a*a+a)*(n:O)+a*a=a*a*((n:O)+1) := by
  induction n with
  | zero => simp
  | succ n IH =>
    have p : a < a*a := by simpa only [mul_one] using
      mul_lt_mul_of_pos_left (one_lt_of_eps A) (one_lt_of_eps A).pos
    rw [Nat.cast_succ,mul_add_one,add_assoc,add_assoc,(square_principal A).1.add_eq_right p,
      ←add_assoc,IH,←mul_add_one]

theorem singleton_square_finite_ray {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (n : ℕ)
    (C : a*a*((n:O)+1) ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap) :
    trackingPair [a] (a*a*((n:O)+1))=(a*a*((n:O)+1),a) := by
  have p := (one_lt_of_eps A).pos
  have I := lt_infOp (.inr A)
  have ai := (epsMult₁₉ (opow_infOp (.inr A))).1 I I
  have nI := (by simpa only [Nat.cast_succ] using natCast_lt_omega0 n.succ :
    (n:O)+1 < ω).trans_le (omega0_le_of_opow_self (opow_infOp (.inr A)))
  have J := (epsMult₁₉ (opow_infOp (.inr A))).1 ai nI
  have V := public_kappa_finite_ray (square_principal A) n (scope_valid A H C J)
  have C0 : a*a ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap :=
    (le_mul_of_one_le_right zero_le (le_add_self : 1 ≤ (n:O)+1)).trans C
  rw [singleton_square_kappa_depth A H C0] at V
  change _=((a*a+a)*(n:O)+a*a,a) at V
  rwa [square_repeated_offset_ord A n] at V

theorem singleton_square_with_low_tail {a σ : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (σp : 0 < σ) (σa : σ < a) :
    ∀ n : ℕ, a*a*((n:O)+1)+a*σ ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap →
      (trackingPair [a] (a*a*((n:O)+1)+a*σ)).1=a*a*((n:O)+1)+a*(1+σ) ∧
        (trackingPair [a] (a*a*((n:O)+1)+a*σ)).2 < a := by
  let a2 := a*a
  have ap := (one_lt_of_eps A).pos
  have I := lt_infOp (.inr A)
  have em := (epsMult₁₉ (opow_infOp (.inr A))).1
  have ai := em I I
  have za : a*σ < a2 := mul_lt_mul_of_pos_left σa ap
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one]
    intro C
    have U : a2+a*σ < a2*ω :=
      ((add_lt_add_iff_left _).2 za).trans_le (by
        rw [←Ordinal.mul_two]; exact mul_le_mul_right (by simpa using (natCast_lt_omega0 2).le) _)
    have V := public_same_principal_band_sum (square_principal A) (mul_pos ap σp) U
      (scope_valid A H C ((principal_of_eps (opow_infOp (.inr A))) ai (za.trans ai)))
    obtain ⟨k,d⟩ := singleton_kappa_linear_low_grid A H σ σa (le_add_self.trans C)
    have K := singleton_square_kappa_depth A H (le_self_add.trans C)
    rw [V,K]
    refine ⟨?_,d⟩
    simp only [Pair.total,Prod.fst,k]
    rw [add_assoc,mul_add,mul_one]
  | succ n IH =>
    intro C
    let y := a2*((n:O)+1)+a*σ
    have coeff : (1:O)+((n:O)+1)=((n.succ:O)+1) := by
      rw [←add_assoc, show (1:O)+(n:O)=(n.succ:O) by
        rw [←Nat.cast_one,←Nat.cast_add]; congr 1; omega]
    have E : a2*((n.succ:O)+1)+a*σ = a2+y := by
      rw [←add_assoc,←coeff,mul_add,mul_one]
    have U : a2+y < a2*ω := by
      rw [←E]
      exact ((add_lt_add_iff_left _).2 za).trans_le (by
        rw [←mul_add_one]
        exact mul_le_mul_right (by simpa only [Nat.cast_succ] using (natCast_lt_omega0 n.succ.succ.succ).le) _)
    have inside : a2+y < infOp a := U.trans (em ai ((omega0_le_of_opow_self A).trans_lt I))
    have CC : a2+y ≤ (singletonScope a A (eps_first_sector_bho_inf H)).stack.cap := E ▸ C
    obtain ⟨κ,dp⟩ := IH (le_add_self.trans CC)
    have V := public_same_principal_band_sum (square_principal A)
      ((mul_pos ap σp).trans_le le_add_self) U (scope_valid A H CC inside)
    have K := singleton_square_kappa_depth A H (le_self_add.trans CC)
    rw [E,V,K]
    refine ⟨?_,dp⟩
    change a2+a+(trackingPair [a] y).1=a2*((n.succ:O)+1)+a*(1+σ)
    rw [κ,add_assoc,←add_assoc a,positive_square_mul_absorbs_base A (lt_add_one _).bot_lt.ne',
      ←add_assoc,←coeff,mul_add,mul_one]
    simp [a2,mul_add,mul_one,add_assoc]


open Wilken2021W37FullLocalNu (queried dualAt depthOffset)
open Wilken2021W85ReferenceStackRealization (nu_query_scope)
open DotWilkenBridgeNuRayReduction (fixedOffset)

private theorem chi_of_logend_in_domain {a g : O} (A : IsEps a)
    (G : g < oneInf (baseΩ a)) :
    chiExt (baseΩ a) g=chi (baseΩ a) (logend g) := by
  rw [chiExt_of_ne G.ne]
  by_cases N : g=0
  · subst g; simp [logend]
  have E := opow_logend N
  change (ω:O)^logend g=tEnd g at E
  have L0 := baseLadder (.inr A)
  have L : logend g < baseΩ a 1 := by
    exact ((right_le_opow _ one_lt_omega0).trans_eq E).trans_lt
      (((tEnd_le N).trans_lt G).trans (infOp_lt_baseΩ_one (.inr A)))
  rw [chi_tEnd L0 N,←E,chi_opow L0 (show ω^(baseΩ a 0)=baseΩ a 0 by rw [baseΩ_zero]; exact A) L]

theorem fixed_offset_first_cycles {a g : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (G : g < muBase 1 a)
    (L : logend g < a*ω) :
    (∃ v < a, fixedOffset a g=a*logend g+v ∧ dualAt a g=1) ∨
      (fixedOffset a g=a*logend g+a ∧ dualAt a g=0) := by
  have a1 := one_lt_of_eps A
  have ap := a1.pos
  have ai := eps_first_sector_bho_inf H
  let S := singletonScope a A ai
  have SM : S.stack.μ=muBase 1 a := singleton_scope_mu A ai
  have gi := G.trans (evalMuBounds (.inl rfl : IsE1 (1:O)) A a1 ai).2
  have χ := chi_of_logend_in_domain A gi
  obtain ⟨C,_⟩ := nu_query_scope S.legal (SM.symm ▸ G)
  change queried a g ≤ S.stack.cap at C
  have da := (Ordinal.lt_mul_iff_div_lt ap.ne').1 L
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 da
  let σ := logend g%a
  have D : logend g=a*(n:O)+σ := by
    rw [←N]
    exact (Ordinal.div_add_mod _ _).symm
  have sb : σ < a := Ordinal.mod_lt _ ap.ne'
  cases n with
  | zero =>
    have low : logend g < a := by rw [D,Nat.cast_zero,mul_zero,zero_add]; exact sb
    have E : queried a g=a*logend g := by
      rw [queried,rhoExt_of_ne gi.ne]
      exact DotWilkenHeight.wilken_rho_at_low_exponent A low.le
    rw [E] at C
    obtain ⟨k,depth⟩ := singleton_kappa_linear_low_grid A H _ low C
    have ch : chi (baseΩ a) (logend g)=0 := chi_of_lt (by rwa [baseΩ_zero])
    exact .inl ⟨_,depth,by simp only [fixedOffset,depthOffset,E,k],by simp [dualAt,χ,ch]⟩
  | succ n =>
    have DD : logend g=a*((n+1:ℕ):O)+σ := D
    have E : queried a g=a*(a*((n+1:ℕ):O)+(σ-1)) := by
      rw [queried,rhoExt_of_ne gi.ne]
      exact DotWilkenHeight.wilken_rho_cycle_ordinal A n sb DD
    rw [E] at C
    have χa : chi (baseΩ a) a=1 := by
      rw [←baseΩ_zero a]; exact chi_Omega0
    by_cases s0 : σ=0
    · have ch : chi (baseΩ a) (logend g)=1 := by
        rw [DD,s0,add_zero,Nat.cast_succ,mul_add_one,chi_add (baseLadder (.inr A)) _ ap.ne',χa]
      have E' : queried a g=a*a*((n+1:ℕ):O) := by rw [E,s0,Ordinal.zero_sub,add_zero,←mul_assoc]
      have C' : a*a*((n+1:ℕ):O) ≤ S.stack.cap := by
        simpa only [s0,Ordinal.zero_sub,add_zero,←mul_assoc] using C
      have v := singleton_square_finite_ray A H n C'
      right
      refine ⟨?_,by simp [dualAt,χ,ch]⟩
      have v' : trackingPair [a] (a*a*((n+1:ℕ):O))=(a*a*((n+1:ℕ):O),a) := by
        simpa only [Nat.cast_succ] using v
      rw [fixedOffset,depthOffset,E',v',DD,s0,add_zero,←mul_assoc]
    · have ch : chi (baseΩ a) (logend g)=0 := by
        rw [DD,chi_add (baseLadder (.inr A)) _ s0]
        exact chi_of_lt (by rwa [baseΩ_zero])
      have one : (1:O) ≤ σ := Order.one_le_iff_ne_zero.2 s0
      have rem : 1+(σ-1)=σ := Ordinal.add_sub_cancel_of_le one
      by_cases e : σ-1=0
      · have ss : σ=1 := by simpa [e] using rem.symm
        have E' : queried a g=a*a*((n+1:ℕ):O) := by rw [E,e,add_zero,←mul_assoc]
        have C' : a*a*((n+1:ℕ):O) ≤ S.stack.cap := by
          simpa only [e,add_zero,←mul_assoc] using C
        have v := singleton_square_finite_ray A H n C'
        refine .inl ⟨0,ap,?_,by simp [dualAt,χ,ch]⟩
        have v' : trackingPair [a] (a*a*((n+1:ℕ):O))=(a*a*((n+1:ℕ):O),a) := by
          simpa only [Nat.cast_succ] using v
        rw [fixedOffset,depthOffset,E',v',DD,ss,mul_add,mul_one,←mul_assoc,add_zero]
      · have r : σ-1 < a := (Ordinal.sub_le_self _ _).trans_lt sb
        have E' : queried a g=a*a*((n+1:ℕ):O)+a*(σ-1) := by rw [E,mul_add,←mul_assoc]
        have C' : a*a*((n+1:ℕ):O)+a*(σ-1) ≤ S.stack.cap := by
          simpa only [mul_add,←mul_assoc] using C
        obtain ⟨v,W⟩ := singleton_square_with_low_tail A H (pos_iff_ne_zero.2 e) r n C'
        refine .inl ⟨_,W,?_,by simp [dualAt,χ,ch]⟩
        have v' : (trackingPair [a] (a*a*((n+1:ℕ):O)+a*(σ-1))).1=
            a*a*((n+1:ℕ):O)+a*(1+(σ-1)) := by
          simpa only [Nat.cast_succ] using v
        have E'' : a*logend g=a*a*((n+1:ℕ):O)+a*σ := by
          rw [DD,mul_add,←mul_assoc]
        rw [fixedOffset,depthOffset,E',v',rem,E'']
        simp only [Nat.cast_succ]

#print axioms fixed_offset_first_cycles
#print axioms singleton_square_with_low_tail
#print axioms singleton_square_finite_ray
end
end LogicUnity.CrossRepo.DotWilkenBridgeCycleKappa
