import LogicUnity.CrossRepo.DotWilkenHeightRestartIndex

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (Min1 IsLh)
open RnKappaRecursion RnCarlsonRow2Recurrence

private theorem restart_grid_power_nat {α : O} (ep : (ω:O)^α=α) (n : ℕ) :
    (α*(α+1))*((n+1:ℕ):O)=α*(α*((n+1:ℕ):O)+1) := by
  have a1 := (admissible_epsilon ep).1
  have absorb := (admissible_epsilon ep).2.2 1 a1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n.succ+1:ℕ):O)=((n+1:ℕ):O)+1 by exact Nat.cast_succ (n+1),mul_add_one,ih,
      ←mul_add,add_assoc,←add_assoc 1,absorb,mul_add_one]
    rw [mul_add_one α ((n+1:ℕ):O),←mul_add_one α (α*((n+1:ℕ):O)+α),add_assoc]

theorem relative_cycle_ordinal_index {α σ : O} (ep : (ω:O)^α=α)
    (n : ℕ) (σb : σ<α) :
    let η := α*((n+1:ℕ):O)+σ
    relativeIndex α (relRoot α (α*η))=
      Ordinal.lift.{1} (α*(α*((n+1:ℕ):O)+(σ-1))) := by
  let d := α*(α+1)
  let c := α*α
  let e := d*((n+1:ℕ):O)
  let r := d*(n:O)+c
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have a1 := (admissible_epsilon ep).1
  have Ed : e=α*(α*((n+1:ℕ):O)+1) := restart_grid_power_nat ep n
  obtain ⟨M,H,I⟩ := relative_critical_cycle_data ep n
  have root (x : O) (X : Min1 (rel1 α) x) : relRoot α x=x := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp fun h=>X _ h (relRoot_reaches _ _)
  have R := root r M
  have E0 : r=α*(α*((n+1:ℕ):O)) := by
    have G : e=r+α := by
      change d*((n+1:ℕ):O)=d*(n:O)+c+α
      rw [Nat.cast_succ,mul_add_one,add_assoc]
      exact congrArg (fun x : O=>d*(n:O)+x) (mul_add_one α α)
    have k (q : O) : (α*(α+1))*q=α*((α+1)*q) := mul_assoc _ _ _
    have Div : α∣r := by
      change α∣d*(n:O)+c
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)
    obtain ⟨j,J⟩ := Div
    rw [J,←mul_add_one,Ed] at G
    have Eq : α*((n+1:ℕ):O)+1=j+1 := mul_left_cancel₀ p.ne' G
    have Eq' : α*((n+1:ℕ):O)=j := (Order.succ_injective (by simpa only [Order.succ_eq_add_one] using Eq))
    rw [J,Eq']
  have I' : relativeIndex α r=Ordinal.lift.{1} (α*(α*((n+1:ℕ):O))) := by
    exact I.trans (congrArg (Ordinal.lift.{1}) (mul_assoc α α _))
  rcases eq_zero_or_pos σ with rfl|sp
  · simp only [Ordinal.zero_sub,add_zero]
    conv_lhs => rw [←E0,R]
    exact I'
  · let t := σ-1
    have De : e+α*t=α*(α*((n+1:ℕ):O)+σ) := by
      rw [Ed,←mul_add,add_assoc,Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 sp)]
    rcases eq_zero_or_pos t with t0|tp
    · have E : σ-1=0 := t0
      change relativeIndex α (relRoot α (α*(α*((n+1:ℕ):O)+σ)))=
        Ordinal.lift.{1} (α*(α*((n+1:ℕ):O)+(σ-1)))
      rw [←De,t0,mul_zero,add_zero,←relRoot_eq_of_first p H.1,R,E,add_zero,I']
    · have T : t≤α := (Ordinal.sub_le_self σ 1).trans σb.le
      have D : α∣e := Ed.symm ▸ dvd_mul_right _ _
      have W := relative_cycle_wall_mul_nat ep (n+1)
      have C := relative_index_after_grid_restart p D W (mul_pos p tp) (rel1_le H.1)
        M (fun x hx he=>no_old_root_in_component H hx he)
      have U := (relative_grid_restart_min1 p D W (mul_pos p tp)).2 (low_grid_is_minimum ep T)
      change relativeIndex α (relRoot α (α*(α*((n+1:ℕ):O)+σ)))=
        Ordinal.lift.{1} (α*(α*((n+1:ℕ):O)+t))
      rw [←De,root _ U,C,I',low_grid_exact_relative_index ep T,←Ordinal.lift_add,mul_add]

theorem wilken_rho_cycle_ordinal {α ξ σ : O} (ep : (ω:O)^α=α)
    (n : ℕ) (sb : σ<α) (E : logend ξ=α*((n+1:ℕ):O)+σ) :
    rhoOp (baseΩ α) ξ=α*(α*((n+1:ℕ):O)+(σ-1)) := by
  let v := α*((n+1:ℕ):O)
  have a1 := (admissible_epsilon ep).1
  have p := zero_lt_one.trans a1
  have wa : (ω:O)≤α := (Ordinal.opow_one (ω:O)).symm.trans_le
    (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone a1.le).trans_eq ep)
  have A : (ω:O)∣α := principal_dvd_of_le isPrincipal_add_omega0 Ordinal.omega0_pos.ne'
    (principal_of_eps ep) p.ne' wa
  have VD : (ω:O)∣v := dvd_mul_of_dvd_left A _
  have C1 : chi (baseΩ α) α=1 := (baseΩ_zero α) ▸ (chi_Omega0 (Ω:=baseΩ α))
  have C : chi (baseΩ α) v=1 := by
    change chi (baseΩ α) (α*((n+1:ℕ):O))=1
    rw [Nat.cast_succ,mul_add_one,chi_add (baseLadder (.inr ep)) _ p.ne',C1]
  obtain ⟨k,K⟩ := exists_lim_nat σ
  let lam := limPart σ
  have LD : (ω:O)∣lam := omega0_dvd_limPart σ
  change logend ξ=v+σ at E
  change σ=lam+(k:O) at K
  rcases eq_zero_or_pos lam with Z|pos
  · rw [Z,zero_add] at K
    have Q := rhoOp_eq (Ω:=baseΩ α) (k:=k) VD (E.trans (congrArg (v+·) K))
    rw [Q,C,baseΩ_zero,K,Ordinal.natCast_sub,Nat.cast_one]
  · have thin : lam<α := le_self_add.trans_eq K.symm |>.trans_lt sb
    have chi0 : chi (baseΩ α) (v+lam)=0 := by
      rw [chi_add (baseLadder (.inr ep)) _ pos.ne']
      exact chi_of_lt (by rwa [baseΩ_zero])
    have Q := rhoOp_eq (Ω:=baseΩ α) (k:=k) (dvd_add VD LD)
      (E.trans (by rw [K,add_assoc]))
    have lw : ω≤lam := Ordinal.le_of_dvd pos.ne' LD
    have A1 : 1+lam=lam := by
      rw [←Ordinal.add_sub_cancel_of_le lw,←add_assoc,Ordinal.one_add_omega0,
        Ordinal.add_sub_cancel_of_le lw]
    have ss : σ-1=σ := by
      have e : 1+σ=σ := by rw [K,←add_assoc,A1]
      nth_rw 1 [←e]
      exact Ordinal.add_sub_cancel _ _
    rw [Q,chi0,Nat.sub_zero,baseΩ_zero,ss,K,add_assoc]

#print axioms relative_cycle_ordinal_index
#print axioms wilken_rho_cycle_ordinal
end LogicUnity.CrossRepo.DotWilkenHeight
