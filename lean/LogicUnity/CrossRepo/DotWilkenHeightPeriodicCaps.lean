import LogicUnity.CrossRepo.DotWilkenHeightRelativePeriod

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one answer_add_closed)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (Min1 IsLh Wall)
open RnCarlsonRecurrence (nat_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two)

private theorem div_omega_finite_form {γ : O} (n : ℕ) (g : γ<ω*(n:O)) :
    ∃ m<n, ∃ k : ℕ, γ=ω*(m:O)+(k:O) := by
  have Q := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_pos.ne').1 g
  obtain ⟨m,E⟩ := Ordinal.lt_omega0.1 (Q.trans (Ordinal.natCast_lt_omega0 n))
  rw [E] at Q
  obtain ⟨k,K⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt γ Ordinal.omega0_pos.ne')
  exact ⟨m,by exact_mod_cast Q,k,(Ordinal.div_add_mod γ ω).symm.trans (by rw [E,K])⟩

theorem periodic_powerCap {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ) :
    (0<n → (ω:O)^(ω*(n:O))≤muVal rows α → limitPowerCut rows α (ω*(n:O))=α*(ω*(n:O))) ∧
    (∀ k : ℕ, (ω:O)^(ω*(n:O)+(k:O))<muVal rows α →
      powerCap rows α (ω*(n:O)+(k:O))=α*(ω*(n:O)+(k:O)+1)) := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,zero_add]
      refine ⟨fun f=>False.elim (lt_irrefl _ f),?_⟩
      intro k K
      unfold powerCap powerWidthIdx
      rw [finite_power_width_law hR aa ep k K,Ordinal.mul_div_cancel _ kp.ne']
    | succ n =>
      let ζ := ω*((n+1:ℕ):O)
      have ζL : Order.IsSuccLimit ζ := Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
        (by exact_mod_cast Nat.zero_lt_succ n)
      have cut (top : (ω:O)^ζ≤muVal rows α) :
          limitPowerCut rows α ζ=α*ζ := by
        unfold limitPowerCut
        congr 1
        let f := fun g : Set.Iio ζ => powerWidthIdx rows α g.val
        change (⨆ g, f g)=ζ
        have F (g : Set.Iio ζ) : f g=g.val+1 := by
          obtain ⟨m,mn,k,E⟩ := div_omega_finite_form (n+1) g.2
          have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g.2).trans_le top
          change powerWidthIdx rows α g.val=_
          apply mul_left_cancel₀ a0.ne'
          change powerCap rows α g.val=_
          rw [E]
          exact (ih m mn).2 k (E ▸ nt)
        refine le_antisymm (Ordinal.iSup_le fun g=>(F g).trans_le (ζL.add_one_lt g.2).le) ?_
        apply le_of_forall_lt
        intro x xl
        let g : Set.Iio ζ := ⟨x,xl⟩
        exact ((lt_add_one x).trans_eq (F g).symm).trans_le (Ordinal.le_iSup f g)
      refine ⟨fun _=>cut,?_⟩
      intro k H
      change (ω:O)^(ζ+(k:O))<muVal rows α at H
      have nt := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
        (show ζ≤ζ+(k:O) from le_self_add)).trans_lt H
      have ⟨M,E,_⟩ := relative_omega_period a1 (relative_omega_finite_periods a1 n)
      rw [←mul_add_one,←Nat.cast_succ] at M E
      change Min1 (rel1 α) (α*ζ) at M
      change IsLh (rel1 α) (α*ζ) (α*ζ+1) at E
      obtain ⟨e,_,R,_,_,noG⟩ := native_power_limit_cap hR aa ep ζL nt
      rw [cut nt.le] at R
      have root : relRoot α (α*ζ)=α*ζ := by
        apply le_antisymm (rel1_le (relRoot_reaches _ _))
        exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
      rw [root] at R
      have eE : e=α*ζ+1 := (E.2 R.1).antisymm (R.2 E.1)
      have no : ¬∃ j,e=α*(j+1) := by
        rintro ⟨j,J⟩
        have K := eE.symm.trans J
        have lt := (mul_lt_mul_iff_right₀ a0).1 ((lt_add_one (α*ζ)).trans_eq K)
        have le := (mul_le_mul_iff_right₀ a0).2 (Order.add_one_le_of_lt lt)
        have u : α*ζ+1<α*(ζ+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 a1
        exact u.not_ge (le.trans_eq K.symm)
      have base : powerCap rows α ζ=α*(ζ+1) := by
        rw [noG no,eE,add_assoc,mul_add_one]
        congr 1
        have P : IsPrincipal (·+·) α := ep ▸ Ordinal.isPrincipal_add_omega0_opow α
        exact P.add_eq_right a1
      change powerCap rows α (ζ+(k:O))=_
      rw [cap_finite_tail hR aa ep k H,base,←mul_add]
      have F : 1+(k:O)=(k:O)+1 := by rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm 1 k]
      rw [add_assoc ζ, F,←add_assoc ζ]

theorem sparse_barrier_finite_omega_multiples {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ) (pos : 0<n)
    (top : (ω:O)^(ω*(n:O))≤muVal rows α) :
    let ζ := ω*(n:O)
    Min1 (rel1 α) (α*ζ+1+1) ∧
      Ordinal.lift.{1} (α*ζ)<relativeIndex α (α*ζ+1+1) := by
  let ζ := ω*(n:O)
  have a1 := (admissible_epsilon ep).1
  have ζL : Order.IsSuccLimit ζ :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by exact_mod_cast pos)
  have I := limitPowerCut_index hR aa ep ζL top fun γ g =>
    native_power_root_sandwich hR aa ep
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_le top)
  rw [(periodic_powerCap hR aa ep n).1 pos top] at I
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ⟨M,_,W⟩ := relative_omega_period a1 (relative_omega_finite_periods a1 m)
  rw [←mul_add_one,←Nat.cast_succ] at M W
  exact ⟨fun z zl => W _ (Order.le_of_lt_succ zl) _ (lt_add_one _),
    I ▸ relativeIndex_strict ((lt_add_one _).trans (lt_add_one _)) M⟩

#print axioms periodic_powerCap
#print axioms sparse_barrier_finite_omega_multiples
end LogicUnity.CrossRepo.DotWilkenHeight
