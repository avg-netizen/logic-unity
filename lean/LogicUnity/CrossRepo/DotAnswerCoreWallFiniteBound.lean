import LogicUnity.CrossRepo.DotAnswerCoreWallFiniteNu
import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure

/-! A finite-exponent bound for native epsilon-indexed components. If the
`ν` index is below ω^ω and the component starts below A, its wall is below A.
Unlike lower bounds on indices, this bounds the actual native component. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Proofs.N61 (canonicalAnswer)
open RnKappaRecursion
open RnCarlsonRow2Recurrence
open RnCoreBoundEpsilonClosure (canonicalAnswer_two_mul_lt)
open RnCarlsonRecurrence (exists_add_opow_last addIndecomp_opow_omega
  opow_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two nat_lt_canonicalAnswer_two)

theorem finite_width_bound {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α<A) (he : (ω:O)^α=α) (n : ℕ) :
    ∀ ξ < (ω:O)^((n+1:ℕ):O), ξ ≤ muVal rows α →
      lh2 rows (nuVal rows α ξ) ≤ nuVal rows α ξ + kappaVal rows α*(n:O) := by
  obtain ⟨α1,αi⟩ := admissible_epsilon he
  have short {ξ : O} (s : ξ=0 ∨ ∃ η, ξ=η+1) (hξ : ξ≤muVal rows α) :
      lh2 rows (nuVal rows α ξ)=nuVal rows α ξ := by
    rcases s with rfl|⟨η,rfl⟩
    · rw [lh2_nuVal_zero hR α1 hα αi,nuVal_zero hR α1 hα αi]
    · exact lh2_nuVal_succ_eq_self hR α1 hα αi ((lt_add_one _).trans_le hξ)
  induction n with
  | zero =>
    intro ξ hξ hμ
    have t : ξ<ω := by simpa using hξ
    obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp t
    have e : lh2 rows (nuVal rows α (j:O))=nuVal rows α (j:O) := by
      cases j with
      | zero => exact short (.inl rfl) hμ
      | succ j => exact short (.inr ⟨j,Nat.cast_succ j⟩) hμ
    simpa using e.le
  | succ n ih =>
    intro ξ hξ hμ
    rcases eq_zero_or_pos ξ with rfl|p
    · exact (short (.inl rfl) hμ).le.trans le_self_add
    obtain ⟨γ,β,shape,hpow⟩ := exists_add_opow_last ξ p
    by_cases βz : β=0
    · exact (short (.inr ⟨γ,by simpa [βz] using shape⟩) hμ).le.trans le_self_add
    let τ : O := ω^β
    have tp : 0<τ := Ordinal.opow_pos _ Ordinal.omega0_pos
    have tg : γ<ξ := by rw [shape]; exact lt_add_of_pos_right _ tp
    have τμ : τ≤muVal rows α := hpow.trans hμ
    have betalt : β < ((n+1:ℕ):O)+1 := by
      have lt := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp (hpow.trans_lt hξ)
      convert lt using 1
      exact (Nat.cast_succ (n+1)).symm
    have τtop : τ ≤ (ω:O)^((n+1:ℕ):O) :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (Order.lt_add_one_iff.mp betalt)
    have core : lh2 rows (nuVal rows α τ) ≤ nuVal rows α τ + kappaVal rows α * ((n+1:ℕ):O) := by
      rcases τtop.lt_or_eq with l|e
      · exact (ih τ l τμ).trans
          ((add_le_add_iff_left _).mpr (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _))
      · exact reflected_width_step hR hα he τμ n (fun ζ l => ih ζ (l.trans_eq e) (l.le.trans τμ))
    have t1 : (1:O)<τ := by
      rw [← Ordinal.opow_zero ω]
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (pos_iff_ne_zero.mpr βz)
    have aτ : 1+τ=τ := (addIndecomp_opow_omega β).2 1 t1
    have s : (γ+1)+τ=ξ := by rw [add_assoc,aτ,shape]
    have hk : γ<muVal rows α := tg.trans_le hμ
    have ns := nuVal_add_succ hR α1 hα αi hk τμ
    have ls := lh2_nuVal_add_succ hR α1 hα αi hk τμ
    rw [s] at ns ls
    rw [ls,ns,add_assoc]
    exact (add_le_add_iff_left _).mpr core

theorem finite_index_position_bound {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α<A) (he : (ω:O)^α=α) (n : ℕ)
    (hm : muVal rows α < (ω:O)^((n+1:ℕ):O)) :
    ∀ ξ ≤ muVal rows α,
      nuVal rows α ξ ≤ kappaVal rows α + (kappaVal rows α*((n+1:ℕ):O))*ξ := by
  obtain ⟨α1,αi⟩ := admissible_epsilon he
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro h
    simp [nuVal_zero hR α1 hα αi]
  | add_one j ih =>
    intro h
    have jμ := (lt_add_one j).trans_le h
    rw [nuVal_succ_eq_lh2_add_kappa hR α1 hα αi jμ,mul_add_one,←add_assoc]
    have bd := (finite_width_bound hR hα he n j (jμ.trans hm) jμ.le)
    have one : (kappaVal rows α * (n:O))+kappaVal rows α =
      kappaVal rows α * ((n+1:ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
    have eq := add_le_add_left bd (kappaVal rows α)
    rw [add_assoc,one] at eq
    exact eq.trans (add_le_add_left (ih jμ.le) _)
  | limit L hL ih =>
    intro h
    rw [nuVal_isLimit_eq_iSup hR α1 hα αi hL h]
    exact Ordinal.iSup_le fun a =>
      (ih a.1 a.2 (a.2.le.trans h)).trans
        ((add_le_add_iff_left _).mpr (mul_le_mul_right a.2.le _))

theorem answer_add_closed {x y : O} (hx : x<A) (hy : y<A) : x+y<A := by
  calc x+y < x+A := (add_lt_add_iff_left _).mpr hy
    _ = A := RnCanonicalOrderTypeLaws.canonicalAnswer_two_add_indecomp hx

theorem finite_mu_wall_bound {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (hα : α<A) (he : (ω:O)^α=α) (hk : kappaVal rows α<A)
    (hm : muVal rows α < (ω:O)^ω) :
    lhVal α < A := by
  obtain ⟨α1,αi⟩ := admissible_epsilon he
  let μ := muVal rows α
  let κ := kappaVal rows α
  -- The finite power sequence is cofinal by normality.
  have limit := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have ht : ∃ b<ω, μ< (ω:O)^b := by
    exact limit.lt_iff_exists_lt (Ordinal.isSuccLimit_omega0) |>.mp hm
  obtain ⟨b,bw,mb⟩ := ht
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp bw
  have nn : μ < (ω:O)^((n+1:ℕ):O) :=
    mb.trans_le (limit.monotone (by exact_mod_cast Nat.le_succ n))
  have aμ : μ<A := hm.trans (opow_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two)
  have M : κ*((n+1:ℕ):O) < A := canonicalAnswer_two_mul_lt hk (nat_lt_canonicalAnswer_two _)
  have s : κ+(κ*((n+1:ℕ):O))*μ<A :=
    answer_add_closed hk (canonicalAnswer_two_mul_lt M aμ)
  have vp : nuVal rows α μ<A :=
    (finite_index_position_bound hR hα he n nn _ le_rfl).trans_lt s
  have width := finite_width_bound hR hα he n μ nn le_rfl
  have l2 : lh2 rows (nuVal rows α μ)<A :=
    width.trans_lt (answer_add_closed vp
      (canonicalAnswer_two_mul_lt hk (nat_lt_canonicalAnswer_two _)))
  exact (lhVal_lt_lh2_muVal_add_kappa hR α1 hα αi).trans
    (answer_add_closed l2 hk)

#print axioms finite_width_bound
#print axioms finite_index_position_bound
#print axioms finite_mu_wall_bound
end LogicUnity.CrossRepo.DotAnswerCoreWall
