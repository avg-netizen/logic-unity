import LogicUnity.CrossRepo.DotAnswerCoreWallTaggedPull

namespace LogicUnity.CrossRepo.DotAnswerCoreWall
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnCarlsonRecurrence (exists_add_opow_last addIndecomp_opow_omega
  opow_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two)

section
variable {rows : Rows} (hR : presents (·≤2) false rows) {α : O}
  (ha : α<A) (he : (ω:O)^α=α)
include hR ha he

theorem finite_block_strict_omega {ξ : O} (hξ : ξ≤muVal rows α) (hx : ξ < (ω:O)^ω) :
    lh2 rows (nuVal rows α ξ) < nuVal rows α ξ + kappaVal rows α*ω := by
  have normal := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  obtain ⟨b,bw,hb⟩ := (normal.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hx
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp bw
  have bd := finite_width_bound hR ha he n ξ
    (hb.trans_le (normal.monotone (by exact_mod_cast Nat.le_succ n))) hξ
  exact bd.trans_lt (grid_mono (zero_lt_one.trans (native_kappa_gt_one hR ha he)) _
    (Ordinal.natCast_lt_omega0 n))

theorem first_infinite_principal_width (h : (ω:O)^ω≤muVal rows α) :
    lh2 rows (nuVal rows α ((ω:O)^ω)) ≤ nuVal rows α ((ω:O)^ω)+kappaVal rows α*ω := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let v := nuVal rows α ((ω:O)^ω)
  let k := kappaVal rows α
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai h).2.1
  have dd := (nuVal_le_lh2_le_lhVal hR a1 ha ai h).2.2
  by_contra no
  have d : v+k*(ω+1)≤lh2 rows v := by
    rw [mul_add_one,←add_assoc]
    exact dvd_step kp (dvd_add vd (dvd_mul_right _ _)) dd (lt_of_not_ge no)
  have d' : v+k*(ω+((0+1:ℕ):O))≤lh2 rows v := by simpa using d
  obtain ⟨ζ,zξ,hz⟩ := tagged_width_pull hR ha he h 0 d'
  have contra := finite_block_strict_omega hR ha he (zξ.le.trans h) zξ
  exact contra.not_ge (by simpa using hz)

/-- Ordinal addition recurrence lifts a width estimate for the last principal
index to the whole index. The successor and zero cases are genuinely thin. -/
theorem width_from_last_power {ξ B : O} (hξ : ξ≤muVal rows α)
    (pr : ∀ β : O, 0<β → (ω:O)^β≤ξ →
       lh2 rows (nuVal rows α ((ω:O)^β)) ≤ nuVal rows α ((ω:O)^β)+kappaVal rows α*B) :
    lh2 rows (nuVal rows α ξ) ≤ nuVal rows α ξ+kappaVal rows α*B := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  rcases eq_zero_or_pos ξ with rfl|h0
  · rw [lh2_nuVal_zero hR a1 ha ai,nuVal_zero hR a1 ha ai]
    exact le_self_add
  obtain ⟨γ,β,e,p⟩ := exists_add_opow_last ξ h0
  rcases eq_zero_or_pos β with rfl|b0
  · simp only [opow_zero] at e
    rw [e] at hξ ⊢
    rw [lh2_nuVal_succ_eq_self hR a1 ha ai ((lt_add_one _).trans_le hξ)]
    exact le_self_add
  let τ : O := ω^β
  have gt : γ<ξ := by rw [e]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have one : (1:O)<τ := by
    rw [←Ordinal.opow_zero ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr b0
  have sx : (γ+1)+τ=ξ := by
    rw [add_assoc,(addIndecomp_opow_omega β).2 _ one,e]
  have addN := nuVal_add_succ hR a1 ha ai (gt.trans_le hξ) (p.trans hξ)
  have addL := lh2_nuVal_add_succ hR a1 ha ai (gt.trans_le hξ) (p.trans hξ)
  rw [sx] at addN addL
  rw [addL,addN,add_assoc]
  exact (add_le_add_iff_left _).mpr (pr β b0 p)

theorem tagged_width_bound (n : ℕ) :
    ∀ ξ < (ω:O)^(ω+((n+1:ℕ):O)), ξ≤muVal rows α →
      lh2 rows (nuVal rows α ξ) ≤ nuVal rows α ξ+kappaVal rows α*(ω+(n:O)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  have kp := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have normal := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  induction n with
  | zero =>
    intro ξ xlt xμ
    apply width_from_last_power hR ha he xμ
    intro b b0 bp
    have xlt' : ξ < (ω:O)^(ω+1) := by simpa using xlt
    have be : b≤ω := Order.lt_add_one_iff.mp (by
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp (bp.trans_lt xlt'))
    rcases be.lt_or_eq with h|rfl
    · have lt := normal.strictMono h
      simpa using (finite_block_strict_omega hR ha he (bp.trans xμ) lt).le
    · simpa using first_infinite_principal_width hR ha he (bp.trans xμ)
  | succ n ih =>
    intro ξ xlt xμ
    apply width_from_last_power hR ha he xμ
    intro b b0 bp
    have bt : b<ω+((n+1:ℕ):O)+1 := by
      have h := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp (bp.trans_lt xlt)
      simpa only [Nat.cast_succ,←add_assoc] using h
    have be := Order.lt_add_one_iff.mp bt
    rcases be.lt_or_eq with h|rfl
    · exact (ih _ (normal.strictMono h) (bp.trans xμ)).trans
        (grid_mono kp _ ((add_lt_add_iff_left _).mpr
          (by exact_mod_cast Nat.lt_succ_self n))).le
    · let e : O := ω^((ω:O)+((n+1:ℕ):O))
      let v : O := nuVal rows α e
      let k : O := kappaVal rows α
      have em : e≤muVal rows α := bp.trans xμ
      have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai em).2.1
      have dd : k∣lh2 rows v := (nuVal_le_lh2_le_lhVal hR a1 ha ai em).2.2
      by_contra no
      change ¬lh2 rows v≤v+k*(ω+((n+1:ℕ):O)) at no
      have d : k∣v+k*(ω+((n+1:ℕ):O)) := dvd_add vd (dvd_mul_right _ _)
      have step := dvd_step kp d dd (lt_of_not_ge no)
      have eq : v+k*(ω+((n+1:ℕ):O))+k=v+k*(ω+(((n+1)+1:ℕ):O)) := by
        have e' : ω+(((n+1)+1:ℕ):O)=(ω+((n+1:ℕ):O))+1 := by
          change ω+((Nat.succ (n+1):ℕ):O) = _
          rw [Nat.cast_succ,add_assoc]
        rw [e',mul_add_one,add_assoc]
      rw [eq] at step
      obtain ⟨ζ,ze,hz⟩ := tagged_width_pull hR ha he em (n+1) step
      have old := ih ζ ze (ze.le.trans em)
      have lt : (ω:O)+(n:O)<ω+((n+1:ℕ):O) :=
        (add_lt_add_iff_left _).mpr (by exact_mod_cast Nat.lt_succ_self n)
      exact ((grid_mono kp _ lt).trans_le hz).not_ge old

end

#print axioms first_infinite_principal_width
#print axioms tagged_width_bound
end LogicUnity.CrossRepo.DotAnswerCoreWall
