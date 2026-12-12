import LogicUnity.CrossRepo.OriginalAllFiniteNested
import LogicUnity.Lanes.OpusA4.Xi
import LogicUnity.Lanes.AstraA6.FiniteVeblenCoordinates

/-! A first infinite-power consequence in the original Lineages row:
the least epsilon source that reaches its own omega-th power is the
small Veblen ordinal. The frozen IV-6 intersection reaches further,
so the result is a bound for it, not an identification. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem original_omega_power_iff (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (a^ω) ↔ ∀ d : ℕ, Sd d (scale 0) a=a := by
  have normal := isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))
  have cBound (d : ℕ) : nestedPower a d≤a^ω :=
    normal.monotone (natCast_lt_omega0 (d+2)).le
  constructor
  · intro h d
    exact (original_nested_power_boundary hR d ea).mp
      (rowOne_between hR le_rfl (epsilon_lt_nestedPower ea d).le (cBound d) h)
  · intro fixed
    have above : a<a^ω := by
      simpa only [opow_one] using normal.strictMono one_lt_omega0
    have cut := normal.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl above
      (fun _ h=>cut.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b ab bω
    obtain ⟨j,jω,bj⟩ := (normal.lt_iff_exists_lt isSuccLimit_omega0).mp bω
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jω
    have E : a^(n:O)≤nestedPower a n :=
      normal.monotone (by exact_mod_cast (show n≤n+2 by omega))
    exact rowOne_between hR le_rfl ab (bj.le.trans E)
      ((original_nested_power_boundary hR n ea).mpr (fixed n))

private theorem xi_term_fix {d e : ℕ} (de : d≤e)
    (hR : presents (· ≤ 1) true R) :
    let a := B (e+2) (action 0) 0
    Sd d (scale 0) a=a := by
  let a := B (e+2) (action 0) 0
  have fix : Sd e (scale 0) a=a := (P_least_common e).1 1
  have ea : (ω : O)^a=a := (cal_level e 1).epsilon a fix
  have he := (original_nested_power_boundary hR e ea).mpr fix
  have le : nestedPower a d≤nestedPower a e :=
    opow_le_opow_right (epsilon_pos ea) (by exact_mod_cast (show d+2≤e+2 by omega))
  exact (original_nested_power_boundary hR d ea).mp
    (rowOne_between hR le_rfl (epsilon_lt_nestedPower ea d).le le he)

private theorem candidate_iSup_tail (d : ℕ) :
    candidate=⨆ e : ℕ, B (d+e+2) (action 0) 0 := by
  have all : candidate=⨆ e : ℕ, B (e+2) (action 0) 0 := by
    simpa only [P_eq_Lv] using candidate_eq_iSup_Lv
  rw [all]
  have mon : Monotone (fun e : ℕ=>B e (action 0) 0) :=
    (strict_B (calibrates 0).expansive 0).monotone
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro e
    exact (mon (show e+2≤d+e+2 by omega)).trans
      (Ordinal.le_iSup (fun e : ℕ=>B (d+e+2) (action 0) 0) e)
  · apply Ordinal.iSup_le
    intro e
    exact Ordinal.le_iSup (fun i : ℕ=>B (i+2) (action 0) 0) (d+e)

theorem candidate_fixed_all_depths (hR : presents (· ≤ 1) true R) (d : ℕ) :
    Sd d (scale 0) candidate=candidate := by
  have N : IsNormal (Sd d (scale 0)) := (cal_level d 1).normal
  rw [candidate_iSup_tail d,Order.IsNormal.map_iSup N Ordinal.bddAbove_of_small]
  apply congrArg (fun u : ℕ→O => ⨆ i, u i)
  funext e
  exact xi_term_fix (show d≤d+e by omega) hR

theorem candidate_le_of_fixed_all_depths {a : O} (ea : (ω : O)^a=a)
    (fixed : ∀ d : ℕ, Sd d (scale 0) a=a) : candidate≤a := by
  rw [candidate_eq_iSup_Lv]
  apply Ordinal.iSup_le
  intro d
  apply (Lv_least_common (good_all d) (calibrates 0) isSuccLimit_omega0).2
  have J : JointG (Sd d) (scale 0) a :=
    (Sx_fixed_iff (good_all d) (calibrates 0) a).mp (fixed (d+1))
  exact fun j jω=>J.2 j (jω.trans (omega_lt_of_epsilon ea))

/-- This is an exact named minimum for a first infinite-power slice
of the original additive row, not for all of IV-6. -/
theorem smallVeblen_least_original_omega_power (hR : presents (· ≤ 1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^ω)} smallVeblenOrdinal := by
  rw [←candidate_eq_smallVeblenOrdinal]
  have eps : (ω : O)^candidate=candidate :=
    (cal_level 0 1).epsilon _ (candidate_fixed_all_depths hR 0)
  exact ⟨⟨eps,(original_omega_power_iff hR eps).mpr (candidate_fixed_all_depths hR)⟩,
    fun a ha=>candidate_le_of_fixed_all_depths ha.1 ((original_omega_power_iff hR ha.1).mp ha.2)⟩

theorem smallVeblen_le_of_level_one (hR : presents (· ≤ 1) true R) {a : O}
    (ha : a∈level R 1) : smallVeblenOrdinal≤a := by
  obtain ⟨ea,b,nb,reach⟩ := ha
  change (ω : O)^a=a at ea
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have h (n : ℕ) : a*(n:O)<b := by
    induction n with
    | zero=>simpa only [Nat.cast_zero,mul_zero] using zero_le.trans_lt ab
    | succ n ih=>rw [Nat.cast_succ,mul_add,mul_one]; exact principal ih ab
  have bound : a*ω≤b := by
    rw [←iSup_mul_natCast]
    exact Ordinal.iSup_le (fun n=>(h n).le)
  have upper : a^ω≤b := by
    calc a^ω = (ω:O)^(a*ω) := by rw [opow_mul,ea]
      _ ≤ ω^b := (isNormal_opow one_lt_omega0).monotone bound
      _ = b := eb
  have low : a≤a^ω := by
    simpa only [opow_one] using
      opow_le_opow_right (epsilon_pos ea) one_lt_omega0.le
  exact (smallVeblen_least_original_omega_power hR).2 ⟨ea,
    rowOne_between hR le_rfl low upper reach⟩

theorem smallVeblen_le_of_iv6 {a : O} (h : iv6 a) : smallVeblenOrdinal≤a := by
  obtain ⟨R,hR,H⟩ := h
  exact smallVeblen_le_of_level_one hR (H.1 1)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_power_iff
#print axioms LogicUnity.CrossRepo.smallVeblen_least_original_omega_power
#print axioms LogicUnity.CrossRepo.smallVeblen_le_of_iv6
