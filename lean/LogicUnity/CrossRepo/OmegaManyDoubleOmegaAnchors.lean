import LogicUnity.CrossRepo.FiniteDoubleOmegaAnchorCounts

/-! The exact first limit of finite copies of the same original
anchor. The limit is A*omega, not the exponent successor A*a. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaAnchorCounts : O→O := derivFamily finiteAnchorCounts

theorem omega_anchor_counts_range_iff (hR : presents (·≤1) true R) {a : O} :
    a∈Set.range omegaAnchorCounts ↔ ∀ n,a∈Set.range (finiteAnchorCounts n) := by
  rw [omegaAnchorCounts,mem_range_derivFamily (finiteAnchorCounts_normal hR)]
  constructor
  · intro H n
    exact ⟨a,H n⟩
  · intro H n
    obtain ⟨i,e⟩ := H (n+1)
    exact e ▸ anchorCountCarry_diagonal.2 (finiteAnchorCounts_normal hR n)
      (epsilon_pos (finiteAnchorCounts_eps hR n 0)) i

theorem omega_anchor_counts_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaAnchor a*ω) ↔ a∈Set.range omegaAnchorCounts := by
  rw [omega_anchor_counts_range_iff hR]
  let A := doubleOmegaAnchor a
  have alo : a<A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  let M := isNormal_mul_right ((epsilon_pos ea).trans alo)
  have size (n : ℕ) : A≤A*((n+2:ℕ):O) := by
    have one : (1:O)≤((n+2:ℕ):O) := by exact_mod_cast (show 1≤n+2 by omega)
    simpa only [mul_one] using M.monotone one
  constructor
  · intro H n
    apply (finite_anchor_count_iff hR n ea).mp
    exact rowOne_between hR le_rfl (alo.le.trans (size n))
      (M.monotone (natCast_lt_omega0 (n+2)).le) H
  · intro H
    have above : a<A*ω := alo.trans_le (by
      simpa only [mul_one] using M.monotone one_lt_omega0.le)
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl above (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b ab bA
    obtain ⟨j,jw,bj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp bA
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jw
    have J : (n:O)≤((n+2:ℕ):O) := Nat.cast_le.mpr (by omega)
    exact rowOne_between hR le_rfl ab (bj.le.trans (M.monotone J))
      ((finite_anchor_count_iff hR n ea).mpr (H n))

noncomputable def omegaAnchorCountsMinimum : O := omegaAnchorCounts 0

theorem omegaAnchorCounts_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(omegaAnchorCounts i)=omegaAnchorCounts i := by
  obtain ⟨j,e⟩ := (omega_anchor_counts_range_iff hR).mp
    (show omegaAnchorCounts i∈Set.range omegaAnchorCounts from ⟨i,rfl⟩) 0
  exact e ▸ finiteAnchorCounts_eps hR 0 j

theorem omegaAnchorCountsMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaAnchor a*ω)} omegaAnchorCountsMinimum := by
  have ea := omegaAnchorCounts_eps hR 0
  refine ⟨⟨ea,(omega_anchor_counts_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨i,rfl⟩ := (omega_anchor_counts_iff hR eb).mp reach
  exact (isNormal_derivFamily _).monotone zero_le

theorem finiteAnchorCountsMinimum_lt_omega (hR : presents (·≤1) true R) (n : ℕ) :
    finiteAnchorCounts n 0<omegaAnchorCountsMinimum := by
  let a := omegaAnchorCountsMinimum
  have F : ∀ n, finiteAnchorCounts n a=a :=
    (mem_range_derivFamily (finiteAnchorCounts_normal hR)).mp ⟨0,rfl⟩
  exact ((finiteAnchorCounts_normal hR n).strictMono
    (epsilon_pos (omegaAnchorCounts_eps hR 0))).trans_eq (F n)

theorem omegaAnchorCountsMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaAnchorCountsMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have A := epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 1
  change a<doubleOmegaAnchor a at A
  have H : doubleOmegaAnchor a*ω<b := by
    have E : doubleOmegaAnchor a*a=multipleSuccessorPower a 2 2 := (multipleSuccessorPower_step 2 1).symm
    exact ((mul_le_mul_right (omega_lt_of_epsilon ep).le _).trans_eq E).trans_lt
      ((multipleSuccessorPower_lt_next ep 2 2).trans (omegaMultiplePower_lt_epsilon ep eb ab 3))
  have L : a≤doubleOmegaAnchor a*ω := A.le.trans (by
    simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le (doubleOmegaAnchor a))
  exact (omegaAnchorCountsMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl L H.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finiteAnchorCountsMinimum_lt_omega
#print axioms LogicUnity.CrossRepo.omegaAnchorCountsMinimum_le_of_iv6
