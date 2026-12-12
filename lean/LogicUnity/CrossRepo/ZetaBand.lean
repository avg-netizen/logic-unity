import LogicUnity.CrossRepo.TowerBase

/-! The first fixed point of the epsilon enumeration strictly above an arbitrary base. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

noncomputable def nextZeta (p : O) := ⨆ n : ℕ, epsStage p n

theorem epsStage_lt_nextZeta (p : O) (n : ℕ) : epsStage p n < nextZeta p :=
  (epsStage_lt p n).trans_le (Ordinal.le_iSup (epsStage p) (n+1))

theorem nextZeta_least (p : O) : IsLeast {y : O | p<y ∧ ε_ y=y} (nextZeta p) := by
  have N := isNormal_veblen (1 : O)
  refine ⟨⟨epsStage_lt_nextZeta p 0,le_antisymm ?_ (right_le_veblen 1 _)⟩,?_⟩
  · change veblen 1 (⨆ n, epsStage p n) ≤ nextZeta p
    rw [N.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    exact (N.monotone (lt_add_one (epsStage p n)).le).trans (epsStage_lt_nextZeta p (n+1)).le
  rintro y ⟨py,ey⟩
  have e : (ω:O)^y=y := by simpa only [ey] using omega0_opow_epsilon y
  apply Ordinal.iSup_le
  intro n
  suffices epsStage p n < y from this.le
  induction n with
  | zero => exact py
  | succ n ih =>
    rw [epsStage,← succ_eq_add_one]
    exact (N.strictMono ((epsilon_is_limit e).isSuccPrelimit.succ_lt ih)).trans_eq ey

theorem nextZeta_lt_of_levels {R : Rows} (hR : presents (· ≤ 1) true R) {x y : O}
    (Y : y ∈ allEpsLevels R) (xy : x<y) : nextZeta x < y := by
  obtain ⟨d,dy,xd,D⟩ := level_succ_cofinal hR (Y 2) x xy
  exact ((nextZeta_least x).2 ⟨xd,level_one_fixed_index hR D⟩).trans_lt dy

theorem double_index_lt_nextZeta {x : O} (xe : ε_ x=x) : ε_ (x+x) < nextZeta x := by
  have ez := (nextZeta_least x).1.2
  have e : (ω:O)^nextZeta x = nextZeta x := by
    simpa only [ez] using omega0_opow_epsilon (nextZeta x)
  have P : IsPrincipal (·+·) (nextZeta x) := e ▸ isPrincipal_add_omega0_opow _
  have xz : x < nextZeta x := xe.symm.trans_lt
    (((isNormal_veblen 1).strictMono (lt_add_one x)).trans (epsStage_lt_nextZeta x 1))
  exact ((isNormal_veblen 1).strictMono (P xz xz)).trans_eq ez

end LogicUnity.CrossRepo
