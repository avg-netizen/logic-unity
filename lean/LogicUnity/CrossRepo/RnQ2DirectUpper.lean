import LogicUnity.CrossRepo.RnSharpWilkenLandmarks
import LogicUnity.CrossRepo.RnSigmaExactUnconditional

/-! Witness coordinates and single-fork precursors of the exact Q₂ claim. -/
namespace LogicUnity.CrossRepo.RnQ2DirectUpper

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.CrossRepo.RnSharpWilkenLandmarks
open LogicUnity.CrossRepo.RnVeblenOmega (ForkPos)
open LogicUnity.CrossRepo.RnSigmaRefutation
open scoped Ordinal

variable {rows : Rows}

noncomputable def unit : Ord := veblen 2 0
noncomputable def src : Ord := unit * (ω : Ord)^ (2 : Ord)
noncomputable def wing : Ord := src + unit
noncomputable def roof : Ord := wing + unit

theorem unit_pos : 0 < unit := veblen_pos
theorem src_lt_wing : src < wing := lt_add_of_pos_right _ unit_pos
theorem wing_lt_roof : wing < roof := lt_add_of_pos_right _ unit_pos

theorem roof_eq : roof = veblen 2 0 * ((ω : Ord)^ (2 : Ord) + 2) := by
  unfold roof wing src unit
  rw [mul_add, add_assoc]
  congr 1
  rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]

private theorem one_add_one_eq : (1 : Ord) + 1 = 2 := by norm_num

private theorem fork_of_roles {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h1 : rows 2 c b) (h2 : rows 2 c d) :
    ForkPos rows 1 c d :=
  ⟨⟨b, ⟨hcb, h1⟩, hbd⟩, h2⟩

/-- Any successful upper witness at or below the printed roof has the exact
    three printed coordinates; no shorter or alternative tuple can work. -/
theorem upper_coordinates_forced (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h1 : rows 2 c b) (h2 : rows 2 c d) (hr : d ≤ roof) :
    c = src ∧ b = wing ∧ d = roof := by
  let hf := fork_of_roles hcb hbd h1 h2
  have hs : src ≤ c := by
    simpa [src, unit, one_add_one_eq] using fork_sharp_source_le hR hf
  have hdvd : unit ∣ c := by
    simpa [unit, one_add_one_eq] using fork_dvd_rowOne_pred hR hf le_rfl ((LogicUnity.CrossRepo.RnKappaIndex.laws hR).refl c)
  have hsa : unit ∣ src := ⟨_, rfl⟩
  have hgap₁ : ∀ y < b, y + unit ≤ b := by
    simpa [unit, one_add_one_eq] using fork_target_add_le hR hf h1
  have hgap₂ : ∀ y < d, y + unit ≤ d := by
    simpa [unit, one_add_one_eq] using fork_target_add_le hR hf h2
  have hbw : wing ≤ b := (add_le_add hs le_rfl).trans (hgap₁ c hcb)
  have hrd : roof ≤ d := (add_le_add hbw le_rfl).trans (hgap₂ b hbd)
  have hde : d = roof := le_antisymm hr hrd
  have hbe : b = wing := by
    refine le_antisymm ?_ hbw
    by_contra! hh
    exact hbd.not_ge (hde ▸ hgap₁ wing hh)
  have hce : c = src := by
    refine le_antisymm ?_ hs
    by_contra! hh
    exact hcb.not_ge (hbe ▸ add_le_of_dvd_lt hsa hdvd hh)
  exact ⟨hce, hbe, hde⟩

/-- The unresolved exact upper is equivalent to these two literal positive
    atoms in *any* pure presentation. -/
theorem exact_q2_iff_two_atoms (hR : presents (· ≤ 2) false rows) :
    q2Value = roof ↔ rows 2 src wing ∧ rows 2 src roof := by
  constructor
  · intro hq
    obtain ⟨f, h, ht⟩ := q2Value_attained hR
    obtain ⟨e0,e1,e2⟩ := upper_coordinates_forced hR (h.1 (by decide)) (h.1 (by decide))
      h.2.1 h.2.2 (ht.trans hq).le
    exact ⟨e0 ▸ e1 ▸ h.2.1, e0 ▸ e2 ▸ h.2.2⟩
  · rintro ⟨h1, h2⟩
    let f : Fin 3 → Ord := ![src, wing, roof]
    have hf : RealizesQ2 rows f := by
      refine ⟨?_, h1, h2⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      exacts [src_lt_wing, src_lt_wing.trans wing_lt_roof, wing_lt_roof]
    have hup : q2Value ≤ roof := q2Value_le hR hf
    exact le_antisymm hup (roof_eq ▸ q2_sharp_lower_bound)

/-- Arithmetic: if a positive multiple of unit lies below src and its own
    initial segment absorbs one unit·ω above each point, its quotient is
    exactly ω times a positive natural. -/
theorem grid_of_absorption {x : Ord} (hx0 : 0 < x) (hxs : x < src)
    (hxd : unit ∣ x) (habs : ∀ u < x, u + unit * ω ≤ x) :
    ∃ n : ℕ, 0 < n ∧ x = (unit * ω) * (n : Ord) := by
  obtain ⟨q,rfl⟩ := hxd
  have hqBound : q < ω * ω := by
    unfold src at hxs
    rw [show (2 : Ord) = 1 + 1 by norm_num, opow_add, opow_one] at hxs
    exact (mul_lt_mul_iff_of_pos_left unit_pos).1 hxs
  have decomp := Ordinal.div_add_mod q ω
  have hrem : q % ω < ω := Ordinal.mod_lt q omega0_ne_zero
  have hrem0 : q % ω = 0 := by
    by_contra hn0
    have htail : ω * (q / ω) < q := by
      calc
        ω * (q / ω) < ω * (q / ω) + q % ω := lt_add_of_pos_right _ (pos_of_ne_zero hn0)
        _ = q := decomp
    have hu : unit * (ω * (q / ω)) < unit * q :=
      (mul_lt_mul_iff_of_pos_left unit_pos).2 htail
    have hb := habs _ hu
    rw [← mul_add] at hb
    have hbig : q < ω * (q / ω) + ω := by
      conv_lhs => rw [← decomp]
      exact (add_lt_add_iff_left _).2 hrem
    exact ((mul_lt_mul_iff_of_pos_left unit_pos).2 hbig).not_ge hb
  rw [hrem0, add_zero] at decomp
  have hqfin : q / ω < ω := by
    apply (mul_lt_mul_iff_of_pos_left omega0_pos).1
    simpa only [decomp] using hqBound
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.1 hqfin
  have hxe : unit * q = unit * ω * (n : Ord) := by rw [mul_assoc, ← hn, decomp]
  refine ⟨n, ?_, hxe⟩
  by_contra! h
  have hz : n = 0 := Nat.eq_zero_of_le_zero h
  rw [hxe, hz, Nat.cast_zero, mul_zero] at hx0
  exact (lt_irrefl _ hx0)

/-- Exact cofinal precursor grid forced by the upper witness: single pairs
    from the previous ω-block boundaries with their sources reaching src. -/
theorem upper_forces_cofinal_grid (hR : presents (· ≤ 2) false rows)
    (h1 : rows 2 src wing) (h2 : rows 2 src roof) :
    ∀ u < src, ∃ (n : ℕ) (y : Ord), 0 < n ∧
      u < (unit * ω) * (n : Ord) ∧
      (unit * ω) * (n : Ord) < y ∧ y < src ∧
      rows 1 ((unit * ω) * (n : Ord)) src ∧ rows 2 ((unit * ω) * (n : Ord)) y := by
  intro u hu
  let hf := fork_of_roles src_lt_wing wing_lt_roof h1 h2
  obtain ⟨x,y,hux,hxs,hys,hreach,hxy⟩ := forkPos_reflect_below hR hf hu
  have hdvd : ∀ z ≤ src, rows 1 z src → unit ∣ z := by
    intro z hz hr
    simpa [unit, one_add_one_eq] using fork_dvd_rowOne_pred hR hf hz hr
  have habs : ∀ v < x, v + unit * ω ≤ x := by
    intro v hv
    simpa using forkPos_add_mul_opow_le hR (α := unit) hxy
      (fun z _ hz hr => hdvd z (hz.trans hxs.le) (presented_row_trans hR (by decide) hr hreach)) v hv
  obtain ⟨n,hn,he⟩ := grid_of_absorption (zero_le.trans_lt hux) hxs (hdvd x hxs.le hreach) habs
  change x < y ∧ rows 2 x y at hxy
  exact ⟨n, y, hn, he ▸ hux, he ▸ hxy.1, hys, he ▸ hreach, he ▸ hxy.2⟩


theorem unit_epsilon_fixed : ε_ unit = unit :=
  veblen_veblen_of_lt (o₁ := 1) (o₂ := 2) (by norm_num) 0

theorem unit_exponential_fixed : (ω : Ord) ^ unit = unit :=
  unit_epsilon_fixed ▸ omega0_opow_epsilon unit

theorem omega_lt_unit : (ω : Ord) < unit :=
  unit_epsilon_fixed ▸ omega0_lt_epsilon unit

/-- The exact σ witness engine has a level premise that fails at ζ₀ for every
    finite index. Its diagonal-row-two copying method cannot simply be rerun. -/
theorem no_finite_sigma_level (m : ℕ) :
    ¬ unit * ω < ε_ ((ω : Ord) ^ (m : Ord)) := by
  have hpow : (ω : Ord) ^ (m : Ord) < unit := by
    rw [← unit_exponential_fixed]
    exact (opow_lt_opow_iff_right one_lt_omega0).2
      ((natCast_lt_omega0 m).trans omega_lt_unit)
  have heps := (veblen_right_strictMono 1) hpow
  change ε_ ((ω : Ord) ^ (m : Ord)) < ε_ unit at heps
  rw [unit_epsilon_fixed] at heps
  have hUnit : unit ≤ unit * ω := by
    simpa only [mul_one] using (mul_le_mul_iff_of_pos_left unit_pos).2 one_lt_omega0.le
  exact fun h => heps.not_ge (hUnit.trans h.le)

theorem not_sigma_BlockData (m : ℕ) :
    ¬ RnSigmaExactUnconditional.BlockData rows unit m :=
  fun h => no_finite_sigma_level m h.lev

/-- Below src a source may not have two distinct proper targets at all
    (even if one of those targets lies above src). -/
theorem subsrc_proper_target_unique (hR : presents (· ≤ 2) false rows)
    {x y z : Ord} (hxs : x < src) (hxy : x < y) (hxz : x < z)
    (hy : rows 2 x y) (hz : rows 2 x z) : y = z := by
  have notFork {d : Ord} (hf : ForkPos rows 1 x d) : False := by
    exact hxs.not_ge (by simpa [src, unit, one_add_one_eq] using fork_sharp_source_le hR hf)
  rcases lt_trichotomy y z with h | h | h
  · exact (notFork (fork_of_roles hxy h hy hz)).elim
  · exact h
  · exact (notFork (fork_of_roles hxz h hz hy)).elim

/-- The forced precursor pairs are genuinely single-target and their target
    already falls off the ordinary row-one successor of that point. -/
theorem upper_forces_cofinal_single_pairs (hR : presents (· ≤ 2) false rows)
    (h1 : rows 2 src wing) (h2 : rows 2 src roof) :
    ∀ u < src, ∃ (n : ℕ) (y : Ord), 0 < n ∧
      u < (unit * ω) * (n : Ord) ∧
      (unit * ω) * (n : Ord) < y ∧ y < src ∧
      rows 1 ((unit * ω) * (n : Ord)) src ∧ rows 2 ((unit * ω) * (n : Ord)) y ∧
      (∀ z, (unit * ω) * (n : Ord) < z → rows 2 ((unit * ω) * (n : Ord)) z → z = y) ∧
      ¬ rows 1 y (y + 1) := by
  intro u hu
  obtain ⟨n,y,hn,hu',hxy,hys,hr,hp⟩ := upper_forces_cofinal_grid hR h1 h2 u hu
  have hxs := hxy.trans hys
  have huniq : ∀ z, (unit * ω) * (n : Ord) < z →
      rows 2 ((unit * ω) * (n : Ord)) z → z = y :=
    fun z hxz h2xz => subsrc_proper_target_unique hR hxs hxz hxy h2xz hp
  refine ⟨n,y,hn,hu',hxy,hys,hr,hp,huniq,?_⟩
  exact RnSigmaExactUnconditional.not_rows1_succ_of_least_rowTwo hR hxy hp
    (fun z hxz hzy h2xz => hzy.ne (huniq z hxz h2xz))

open R1Calculator
private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nThree : ONote := .oadd .zero 3 .zero
private def nSq : ONote := .oadd nTwo 1 .zero
private def nSqOne : ONote := .oadd nTwo 1 nOne
private def nSqTwo : ONote := .oadd nTwo 1 nTwo
private def nSqThree : ONote := .oadd nTwo 1 nThree

/-- Row-one shadow only, not a verification of the two row-two atoms. -/
theorem r1check_q2_shadow :
    endpoint nSq = nSqTwo ∧
    intervalCheck ⟨nSq, by decide⟩ ⟨nSqOne, by decide⟩ = true ∧
    intervalCheck ⟨nSq, by decide⟩ ⟨nSqTwo, by decide⟩ = true ∧
    intervalCheck ⟨nSq, by decide⟩ ⟨nSqThree, by decide⟩ = false := by decide

end LogicUnity.CrossRepo.RnQ2DirectUpper

#print axioms LogicUnity.CrossRepo.RnQ2DirectUpper.no_finite_sigma_level
#print axioms LogicUnity.CrossRepo.RnQ2DirectUpper.upper_coordinates_forced
#print axioms LogicUnity.CrossRepo.RnQ2DirectUpper.exact_q2_iff_two_atoms
#print axioms LogicUnity.CrossRepo.RnQ2DirectUpper.grid_of_absorption
#print axioms LogicUnity.CrossRepo.RnQ2DirectUpper.upper_forces_cofinal_single_pairs
#print axioms LogicUnity.CrossRepo.RnQ2DirectUpper.r1check_q2_shadow
