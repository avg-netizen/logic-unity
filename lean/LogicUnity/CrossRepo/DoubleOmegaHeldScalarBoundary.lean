import LogicUnity.CrossRepo.DoubleOmegaHeldScalarWhole

/-! Traverse the whole carried scalar hierarchy with a larger leading
power held fixed. Its endpoint adds the second exponent once more. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem held_second_band_coefficients (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {c : O} (cp : 0<c)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → c<a → (R 1 a (multipleSuccessorPower a 2 j+doubleOmegaScalar c a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ca : c<a) (ua : u≤a) :
    R 1 a (heldSecondBand j c u a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,heldSecondBand,mul_zero,add_zero]
    exact B₀ ea ca
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have F : heldSecondBand j c (u+1) a=heldSecondBand j c u a+omegaMultiplePower a 2 := by
      simp only [heldSecondBand,mul_add,mul_one,add_assoc]
    rw [F,anchorBandStages,rangeHierarchy_succ]
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
    exact held_second_band_whole hR ji cp u hu eu
      (fun {x} ex fl=>ih x ex ((le_max_left _ _).trans_lt fl)
        ((le_max_right _ _).trans fl.le)) ea (max_lt ca U)
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu]
    have lo := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
    let M := (isNormal_add_right (multipleSuccessorPower a 2 j+doubleOmegaScalar c a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    constructor
    · intro H j ju
      exact (ih j ju a ea ca (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (lo.le.trans (le_self_add.trans le_self_add)) (M.monotone ju.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (lo.trans_le (le_self_add.trans le_self_add))
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax xj.le
        ((ih j ju a ea ca (ju.le.trans ua)).mpr (H j ju))

theorem held_anchor_count_carry_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {c : O} (cp : 0<c)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {x : O}, (ω:O)^x=x → c<x → (R 1 x (multipleSuccessorPower x 2 j+doubleOmegaScalar c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : c<a) :
    R 1 a (multipleSuccessorPower a 2 j+doubleOmegaScalar (c+1) a) ↔ a∈Set.range (anchorCountCarry f) := by
  have E : heldSecondBand j c a a=multipleSuccessorPower a 2 j+doubleOmegaScalar (c+1) a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    simp only [heldSecondBand,W,doubleOmegaScalar,mul_add,mul_one,add_assoc]
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [←E,held_second_band_coefficients hR ji cp hf fe B₀ a a ea ca le_rfl,
    anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun H=>⟨0,H⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

private theorem one_held_add_lt {l u : O} (lim : IsSuccLimit l) (ul : u<l) : 1+u<l := by
  by_cases uω : ω≤u
  · rwa [one_add_of_omega0_le uω]
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge uω)
    have E : (1:O)+(n:O)=((n+1:ℕ):O) := by exact_mod_cast Nat.add_comm 1 n
    rw [E]
    exact (natCast_lt_omega0 (n+1)).trans_le (omega0_le_of_isSuccLimit lim)

theorem held_scalar_count_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → (R 1 x (multipleSuccessorPower x 2 j+doubleOmegaAnchor x) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (multipleSuccessorPower a 2 j+doubleOmegaScalar (1+u) a) ↔
      a∈Set.range (rangeHierarchy anchorCountCarry f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [add_zero,rangeHierarchy_zero]
    simpa only [doubleOmegaScalar,mul_one] using B ea
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have cap := one_held_add_lt (epsilon_is_limit ea) U
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchorCountCarry_diagonal hf fe u
    rw [←add_assoc,rangeHierarchy_succ]
    exact held_anchor_count_carry_iff hR ji (zero_lt_one.trans_le le_self_add) hu eu
      (fun {x} ex cx=>ih x ex ((le_add_self : u≤1+u).trans cx.le)) ea cap
  | limit u lu ih =>
    rw [epsilon_range_stages_limit anchorCountCarry_diagonal hf lu,one_add_of_omega0_le (omega0_le_of_isSuccLimit lu)]
    have alo := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
    let M := (isNormal_add_right (multipleSuccessorPower a 2 j)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans
        (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1)))
    constructor
    · intro H v vu
      exact (ih v vu a ea (vu.le.trans ua)).mp
        (rowOne_between hR le_rfl (alo.le.trans le_self_add) (M.monotone (one_held_add_lt lu vu).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xv.le.trans (M.monotone le_add_self))
        ((ih v vu a ea (vu.le.trans ua)).mpr (H v vu))

noncomputable def heldScalarDiagonal (f : O→O) : O→O :=
  deriv (fun u=>rangeHierarchy anchorCountCarry f u 0)

theorem held_scalar_diagonal_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → (R 1 x (multipleSuccessorPower x 2 j+doubleOmegaAnchor x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 j+multipleSuccessorPower a 2 2) ↔
      a∈Set.range (heldScalarDiagonal f) := by
  have H := held_scalar_count_iff hR ji hf fe B a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,doubleOmegaScalar,doubleOmegaAnchor_mul_source] at H
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  rw [H,heldScalarDiagonal,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (rangeHierarchy_stages anchorCountCarry_diagonal hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E) N.strictMono.le_apply

theorem heldScalarDiagonal_eps {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i) (i : O) :
    (ω:O)^(heldScalarDiagonal f i)=heldScalarDiagonal f i := by
  let a := heldScalarDiagonal f i
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  have F : rangeHierarchy anchorCountCarry f a 0=a := deriv_fp N i
  simpa only [F] using (epsilon_range_stages_base anchorCountCarry_diagonal hf fe a).2 0

theorem heldScalarDiagonal_base {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i) :
    EpsilonBase (heldScalarDiagonal f) :=
  ⟨isNormal_deriv _,epsilon_pos (heldScalarDiagonal_eps hf fe 0),
    fun a e=>e ▸ heldScalarDiagonal_eps hf fe a⟩

theorem nextExponentAnchorRange_base (hR : presents (·≤1) true R) : EpsilonBase nextExponentAnchorRange :=
  ⟨isNormal_deriv _,epsilon_pos (nextExponentAnchorRange_eps hR 0),
    fun a e=>e ▸ nextExponentAnchorRange_eps hR a⟩

noncomputable def nextExponentDoubleCopies : O→O := heldScalarDiagonal nextExponentAnchorRange

theorem next_exponent_double_copies_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 2+multipleSuccessorPower a 2 2) ↔
      a∈Set.range nextExponentDoubleCopies :=
  held_scalar_diagonal_iff hR (by decide) (nextExponentAnchorRange_base hR)
    (nextExponentAnchorRange_eps hR) (next_exponent_plus_anchor_iff hR) ea

noncomputable def nextExponentDoubleMinimum : O := nextExponentDoubleCopies 0

theorem nextExponentDoubleMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 2 2+multipleSuccessorPower a 2 2)}
      nextExponentDoubleMinimum := by
  have ep := heldScalarDiagonal_eps (nextExponentAnchorRange_base hR) (nextExponentAnchorRange_eps hR) 0
  refine ⟨⟨ep,(next_exponent_double_copies_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,h⟩
  obtain ⟨i,rfl⟩ := (next_exponent_double_copies_iff hR ea).mp h
  exact (isNormal_deriv _).monotone zero_le

theorem nextExponentAnchorMinimum_lt_double (hR : presents (·≤1) true R) :
    nextExponentAnchorMinimum<nextExponentDoubleMinimum := by
  let a := nextExponentDoubleMinimum
  have hf := nextExponentAnchorRange_base hR
  have ep := heldScalarDiagonal_eps hf (nextExponentAnchorRange_eps hR) 0
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  have F : rangeHierarchy anchorCountCarry nextExponentAnchorRange a 0=a := deriv_fp N 0
  have G := (rangeHierarchy_stages anchorCountCarry_diagonal hf.normal hf.positive a).2.2 0 (epsilon_pos ep) 0
  rw [rangeHierarchy_zero,F] at G
  exact (hf.normal.strictMono (epsilon_pos ep)).trans_eq G

theorem nextExponentDoubleMinimum_le_of_iv6 {a : O} (ha : iv6 a) : nextExponentDoubleMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have alo := epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 2
  have H : multipleSuccessorPower a 2 2<b :=
    (multipleSuccessorPower_lt_next ep 2 2).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  exact (nextExponentDoubleMinimum_least hR).2 ⟨ep,
    rowOne_between hR le_rfl (alo.le.trans le_self_add) (principal H H).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.held_scalar_count_iff
#print axioms LogicUnity.CrossRepo.held_scalar_diagonal_iff
#print axioms LogicUnity.CrossRepo.nextExponentAnchorMinimum_lt_double
#print axioms LogicUnity.CrossRepo.nextExponentDoubleMinimum_le_of_iv6
