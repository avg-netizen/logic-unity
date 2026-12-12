import LogicUnity.Lanes.AstraC4.OneSingularBinaryStability
import LogicUnity.Lanes.AstraC4.TwoStatePersistence
import LogicUnity.Lanes.AstraC3.SquareF

/-! On a two-state component, a singular middle trit kills the binary difference
on both sides whenever one binary digit is singular. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

noncomputable section

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Calculation in the eigenbasis of the singular binary. -/
private theorem diagonal_radix {F T A B C : Mat₂} {f : ℝ}
    (hf : f ≠ 0) (diag : F = !![f, 0; 0, 0])
    (f0 : F*A = A*F) (f1 : F*B = A*T) (f2 : F*C = B*F)
    (t0 : T*A = B*T) (t1 : T*B = C*F) (t2 : T*C = C*T)
    (db : B.det = 0) (cn : C ≠ 0) :
    T 0 1 = 0 ∧ T 1 0 = 0 ∧ B 0 1 = 0 ∧ B 1 0 = 0 ∧
    (T 0 0 - f) * B 0 0 = 0 ∧ T 1 1 * B 1 1 = 0 := by
  subst F
  have entry {M N : Mat₂} (h : M = N) (i j : Fin 2) := congrArg (fun X : Mat₂ => X i j) h
  have a01 := entry f0 0 1
  have a10 := entry f0 1 0
  have c00 := entry f2 0 0
  have c01 := entry f2 0 1
  have b10 := entry f2 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a01 a10 c00 c01 b10
  have az : A 0 1 = 0 := a01.resolve_left hf
  have az' : A 1 0 = 0 := a10.resolve_right hf
  have cz : C 0 1 = 0 := c01.resolve_left hf
  have bz : B 1 0 = 0 := b10.resolve_right hf
  have ce : C 0 0 = B 0 0 := by apply mul_left_cancel₀ hf; simpa [mul_comm] using c00
  have fb0 := entry f1 0 0
  have fb1 := entry f1 0 1
  have at0 := entry t0 1 0
  have at1 := entry t0 1 1
  have tb0 := entry t1 0 0
  have tb1 := entry t1 0 1
  have tb2 := entry t1 1 0
  have fb3 := entry f1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, az, az', cz, bz, ce] at fb0 fb1 at0 at1 tb0 tb1 tb2 fb3
  have ez : (T 0 0 - f) * B 0 0 = 0 := by linarith only [tb0]
  have wz : T 1 1 * B 1 1 = 0 := by
    rcases fb3 with h | h
    · rw [h, mul_zero] at at1
      rw [mul_comm]; exact at1.symm
    · rw [h, zero_mul]
  by_cases e : B 0 0 = 0
  · have cr : C 1 0 = 0 := by
      rw [e, mul_zero] at tb2
      exact (mul_eq_zero.mp tb2.symm).resolve_right hf
    have s : C 1 1 ≠ 0 := by
      intro h
      apply cn
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ce, e, cz, cr, h]
    have u := entry t2 0 1
    have v := entry t2 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, cz, cr, ce, e] at u v
    have uz := u.resolve_right s
    have vz := v.resolve_left s
    rw [uz, mul_zero] at fb1
    exact ⟨uz, vz, (mul_eq_zero.mp fb1).resolve_left hf, bz, ez, wz⟩
  · have te := sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right e)
    have jz : B 1 1 = 0 := by
      rw [Matrix.det_fin_two, bz, mul_zero, sub_zero] at db
      exact (mul_eq_zero.mp db).resolve_left e
    have an : A 0 0 ≠ 0 := by
      intro q
      rw [q, zero_mul] at fb0
      exact (mul_ne_zero hf e) fb0
    rw [jz, zero_mul] at at0
    have vz := (mul_eq_zero.mp at0).resolve_right an
    rw [te, jz, mul_zero, add_zero] at tb1
    have gz := (mul_eq_zero.mp tb1).resolve_left hf
    rw [gz, mul_zero] at fb1
    exact ⟨(mul_eq_zero.mp fb1.symm).resolve_left an, vz, gz, bz, ez, wz⟩

private theorem singular_binary_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F : Module.End ℝ V} (dim : finrank ℝ V = 2)
    (rf : finrank ℝ F.range = 1) (split : IsCompl F.range F.ker) :
    ∃ (b : Basis (Fin 2) ℝ V) (f : ℝ), f ≠ 0 ∧
      LinearMap.toMatrixAlgEquiv b F = !![f, 0; 0, 0] := by
  have kd := F.finrank_range_add_finrank_ker
  rw [dim, rf] at kd
  let e₁ : ℝ ≃ₗ[ℝ] F.range := LinearEquiv.ofFinrankEq _ _ (by simp [rf])
  let e₂ : ℝ ≃ₗ[ℝ] F.ker := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self]; omega)
  let eqv := (e₁.prodCongr e₂).trans (F.range.prodEquivOfIsCompl F.ker split)
  let b := (Basis.finTwoProd ℝ).map eqv
  have b0 : b 0 ∈ F.range := by
    change eqv (Basis.finTwoProd ℝ 0) ∈ _
    rw [Basis.finTwoProd_zero]
    change (e₁ 1 : V) + (e₂ 0 : V) ∈ F.range
    simpa only [map_zero, Submodule.coe_zero, add_zero] using (e₁ 1).property
  have b1 : b 1 ∈ F.ker := by
    change eqv (Basis.finTwoProd ℝ 1) ∈ _
    rw [Basis.finTwoProd_one]
    change (e₁ 0 : V) + (e₂ 1 : V) ∈ F.ker
    simpa only [map_zero, Submodule.coe_zero, zero_add] using (e₂ 1).property
  let R := ternaryRestrict F.range F LinearMap.map_le_range
  obtain ⟨f, he, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one rf R
  have h0 : F (b 0) = f • b 0 := congrArg Subtype.val (LinearMap.congr_fun he ⟨b 0, b0⟩)
  have h1 : F (b 1) = 0 := b1
  have nz : f ≠ 0 := by
    intro h
    rw [h, zero_smul] at h0
    exact b.ne_zero 0 (Submodule.disjoint_def.mp split.disjoint _ b0 (show b 0 ∈ F.ker from h0))
  refine ⟨b, f, nz, ?_⟩
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply]
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

/-- A fixed pad kills a binary difference placed immediately on either side. -/
def TwoSidedPad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E X : Module.End ℝ V) : Prop := E * X = 0 ∧ X * E = 0

private theorem neg_pad {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F T X : Module.End ℝ V} (p : TwoSidedPad (F-T) X) : TwoSidedPad (T-F) X := by
  rw [← neg_sub F T]
  exact ⟨by rw [neg_mul, p.1, neg_zero], by rw [mul_neg, p.2, neg_zero]⟩

set_option maxHeartbeats 650000 in
/-- On a plane, if binary zero has complementary image and kernel lines, the
singular middle trit annihilates the binary difference on both sides. Both
binary digits and the middle trit are diagonal in the same basis. -/
theorem LinearRadix.singular_middle_plane_diagonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V}
    (rel : LinearRadix F T A B C) (dim : finrank ℝ V = 2)
    (rf : finrank ℝ F.range = 1) (split : IsCompl F.range F.ker)
    (db : ¬ IsUnit B) (bn : B ≠ 0) (cn : C ≠ 0) (tn : T ≠ 0) :
    Commute F T ∧ Commute F B ∧ TwoSidedPad (T-F) A ∧ TwoSidedPad (T-F) B ∧
      (¬ IsUnit T → TwoSidedPad (T-F) C) ∧ (IsUnit T → TwoSidedPad (T-F) F) := by
  obtain ⟨b,f,nz,h⟩ := singular_binary_basis dim rf split
  let M := LinearMap.toMatrixAlgEquiv b
  have transfer {X Y Z W : Module.End ℝ V} (eqn : X*Y=Z*W) :
      M X * M Y = M Z * M W := by rw [← map_mul, eqn, map_mul]
  have detB : (M B).det = 0 := by
    by_contra hb
    exact db ((isUnit_map_iff M B).mp ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb)))
  have cn' : M C ≠ 0 := fun q => cn (M.injective (q.trans (map_zero M).symm))
  obtain ⟨u,v,g,i,ez,wz⟩ := diagonal_radix nz h (transfer rel.f0) (transfer rel.f1)
    (transfer rel.f2) (transfer rel.t0) (transfer rel.t1) (transfer rel.t2) detB cn'
  change M F = _ at h
  change M T 0 1 = 0 at u
  change M T 1 0 = 0 at v
  change M B 0 1 = 0 at g
  change M B 1 0 = 0 at i
  change (M T 0 0 - f) * M B 0 0 = 0 at ez
  change M T 1 1 * M B 1 1 = 0 at wz
  have entry {X Y : Mat₂} (eqn : X = Y) (k l : Fin 2) := congrArg (fun N : Mat₂ => N k l) eqn
  have az := entry (transfer rel.f0) 0 1
  have az' := entry (transfer rel.f0) 1 0
  have cz := entry (transfer rel.f2) 0 1
  have cz' := entry (transfer rel.t1) 1 0
  have ac := entry (transfer rel.f2) 0 0
  have ab := entry (transfer rel.t0) 0 0
  have wa := entry (transfer rel.f1) 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h, u, v, g, i, nz] at az az' cz cz' ac ab wa
  have matrix_ne (X : Module.End ℝ V) (xn : X ≠ 0) : M X ≠ 0 :=
    fun q => xn (M.injective (q.trans (map_zero M).symm))
  have t : M T 0 0 ≠ 0 := by
    intro z
    have b0 : M B 0 0 = 0 := (mul_eq_zero.mp (by simpa only [z, zero_sub, neg_mul,
      neg_eq_zero] using ez : f * M B 0 0 = 0)).resolve_left nz
    have b1 : M B 1 1 ≠ 0 := by
      intro q
      apply matrix_ne B bn
      ext k l
      fin_cases k <;> fin_cases l <;> simp [b0, q, g, i]
    have t1 := (mul_eq_zero.mp wz).resolve_right b1
    apply matrix_ne T tn
    ext k l
    fin_cases k <;> fin_cases l <;> simp [z, t1, u, v]
  have ab' : M A 0 0 = M B 0 0 := by apply mul_left_cancel₀ t; simpa [mul_comm] using ab
  have ac' : M C 0 0 = M B 0 0 := by apply mul_left_cancel₀ nz; simpa [mul_comm] using ac
  have ez' := (mul_eq_zero.mp ez).symm
  have wz' := (mul_eq_zero.mp wz).symm
  have dt : (M T).det = M T 0 0 * M T 1 1 := by rw [Matrix.det_fin_two, u, zero_mul, sub_zero]
  have last (ht : ¬ IsUnit T) : M T 1 1 = 0 := by
    by_contra w
    have du : (M T).det ≠ 0 := dt.trans_ne (mul_ne_zero t w)
    exact ht ((isUnit_map_iff M T).mp ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr du)))
  have first (ht : IsUnit T) : M T 0 0 - f = 0 := by
    have du := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (ht.map M))
    rw [dt] at du
    have jz := (mul_eq_zero.mp wz).resolve_left (mul_ne_zero_iff.mp du).2
    apply (mul_eq_zero.mp ez).resolve_right
    intro q
    apply matrix_ne B bn
    ext k l
    fin_cases k <;> fin_cases l <;> simp [q, jz, g, i]
  refine ⟨?_, ?_, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩
  all_goals first | (intro ht; have w := last ht; constructor) |
      (intro ht; have z := first ht; constructor) | skip
  all_goals apply M.injective
  all_goals simp only [map_mul, map_sub, map_zero, h]
  all_goals ext k l; fin_cases k <;> fin_cases l
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, u, v, g, i, az, az', cz,
    cz', ab', ac', mul_comm] <;> first | assumption | exact wa.symm | exact wz'.symm |
      (first | left; assumption | right; assumption)

set_option maxHeartbeats 800000 in
/-- If both binary maps are singular, the nonzero difference is a
nonzero scalar multiple of binary zero. A nonzero two-sided middle
pad acts on the other coordinate and has nonzero square. -/
theorem both_singular_plane_difference_scale {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T B : Module.End ℝ V}
    (dim : finrank ℝ V = 2) (rf : finrank ℝ F.range = 1) (split : IsCompl F.range F.ker)
    (ft : Commute F T) (fb : Commute F B) (bt : ¬ IsUnit T)
    (bn : B ≠ 0) (tn : T ≠ 0) (en : T ≠ F) (pad : TwoSidedPad (T - F) B) :
    (∃ c : ℝ, c ≠ 0 ∧ T - F = c • F) ∧ B * B ≠ 0 := by
  obtain ⟨basis,f,fn,diag⟩ := singular_binary_basis dim rf split
  let M := LinearMap.toMatrixAlgEquiv basis
  change M F = _ at diag
  have entry {X Y : Mat₂} (h : X = Y) (i j : Fin 2) :=
    congrArg (fun Z : Mat₂ => Z i j) h
  have off {X : Module.End ℝ V} (comm : Commute F X) :
      M X 0 1 = 0 ∧ M X 1 0 = 0 := by
    have h : M F * M X = M X * M F := by rw [← map_mul, comm.eq, map_mul]
    have u := entry h 0 1
    have v := entry h 1 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, diag, fn] using And.intro u v
  obtain ⟨t01,t10⟩ := off ft
  obtain ⟨b01,b10⟩ := off fb
  have nonzero_digit {X : Module.End ℝ V} (xn : X ≠ 0) (x01 : M X 0 1 = 0)
      (x10 : M X 1 0 = 0) (x0 : M X 0 0 = 0) : M X 1 1 ≠ 0 := by
    intro x1
    apply xn
    apply M.injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x0,x1,x01,x10]
  have dp : (M T - M F) * M B = 0 := by
    have h := congrArg M pad.1
    simpa only [map_mul,map_sub,map_zero] using h
  have p0 := entry dp 0 0
  have p1 := entry dp 1 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,diag,t01,t10,b01,b10] at p0 p1
  have t0 : M T 0 0 ≠ 0 := by
    intro z
    have b0 : M B 0 0 = 0 := p0.resolve_left (by simpa [z] using fn)
    have bz := nonzero_digit bn b01 b10 b0
    exact nonzero_digit tn t01 t10 z (p1.resolve_right bz)
  have td : (M T).det = 0 := by
    by_contra hn
    exact bt ((isUnit_map_iff M T).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)))
  rw [Matrix.det_fin_two,t01,zero_mul,sub_zero] at td
  have t1 := (mul_eq_zero.mp td).resolve_left t0
  have diff : M T 0 0 - f ≠ 0 := by
    intro z
    apply en
    apply M.injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,t01,t10,t1,sub_eq_zero.mp z]
  have b0 : M B 0 0 = 0 := p0.resolve_left diff
  have b1 := nonzero_digit bn b01 b10 b0
  let c := (M T 0 0 - f) / f
  refine ⟨⟨c, div_ne_zero diff fn, ?_⟩, ?_⟩
  · apply M.injective
    simp only [map_sub, map_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag,t01,t10,t1,c,div_mul_cancel₀ _ fn]
  · intro z
    have w : M B * M B = 0 := by simpa only [map_mul,map_zero] using congrArg M z
    have w1 := entry w 1 1
    exact (mul_ne_zero b1 b1) (by simpa [Matrix.mul_apply,Fin.sum_univ_two,b10] using w1)

/-- The global square-rank lower bound survives on a two-state component as
nonzero square, even for a component with incoming and outgoing edges. -/
theorem twoState_strict_f_square_ne_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e) :
    componentMinor I e .f * componentMinor I e .f ≠ 0 := by
  classical
  let G := leading I .f
  have supp : Supported (returnsTo I) G := leading_supported I (a := .f) trivial
  have ss : Supported (returnsTo I) (G * G) := by
    intro i j hn
    by_contra h
    apply hn
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_contra nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    exact h (returns_trans I (supp _ _ a) (supp _ _ b))
  have ge := (strict_square_f_rank I hw h00 hs)
  rw [pow_two] at ge
  have three := ge.trans (rank_localBlock I o (G*G) ss)
  intro z
  have inside (i j : Fin 2) : (G*G) (e i) (e j) = 0 := by
    have ij := congrArg (fun M : Mat₂ => M i j) z
    change _ = (0 : ℝ) at ij
    rw [← ij, Matrix.mul_apply, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro k hk
      by_contra nz
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
      have hi := (hc (e i)).mpr ⟨i,rfl⟩
      have hj := (hc (e j)).mpr ⟨j,rfl⟩
      exact hk ((hc k).mp ⟨returns_trans I (supp _ _ b) hj.1, returns_trans I hi.2 (supp _ _ a)⟩)
    · intro k
      rfl
  let d : Fin 4 → ℝ := fun i => if i ∈ Set.range e then 0 else 1
  have dz (u : Fin 2) : d (e u) = 0 := if_pos ⟨u,rfl⟩
  have doo (i : Fin 4) (hi : i ∉ Set.range e) : d i = 1 := if_neg hi
  have dd : localBlock I o (G*G) = Matrix.diagonal d := by
    ext i j
    by_cases hi : i ∈ Set.range e
    · obtain ⟨u,rfl⟩ := hi
      by_cases hj : j ∈ Set.range e
      · obtain ⟨v,rfl⟩ := hj
        simp [localBlock, hc, inside, Matrix.diagonal, dz]
      · have neq : e u ≠ j := fun h => hj ⟨u,h⟩
        simp [localBlock, hc, hj, Matrix.one_apply_ne neq, Matrix.diagonal, neq]
    · simp [localBlock, hc, hi, Matrix.one_apply, Matrix.diagonal, doo i hi]
  have equiv : {i // d i ≠ 0} ≃ ↥((Set.range e)ᶜ) :=
    Equiv.subtypeEquivRight fun i => by
      change d i ≠ 0 ↔ i ∉ Set.range e
      by_cases hi : i ∈ Set.range e
      · obtain ⟨u,rfl⟩ := hi
        simp only [dz, ne_self_iff_false, Set.mem_range_self, not_true_eq_false]
      · exact ⟨fun _ => hi, fun _ => (doo i hi).trans_ne one_ne_zero⟩
  rw [dd, Matrix.rank_diagonal, Fintype.card_congr equiv, Fintype.card_compl_set,
    Fintype.card_range] at three
  exact (by decide : ¬ 3 ≤ Fintype.card (Fin 4) - Fintype.card (Fin 2)) three

/-- A singular binary zero has complementary image and kernel lines on any
actual two-state component of a strict candidate. -/
theorem twoState_strict_singular_f_split (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hf : (localDigit I o .f).det = 0) :
    let F := (componentMinor I e .f).mulVecLin
    finrank ℝ F.range = 1 ∧ finrank ℝ (F * F).range = 1 ∧ IsCompl F.range F.ker := by
  let F := (componentMinor I e .f).mulVecLin
  have rank : finrank ℝ F.range = 1 := twoState_strict_singular_minor_rank_one I o e hc hw h00 hs trivial hf
  have sqne : (F*F).range ≠ ⊥ := by
    intro q
    have hz := LinearMap.range_eq_bot.mp q
    apply twoState_strict_f_square_ne_zero I hw h00 hs o e hc
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact LinearMap.congr_fun hz x
  have lower := Submodule.one_le_finrank_iff.mpr sqne
  have upper := Submodule.finrank_mono (LinearMap.range_comp_le_range F F)
  change finrank ℝ (F*F).range ≤ finrank ℝ F.range at upper
  have sq : finrank ℝ (F*F).range = 1 := lower.antisymm' (upper.trans rank.le)
  refine ⟨rank, sq, (Submodule.isCompl_iff_disjoint _ _ F.finrank_range_add_finrank_ker.symm.le).mpr ?_⟩
  apply Submodule.disjoint_ker_of_finrank_le
  rw [← LinearMap.range_comp]
  exact rank.le.trans sq.ge

/-- Every singular binary supplies its adjacent endpoint trit as a two-sided
pad. The middle trit always works. If exactly one binary is singular, that
binary itself is a two-sided pad as well. The binary actions commute. -/
theorem twoState_singular_binary_padding (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hb : (localDigit I o .d1).det = 0)
    (sing : (localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0) :
    let D := fun a => (componentMinor I e a).mulVecLin
    let E := D .t - D .f
    Commute (D .f) (D .t) ∧ Commute (D .f) (D .d1) ∧ TwoSidedPad E (D .d1) ∧
      ((localDigit I o .f).det = 0 → TwoSidedPad E (D .d0)) ∧
      ((localDigit I o .t).det = 0 → TwoSidedPad E (D .d2)) ∧
      ((localDigit I o .t).det ≠ 0 → TwoSidedPad E (D .f)) ∧
      ((localDigit I o .f).det ≠ 0 → TwoSidedPad E (D .t)) := by
  let D := fun a => (componentMinor I e a).mulVecLin
  have rel := componentMinor_linearRadix I o e hc hw
  have rk {a : Sym} (hd : IsDigit a) (s : (localDigit I o a).det = 0) :
      finrank ℝ (D a).range = 1 := twoState_strict_singular_minor_rank_one I o e hc hw h00 hs hd s
  have nonzero {a : Sym} (hd : IsDigit a) : D a ≠ 0 := by
    intro z
    have lo := twoState_strict_minor_rank_ge_one I o e hc hw h00 hs hd
    change 1 ≤ finrank ℝ (D a).range at lo
    simp [z] at lo
  have nonunit {a : Sym} (hd : IsDigit a) (s : (localDigit I o a).det = 0) : ¬ IsUnit (D a) := by
    intro u
    have q := rk hd s
    rw [LinearMap.range_eq_top.mpr ((Module.End.isUnit_iff _).mp u).2, finrank_top,
      Module.finrank_fin_fun] at q
    omega
  have unit {a : Sym} (s : (localDigit I o a).det ≠ 0) : IsUnit (D a) :=
    (Module.End.isUnit_iff _).mpr (twoState_minor_bijective_of_regular I o e hc a s)
  by_cases hf : (localDigit I o .f).det = 0
  · obtain ⟨rf, _, split⟩ := twoState_strict_singular_f_split I hw h00 hs o e hc hf
    obtain ⟨ft, fb, pa, pb, pc, pf⟩ := rel.singular_middle_plane_diagonal (by simp) rf split
      (nonunit trivial hb) (nonzero trivial) (nonzero trivial) (nonzero trivial)
    exact ⟨ft, fb, pb, fun _ => pa, fun ht => pc (nonunit trivial ht),
      fun ht => pf (unit ht), fun hn => (hn hf).elim⟩
  · have ht := sing.resolve_left hf
    have rt := rk (a := .t) trivial ht
    have split := rel.reverse_digits.image_ker_compl_of_regular_binary_one
      (twoState_minor_bijective_of_regular I o e hc .f hf) (rt.trans (rk (a := .d1) trivial hb).symm)
    obtain ⟨tf, tb, pc, pb, _, pt⟩ := rel.reverse_digits.singular_middle_plane_diagonal
      (by simp) rt split (nonunit trivial hb) (nonzero trivial) (nonzero trivial) (nonzero trivial)
    have fb : Commute (D .f) (D .d1) := by
      have l := pb.1
      have r := pb.2
      rw [sub_mul, sub_eq_zero] at l
      rw [mul_sub, sub_eq_zero] at r
      exact l.trans (tb.eq.trans r.symm)
    exact ⟨tf.symm, fb, neg_pad pb, fun h => (hf h).elim, fun _ => neg_pad pc,
      fun h => (h ht).elim, fun _ => neg_pad (pt (unit hf))⟩

private theorem power_ne_zero_on_split_plane {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S E : Module.End ℝ V} (dim : finrank ℝ V = 2)
    (rank : finrank ℝ S.range = 1) (split : IsCompl S.range S.ker)
    (comm : Commute S E) (nz : E ≠ 0) (k : ℕ) : E^k ≠ 0 := by
  obtain ⟨b, f, fnz, diag⟩ := singular_binary_basis dim rank split
  let M := LinearMap.toMatrixAlgEquiv b
  have eqn : M S * M E = M E * M S := by rw [← map_mul, comm.eq, map_mul]
  change M S = _ at diag
  rw [diag] at eqn
  have l := congrArg (fun X : Mat₂ => X 0 1) eqn
  have r := congrArg (fun X : Mat₂ => X 1 0) eqn
  simp [Matrix.mul_apply, Fin.sum_univ_two, fnz] at l r
  let d := fun i => M E i i
  have diagonal : M E = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, d, l, r]
  have ne : ∃ i, d i ≠ 0 := by
    by_contra! all
    apply nz
    apply M.injective
    rw [map_zero, diagonal, show d = (fun _ => 0) from funext all, Matrix.diagonal_zero]
  obtain ⟨i, di⟩ := ne
  intro z
  have pk := congrArg M z
  rw [map_pow, map_zero, diagonal, Matrix.diagonal_pow] at pk
  exact pow_ne_zero k di (by simpa using congrArg (fun X : Mat₂ => X i i) pk)

/-- With a singular binary, disagreement on the minor produces a nonzero pure
difference word at every length. This realizes persistence without interleaving
copies of binary zero. -/
theorem twoState_singular_binary_difference_powers (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hb : (localDigit I o .d1).det = 0)
    (sing : (localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0) :
    let D := fun a => (componentMinor I e a).mulVecLin
    D .t ≠ D .f → ∀ k : ℕ, (D .t - D .f)^k ≠ 0 := by
  let D := fun a => (componentMinor I e a).mulVecLin
  have ft := (twoState_singular_binary_padding I hw h00 hs o e hc hb sing).1
  change D .t ≠ D .f → ∀ k : ℕ, (D .t - D .f)^k ≠ 0
  intro neq k
  by_cases hf : (localDigit I o .f).det = 0
  · obtain ⟨rf, _, split⟩ := twoState_strict_singular_f_split I hw h00 hs o e hc hf
    exact power_ne_zero_on_split_plane (by simp) rf split (ft.sub_right (Commute.refl _))
      (sub_ne_zero.mpr neq) k
  · have ht := sing.resolve_left hf
    have rt := twoState_strict_singular_minor_rank_one I o e hc hw h00 hs (a := .t) trivial ht
    have rb := twoState_strict_singular_minor_rank_one I o e hc hw h00 hs (a := .d1) trivial hb
    have rel := componentMinor_linearRadix I o e hc hw
    have split := rel.reverse_digits.image_ker_compl_of_regular_binary_one
      (twoState_minor_bijective_of_regular I o e hc .f hf) (rt.trans rb.symm)
    exact power_ne_zero_on_split_plane (by simp) rt split ((Commute.refl _).sub_right ft.symm)
      (sub_ne_zero.mpr neq) k

/-- Exact persistence test on the original padded component. -/
theorem twoState_singular_binary_persistent_iff (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hb : (localDigit I o .d1).det = 0)
    (sing : (localDigit I o .f).det = 0 ∨ (localDigit I o .t).det = 0) :
    (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) ↔
      (componentMinor I e .t).mulVecLin ≠ (componentMinor I e .f).mulVecLin := by
  let D := fun a => (componentMinor I e a).mulVecLin
  constructor
  · intro hp eqn
    obtain ⟨w, hwc, nz⟩ := componentMinor_persistent_of_local I o e hc hp 1
    apply nz
    unfold DifferenceSpace.word
    rw [eqn, sub_self]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨true, List.count_pos_iff.mp hwc, rfl⟩
  · intro ne k
    let w := List.replicate k true
    refine ⟨w, by simp [w], ?_⟩
    intro z
    have onMinor : DifferenceSpace.word (D .f) (D .t - D .f) w = 0 := by
      apply LinearMap.ext
      intro x
      have eqn := componentProject_word I o e hc w (componentInclude e x)
      rw [componentProject_include, difference_word_apply, z, Matrix.zero_mulVec, map_zero] at eqn
      exact eqn.symm
    apply twoState_singular_binary_difference_powers I hw h00 hs o e hc hb sing ne k
    simpa [DifferenceSpace.word, w] using onMinor

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.LinearRadix.singular_middle_plane_diagonal
#print axioms LogicUnity.Lanes.AstraC4.both_singular_plane_difference_scale
#print axioms LogicUnity.Lanes.AstraC4.twoState_strict_f_square_ne_zero
#print axioms LogicUnity.Lanes.AstraC4.twoState_strict_singular_f_split
#print axioms LogicUnity.Lanes.AstraC4.twoState_singular_binary_padding
#print axioms LogicUnity.Lanes.AstraC4.twoState_singular_binary_difference_powers
#print axioms LogicUnity.Lanes.AstraC4.twoState_singular_binary_persistent_iff
