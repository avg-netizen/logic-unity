import LogicUnity.Lanes.AstraC4.PairEndFiltration
import LogicUnity.Lanes.AstraC4.QPNRegular

/-! A finite end pair leaves a two-coordinate block of singletons.
If the binary actions on this block commute and the middle t entry is
zero, a single t pad kills the local difference. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private def joinTwo (i j : Fin 4) (h : i ≠ j) : Fin 2 ↪ Fin 4 where
  toFun := ![i,j]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h,Ne.symm h]

private theorem joinTwo_mem (i j : Fin 4) (h : i ≠ j) (k : Fin 4) :
    k ∈ Set.range (joinTwo i j h) ↔ k = i ∨ k = j := by
  constructor
  · rintro ⟨l,rfl⟩
    fin_cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem singleton_mem (e : Fin 1 ↪ Fin 4) (k : Fin 4) :
    k ∈ Set.range e ↔ k = e 0 := by
  constructor
  · rintro ⟨l,rfl⟩
    exact congrArg e (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨0,rfl⟩

private theorem t_square (I : MatrixInterp 4) (i j : Fin 4) (h : i ≠ j)
    (lower : ∀ a, IsDigit a → leading I a j i = 0)
    (diag : (leading I .t i i = leading I .f i i ∧ leading I .t j j = 0) ∨
      (leading I .t j j = leading I .f j j ∧ leading I .t i i = 0))
    (eq : leading I .f i i * leading I .t i j + leading I .f i j * leading I .t j j =
      leading I .t i i * leading I .f i j + leading I .t i j * leading I .f j j) :
    let D := fun a => (componentMinor I (joinTwo i j h) a).mulVecLin
    D .f * D .t = D .t * D .f ∧ (D .t - D .f) * D .t = 0 ∧ D .t * (D .t - D .f) = 0 := by
  let M := componentMinor I (joinTwo i j h)
  have comm : M .f * M .t = M .t * M .f := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, M, componentMinor, joinTwo,
        lower .t trivial, lower .f trivial, mul_comm, eq]
  have square : M .t * M .t = M .f * M .t := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, M, componentMinor, joinTwo,
        lower .t trivial, lower .f trivial]
    all_goals rcases diag with ⟨d,z⟩|⟨d,z⟩ <;> rw [d,z] at eq <;>
      simp [d,z] at eq ⊢ <;> first | assumption | linarith only [eq]
  have lift {a b c d : Sym} (p : M a * M b = M c * M d) :
      (M a).mulVecLin * (M b).mulVecLin = (M c).mulVecLin * (M d).mulVecLin := by
    have v := congrArg Matrix.mulVecLin p
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul] at v
    exact v
  dsimp only
  refine ⟨lift comm, ?_, ?_⟩
  · rw [sub_mul, lift square, sub_self]
  · rw [mul_sub, lift square, lift comm, sub_self]

/-- The singleton binary actions must fail to commute in finite QPN
with zero t at the middle coordinate. -/
theorem strict_finite_qpn_tZero_link (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (z : leading I .t (mid 0) (mid 0) = 0) :
    let s := leading I .f (last 0) (last 0)
    let u := leading I .f (mid 0) (mid 0)
    s * leading I .f (last 0) (mid 0) ≠ (s-u) * leading I .t (last 0) (mid 0) := by
  dsimp only
  intro eq
  have matchL := strict_three_component_last_singleton_matching I hw h00 hs pair mid last order
  have m : order.level (mid 0) = 1 := (order.middle_iff _).mpr ⟨0,rfl⟩
  have n : order.level (last 0) = 2 := (order.last_iff _).mpr ⟨0,rfl⟩
  have ne : last 0 ≠ mid 0 := by intro h; rw [h] at n; omega
  let e := joinTwo (last 0) (mid 0) ne
  have ord : TwoComponentOrder I pair e := by
    constructor
    · intro k
      rw [←order.first_iff, joinTwo_mem, ←singleton_mem, ←singleton_mem,
        ←order.last_iff, ←order.middle_iff]
      omega
    · intro a ha i j
      apply order.zero a ha
      have l : order.level (pair i) = 0 := (order.first_iff _).mpr ⟨i,rfl⟩
      fin_cases j
      · change order.level (pair i) < order.level (last 0)
        omega
      · change order.level (pair i) < order.level (mid 0)
        omega
  obtain ⟨comm,_,pad⟩ := t_square I _ _ ne
    (fun a ha => order.zero a ha _ _ (by omega)) (Or.inl ⟨matchL,z⟩)
    (by rw [matchL,z]; linarith only [eq])
  apply no_strict_of_sink_left_binary_one_bit_model I hw h00 _ r hs
  apply sink_pad_model_of_left_context I 6 0 2 (fun _ => [.t])
  intro c _ x w count
  have v := two_component_word_zero_between_optional_digits I pair e ord
    (some .t) none trivial trivial 2 1
    (fun y u hu => LinearMap.congr_fun
      (two_state_minor_word_zero_of_nonpersistent I o pair hc finite u hu) y)
    (fun y u hu => word_left_pad_zero _ _ _ comm pad u hu y) x w (by omega)
  simpa [digitOrIdentity, AstraC3.linearWord, leading, MatrixInterp.eval] using v

/-- The same scalar condition holds in finite NPQ, using a right t pad. -/
theorem strict_finite_npq_tZero_link (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first mid pair) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (z : leading I .t (mid 0) (mid 0) = 0) :
    let s := leading I .f (first 0) (first 0)
    let u := leading I .f (mid 0) (mid 0)
    s * leading I .f (mid 0) (first 0) ≠ (s-u) * leading I .t (mid 0) (first 0) := by
  dsimp only
  intro eq
  have matchF := (strict_leftmost_pair_singleton_pattern I hw h00 hs first mid pair order o hc).1
  have m : order.level (mid 0) = 1 := (order.middle_iff _).mpr ⟨0,rfl⟩
  have n : order.level (first 0) = 0 := (order.first_iff _).mpr ⟨0,rfl⟩
  have ne : mid 0 ≠ first 0 := by intro h; rw [h] at m; omega
  let e := joinTwo (mid 0) (first 0) ne
  have ord : TwoComponentOrder I e pair := by
    constructor
    · intro k
      rw [←order.last_iff, joinTwo_mem, ←singleton_mem, ←singleton_mem,
        ←order.middle_iff, ←order.first_iff]
      omega
    · intro a ha i j
      apply order.zero a ha
      have l : order.level (pair j) = 2 := (order.last_iff _).mpr ⟨j,rfl⟩
      fin_cases i
      · change order.level (mid 0) < order.level (pair j)
        omega
      · change order.level (first 0) < order.level (pair j)
        omega
  obtain ⟨comm,pad,_⟩ := t_square I _ _ ne
    (fun a ha => order.zero a ha _ _ (by omega)) (Or.inr ⟨matchF,z⟩)
    (by rw [matchF,z]; linarith only [eq])
  apply no_strict_of_source_binary_one_padded_bit_model I hw h00 _ r hs
  apply pad_bit_model_of_fixed_binary_digit I true 6 2
  intro x w count
  exact two_component_word_zero_between_optional_digits I e pair ord
    none (some .t) trivial trivial 1 2
    (fun y u hu => word_right_pad_zero _ _ _ comm pad u hu y)
    (fun y u hu => LinearMap.congr_fun
      (two_state_minor_word_zero_of_nonpersistent I o pair hc finite u hu) y) x w (by omega)

private theorem qpn_terminal_nonzero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (z : leading I .d2 (mid 0) (mid 0) = 0)
    (c : leading I .d2 (last 0) (mid 0) = 0) :
    leading I .d2 (last 0) (last 0) ≠ 0 := by
  intro d
  let M := leading I .d2
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0,rfl⟩
  have n : ord.level (last 0) = 2 := (ord.last_iff _).mpr ⟨0,rfl⟩
  have onlyPair (i j : Fin 4) (h : j ∉ Set.range pair) : M i j = 0 := by
    have j0 := mt (ord.first_iff j).mp h
    by_cases hi : ord.level i < ord.level j
    · exact ord.zero .d2 trivial _ _ hi
    have coords (k : Fin 4) (hk : ord.level k ≠ 0) : k = mid 0 ∨ k = last 0 := by
      rw [←singleton_mem, ←singleton_mem, ←ord.middle_iff, ←ord.last_iff]
      omega
    rcases coords i (by omega) with rfl | rfl <;> rcases coords j j0 with rfl | rfl
    · exact z
    · omega
    · exact c
    · exact d
  have fact : M.submatrix id pair * (1 : Block).submatrix pair id = M := by
    ext i j
    conv_rhs => rw [← Matrix.mul_one M, Matrix.mul_apply]
    rw [Matrix.mul_apply]
    apply Fintype.sum_of_injective pair pair.injective
    · intro k hk
      rw [onlyPair i k hk, zero_mul]
    · intro k
      rfl
  have low : 3 ≤ M.rank := strict_rank_ge_three I hw h00 hs (s:=.d2) trivial
  have high : M.rank ≤ 2 := by
    rw [←fact]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (M.submatrix id pair).rank_le_card_width)
  omega

/-- A strict finite QPN t-zero candidate must *strictly* increase the
binary-zero diagonal from the middle to the terminal singleton. -/
theorem strict_finite_qpn_tZero_scale (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (z : leading I .t (mid 0) (mid 0) = 0)
    (z1 : leading I .d1 (mid 0) (mid 0) = 0)
    (z2 : leading I .d2 (mid 0) (mid 0) = 0) :
    leading I .f (mid 0) (mid 0) < leading I .f (last 0) (last 0) := by
  let p := fun a => leading I a (mid 0) (mid 0)
  let n := fun a => leading I a (last 0) (last 0)
  let b := fun a => leading I a (last 0) (mid 0)
  have rad {r : Rule} {a c d e : Sym} (hl : r.lhs = [a,c]) (hr : r.rhs = [d,e])
      (dc : IsDigit c) (de : IsDigit e) :
      b d * p e + n d * b e ≤ b a * p c + n a * b c :=
    last_middle_radix I hw ord hl hr dc de
  have f2 := rad (r:=.f2) rfl rfl trivial trivial
  have t1 := rad (r:=.t1) rfl rfl trivial trivial
  have t2 := rad (r:=.t2) rfl rfl trivial trivial
  have mt : n .t = n .f := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  change p .t = 0 at z
  change p .d1 = 0 at z1
  change p .d2 = 0 at z2
  simp only [mt,z,z1,z2,mul_zero,zero_add] at f2 t1 t2
  have nn (a : Sym) : 0 ≤ b a := I.nonneg a _ _
  have nt (a : Sym) : 0 ≤ n a := I.nonneg a _ _
  have h := strict_finite_qpn_tZero_link I hw h00 hs pair mid last ord o hc finite z
  change n .f * b .f ≠ (n .f - p .f) * b .t at h
  change p .f < n .f
  by_contra! small
  have s := mul_nonneg (sub_nonneg.mpr small) (add_nonneg (nn .d1) (nn .d2))
  have f := mul_nonneg (nt .d1) (nn .f)
  have g := mul_nonneg (nt .d2) (nn .f)
  have zero : n .f * b .f = 0 := by
    rcases (nt .f).eq_or_lt with eq|pos
    · rw [←eq, zero_mul]
    have d : 0 < n .d1 := (sourceSingleton_ternary_of_pos I (last 0)
      (three_component_last_singleton_source I pair mid last ord) h00 hw hs pos).2.2
    have zf : n .d1 * b .f = 0 := by linarith only [s, f, g, f2, t1]
    rw [(mul_eq_zero.mp zf).resolve_left d.ne', mul_zero]
  rw [zero] at h
  obtain ⟨neq,bt⟩ := mul_ne_zero_iff.mp (Ne.symm h)
  have lt := lt_of_le_of_ne small (sub_ne_zero.mp neq)
  have c : b .d2 = 0 := by
    by_contra ne
    have k := mul_pos (sub_pos.mpr lt)
      (add_pos_of_nonneg_of_pos (nn .d1) (lt_of_le_of_ne (nn .d2) (Ne.symm ne)))
    linarith only [k, f, g, f2, t1]
  have d : n .d2 ≠ 0 := qpn_terminal_nonzero I hw h00 hs pair mid last ord z2 c
  rw [c, mul_zero] at t2
  exact (not_lt_of_ge t2) (mul_pos (lt_of_le_of_ne (nt .d2) d.symm)
    (lt_of_le_of_ne (nn .t) bt.symm))

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_finite_qpn_tZero_link
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_npq_tZero_link
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_qpn_tZero_scale
