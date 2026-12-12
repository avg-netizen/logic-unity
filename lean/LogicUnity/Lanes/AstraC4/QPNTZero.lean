import LogicUnity.Lanes.AstraC4.QPNScale

/-! Mixed masks in an interleaved finite QPN pad layout see the marked
tail through the one-dimensional quotient of the first pair. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  Matrix Module DifferenceSpace

noncomputable section

private abbrev M (I : MatrixInterp 4) (a : Sym) := (leading I a).mulVecLin
private abbrev Q (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) (a : Sym) :=
  (componentMinor I pair a).mulVecLin
private abbrev D (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) := Q I pair .t - Q I pair .f
private abbrev mask (I : MatrixInterp 4) := word (M I .f) (M I .t - M I .f)

variable {I : MatrixInterp 4} {pair : Fin 2 ↪ Fin 4} {mid last : Fin 1 ↪ Fin 4}

private theorem project_digit (ord : ThreeComponentOrder I pair mid last)
    (a : Sym) (ha : IsDigit a) (x : V4) :
    componentProject pair (M I a x) = Q I pair a (componentProject pair x) := by
  funext i
  change ∑ j, leading I a (pair i) j * x j =
    ∑ j, leading I a (pair i) (pair j) * x (pair j)
  symm
  apply Fintype.sum_of_injective pair pair.injective
  · intro j hj
    have hi := (ord.first_iff (pair i)).mpr ⟨i, rfl⟩
    have hn := mt (ord.first_iff j).mp hj
    rw [ord.zero a ha _ _ (by omega), zero_mul]
  · intro j
    rfl

private theorem project_mask (ord : ThreeComponentOrder I pair mid last)
    (w : List Bool) (x : V4) :
    componentProject pair (mask I w x) =
      word (Q I pair .f) (D I pair) w (componentProject pair x) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply,
        project_digit ord .f trivial, ih]
    · simp only [word_cons, if_true, Module.End.mul_apply, LinearMap.sub_apply, map_sub,
        project_digit ord .t trivial, project_digit ord .f trivial, ih, D]

private theorem digit_below (ord : ThreeComponentOrder I pair mid last)
    (a : Sym) (ha : IsDigit a) (x : V4) (k : Fin 3)
    (hx : ∀ i, ord.level i < k → x i = 0) :
    ∀ i, ord.level i < k → M I a x i = 0 := by
  intro i hi
  change ∑ j, leading I a i j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : ord.level j < k
  · rw [hx j hj, mul_zero]
  · rw [ord.zero a ha _ _ (by omega), zero_mul]

private theorem singleton_digit (ord : ThreeComponentOrder I pair mid last)
    (a : Sym) (ha : IsDigit a) (x : V4) (k : Fin 3) (e : Fin 1 ↪ Fin 4)
    (fiber : ∀ i, ord.level i = k ↔ i ∈ Set.range e)
    (hx : ∀ i, ord.level i < k → x i = 0) :
    M I a x (e 0) = leading I a (e 0) (e 0) * x (e 0) := by
  change ∑ j, leading I a (e 0) j * x j = _
  have he := (fiber (e 0)).mpr ⟨0, rfl⟩
  rw [Finset.sum_eq_single (e 0)]
  · intro j _ hj
    by_cases lt : ord.level j < k
    · rw [hx j lt, mul_zero]
    · have ne : ord.level j ≠ k := by
        intro eq
        obtain ⟨i, rfl⟩ := (fiber j).mp eq
        fin_cases i
        exact hj rfl
      rw [ord.zero a ha _ _ (by omega), zero_mul]
  · simp

private theorem erase_terminal (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (l : List Bool) (hl : 1 ≤ l.count true) (x : V4)
    (hx : ∀ i, ord.level i < 2 → x i = 0) :
    mask I l x = 0 := by
  induction l generalizing x with
  | nil => simp at hl
  | cons b l ih =>
    cases b
    · simp only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply]
      rw [ih (by simpa using hl) x hx, map_zero]
    · have stays : ∀ i, ord.level i < 2 → mask I l x i = 0 := by
        clear ih hl
        induction l with
        | nil => exact hx
        | cons b l ih =>
          cases b
          · exact digit_below ord .f trivial _ _ ih
          · intro i hi
            exact sub_eq_zero.mpr ((digit_below ord .t trivial _ _ ih i hi).trans
              (digit_below ord .f trivial _ _ ih i hi).symm)
      funext i
      change M I .t (mask I l x) i - M I .f (mask I l x) i = 0
      by_cases hi : ord.level i < 2
      · rw [digit_below ord .t trivial _ _ stays i hi, digit_below ord .f trivial _ _ stays i hi, sub_self]
      · obtain ⟨j, rfl⟩ := (ord.last_iff i).mp (by omega)
        rw [Subsingleton.elim j 0]
        rw [singleton_digit ord .t trivial _ _ last ord.last_iff stays,
          singleton_digit ord .f trivial _ _ last ord.last_iff stays, same, sub_self]

private theorem erase_pair_line (invariant : ∀ x ∈ (D I pair).ker,
      Q I pair .f x ∈ (D I pair).ker)
    (r : List Bool) (hr : 1 ≤ r.count true)
    (x : Fin 2 → ℝ) (hx : x ∈ (D I pair).ker) :
    word (Q I pair .f) (D I pair) r x = 0 := by
  have stays : ∀ w, word (Q I pair .f) (D I pair) w x ∈ (D I pair).ker := by
    intro w
    induction w with
    | nil => exact hx
    | cons b w ih =>
      cases b
      · exact invariant _ ih
      · change D I pair (word (Q I pair .f) (D I pair) w x) ∈ (D I pair).ker
        rw [LinearMap.mem_ker.mp ih]
        exact Submodule.zero_mem _
  induction r with
  | nil => simp at hr
  | cons b r ih =>
    cases b
    · simp only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply]
      rw [ih (by simpa using hr), map_zero]
    · exact LinearMap.mem_ker.mp (stays r)

private theorem mixed_mask_kernel (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (inv : ∀ a, IsDigit a → ∀ x ∈ (D I pair).ker, Q I pair a x ∈ (D I pair).ker)
    (p q : Sym) (hp : IsDigit p) (hq : IsDigit q) (zp : leading I p (mid 0) (mid 0) = 0)
    (l r : List Bool) (hl : 1 ≤ l.count true) (hr : 1 ≤ r.count true)
    (x : V4) (hx : componentProject pair x ∈ (D I pair).ker) :
    mask I l (M I p (mask I r (M I q x))) = 0 := by
  let y := mask I r (M I q x)
  have zero_pair : componentProject pair y = 0 := by
    dsimp only [y]
    rw [project_mask ord, project_digit ord q hq]
    exact erase_pair_line (inv .f trivial) r hr _ (inv q hq _ hx)
  have active : ∀ i, ord.level i < 1 → y i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ := (ord.first_iff i).mp (by omega)
    exact congrFun zero_pair j
  apply erase_terminal ord same l hl
  intro i hi
  by_cases hz : ord.level i < 1
  · exact digit_below ord p hp y 1 active i hz
  · obtain ⟨j, rfl⟩ := (ord.middle_iff i).mp (by omega)
    rw [Subsingleton.elim j 0]
    rw [singleton_digit ord p hp y 1 mid ord.middle_iff active, zp, zero_mul]

private theorem binary_quotient_scale (ord : ThreeComponentOrder I pair mid last)
    (line : (D I pair).range = (D I pair).ker) (dim : finrank ℝ (D I pair).ker = 1)
    (inv : ∀ x ∈ (D I pair).ker, Q I pair .f x ∈ (D I pair).ker) :
    ∃ s : ℝ, ∀ (b : Bool) (x : V4),
      D I pair (componentProject pair (M I (if b then .t else .f) x)) =
        s • D I pair (componentProject pair x) := by
  let d := D I pair
  let B := d.ker.mapQ d.ker (Q I pair .f) inv
  have dimQ : finrank ℝ ((Fin 2 → ℝ) ⧸ d.ker) = 1 :=
    d.quotKerEquivRange.finrank_eq.trans (by rw [line, dim])
  obtain ⟨s, hs, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dimQ B
  have f (v : Fin 2 → ℝ) : d (Q I pair .f v) = s • d v := by
    have e := LinearMap.congr_fun hs (Submodule.Quotient.mk v)
    change (Submodule.Quotient.mk (Q I pair .f v) : (Fin 2 → ℝ) ⧸ d.ker) =
      s • (Submodule.Quotient.mk v : (Fin 2 → ℝ) ⧸ d.ker) at e
    simpa only [map_smul, LinearMap.quotKerEquivRange_apply_mk, Submodule.coe_smul_of_tower]
      using congrArg (fun z => (d.quotKerEquivRange z : Fin 2 → ℝ)) e
  have t (v : Fin 2 → ℝ) : d (Q I pair .t v) = s • d v := by
    have z := LinearMap.mem_ker.mp (show d v ∈ d.ker from line ▸ LinearMap.mem_range_self d v)
    change d (Q I pair .t v - Q I pair .f v) = 0 at z
    rw [map_sub, sub_eq_zero] at z
    exact z.trans (f v)
  refine ⟨s, fun b x => ?_⟩
  cases b
  · rw [show (if false then Sym.t else .f) = .f from rfl, project_digit ord .f trivial, f]
  · rw [show (if true then Sym.t else .f) = .t from rfl, project_digit ord .t trivial, t]

private abbrev tailGap (I : MatrixInterp 4) (w : List Bool) :=
  wordColumn I (binWord w ++ [.rmark]) - wordColumn I [.rmark]

private theorem tailGap_cons (b : Bool) (w : List Bool) :
    tailGap I (b :: w) = tailGap I [b] +
      M I (if b then .t else .f) (tailGap I w) := by
  let a := if b then Sym.t else .f
  change wordColumn I ([a] ++ (binWord w ++ [.rmark])) - wordColumn I [.rmark] =
    (wordColumn I ([a] ++ [.rmark]) - wordColumn I [.rmark]) +
      M I a (wordColumn I (binWord w ++ [.rmark]) - wordColumn I [.rmark])
  have lin : linearWord I [a] = leading I a := by
    simp [AstraC3.linearWord, leading, MatrixInterp.eval]
  simp only [wordColumn_append, lin, map_sub, Matrix.mulVecLin_apply]
  abel

/-- With one difference in each of the two binary masks, an interleaved
pad with zero middle diagonal makes the entire observed tail change
depend on two marked increments and one common binary multiplier. The
second pad may be any digit. The multiplier works for all choices of pads
and masks, including when the pair's binary maps are singular. -/
theorem finite_qpn_mixed_marked_tail_recurrence (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (ne : (componentMinor I pair .t).mulVecLin ≠ (componentMinor I pair .f).mulVecLin)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    let A := fun a => (leading I a).mulVecLin
    let W := word (A .f) (A .t - A .f)
    ∃ s : ℝ, ∀ (p q : Sym), IsDigit p → IsDigit q → leading I p (mid 0) (mid 0) = 0 →
      ∀ (l r : List Bool), 1 ≤ l.count true → 1 ≤ r.count true →
        let H := W l * A p * W r * A q
        let C := fun w => H (wordColumn I (binWord w ++ [.rmark]) - wordColumn I [.rmark])
        C [] = 0 ∧ ∀ (b : Bool) (w : List Bool), C (b :: w) = C [b] + s • C w := by
  obtain ⟨line, dim, inv⟩ := finite_component_difference_line I hw o pair hc ne finite
  obtain ⟨s, scale⟩ := binary_quotient_scale ord line dim (inv .f trivial)
  refine ⟨s, fun p q hp hq zp l r hl hr => ?_⟩
  let H := mask I l * M I p * mask I r * M I q
  have kills (x : V4) (hx : D I pair (componentProject pair x) = 0) : H x = 0 :=
    mixed_mask_kernel ord same inv p q hp hq zp l r hl hr x (LinearMap.mem_ker.mpr hx)
  change H (tailGap I []) = 0 ∧ ∀ (b : Bool) (w : List Bool),
    H (tailGap I (b :: w)) = H (tailGap I [b]) + s • H (tailGap I w)
  refine ⟨by simp [binWord], fun b w => ?_⟩
  have obs (x : V4) : H (M I (if b then .t else .f) x) = s • H x := by
    have z := kills (M I (if b then .t else .f) x - s • x)
      (by rw [map_sub, map_smul, map_sub, map_smul, scale, sub_self])
    simpa only [map_sub, map_smul, sub_eq_zero] using z
  rw [tailGap_cons, map_add, obs]

private abbrev H5 := Fin 5 → ℝ
private abbrev head (x : H5) : V4 := fun i => x i.castSucc
private abbrev fullMask (I : MatrixInterp 4) :=
  word (I.mat .f).mulVecLin (I.mat .t - I.mat .f).mulVecLin

private theorem fullMask_apply (F E : Matrix (Fin 5) (Fin 5) ℝ) (w : List Bool) (x : H5) :
    word F.mulVecLin E.mulVecLin w x = bitTerm F E w *ᵥ x := by
  induction w with
  | nil => simp [bitTerm]
  | cons b w ih =>
    cases b <;> simp [bitTerm, Module.End.mul_apply, ih, Matrix.mulVec_mulVec]

private theorem head_digit (I : MatrixInterp 4) (a : Sym) (x : H5) (hx : x (Fin.last 4) = 0) :
    (I.mat a *ᵥ x) (Fin.last 4) = 0 ∧ head (I.mat a *ᵥ x) = M I a (head x) := by
  constructor
  · simpa only [Matrix.mulVec, dotProduct, I.bottom_row, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using hx
  · funext i
    change (I.mat a *ᵥ x) i.castSucc = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hx, mul_zero, add_zero]
    rfl

private theorem head_mask (I : MatrixInterp 4) (w : List Bool) (x : H5) (hx : x (Fin.last 4) = 0) :
    fullMask I w x (Fin.last 4) = 0 ∧ head (fullMask I w x) = mask I w (head x) := by
  have diff : (leading I .t - leading I .f).mulVecLin = M I .t - M I .f :=
    LinearMap.ext fun x => Matrix.sub_mulVec _ _ x
  obtain ⟨h, e⟩ := homogeneous_difference_on_leading I w x hx
  change head (fullMask I w x) =
    word (M I .f) (leading I .t - leading I .f).mulVecLin w (head x) at e
  rw [diff] at e
  exact ⟨h, e⟩

private theorem affine_coefficient_read (I : MatrixInterp 4) (p q : Sym) (l r w : List Bool) :
    fullSplitCoefficient I [p] (q :: (binWord w ++ [.rmark])) l r -
      fullSplitCoefficient I [p] [q,.rmark] l r =
    M I .lmark (mask I l (M I p (mask I r (M I q (tailGap I w))))) 0 := by
  let u := binWord w ++ [.rmark]
  let x : H5 := fun i => I.eval u i (Fin.last 4) - I.eval [.rmark] i (Fin.last 4)
  have hx : x (Fin.last 4) = 0 := by
    change I.eval u (Fin.last 4) (Fin.last 4) - I.eval [.rmark] (Fin.last 4) (Fin.last 4) = 0
    rw [I.eval_bottom, I.eval_bottom, sub_self]
  obtain ⟨qx, qh⟩ := head_digit I q x hx
  obtain ⟨rx, rh⟩ := head_mask I r _ qx
  obtain ⟨px, ph⟩ := head_digit I p _ rx
  obtain ⟨lx, lh⟩ := head_mask I l _ px
  have h := (head_digit I .lmark _ lx).2
  rw [lh, ph, rh, qh] at h
  have scalar := congrFun h 0
  change (I.mat .lmark *ᵥ fullMask I l (I.mat p *ᵥ fullMask I r (I.mat q *ᵥ x))) 0 =
    M I .lmark (mask I l (M I p (mask I r (M I q (tailGap I w))))) 0 at scalar
  rw [fullMask_apply, fullMask_apply] at scalar
  let W := I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) l * I.mat p *
    bitTerm (I.mat .f) (I.mat .t - I.mat .f) r * I.mat q
  have prod : (W *ᵥ x) 0 =
      M I .lmark (mask I l (M I p (mask I r (M I q (tailGap I w))))) 0 := by
    simpa only [W, Matrix.mulVec_mulVec, Matrix.mul_assoc] using scalar
  rw [← prod]
  have read (tail : List Sym) :
      fullSplitCoefficient I [p] (q :: tail) l r = (W * I.eval tail) 0 (Fin.last 4) := by
    simp only [fullSplitCoefficient, W, MatrixInterp.eval, Matrix.mul_one, Matrix.mul_assoc]
  rw [read, show [q, .rmark] = q :: [.rmark] from rfl, read]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, x, u, mul_sub, Finset.sum_sub_distrib]

/-- The actual mixed affine coefficients in the alternating pad layout
are two single-bit coefficients evaluated by a common scalar recurrence.
All homogenized constants and the original markers are retained. -/
theorem finite_qpn_mixed_affine_tail_fold (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (ne : (componentMinor I pair .t).mulVecLin ≠ (componentMinor I pair .f).mulVecLin)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    ∃ s : ℝ, ∀ (p q : Sym), IsDigit p → IsDigit q → leading I p (mid 0) (mid 0) = 0 →
      ∀ (l r : List Bool), 1 ≤ l.count true → 1 ≤ r.count true →
        let C := fun w =>
          fullSplitCoefficient I [p] (q :: (binWord w ++ [.rmark])) l r -
            fullSplitCoefficient I [p] [q,.rmark] l r
        ∀ w : List Bool, C w = w.foldr (fun b acc => C [b] + s * acc) 0 := by
  obtain ⟨s, recurrence⟩ := finite_qpn_mixed_marked_tail_recurrence I hw pair mid last ord same o hc ne finite
  refine ⟨s, fun p q hp hq zp l r hl hr => ?_⟩
  obtain ⟨base, step⟩ := recurrence p q hp hq zp l r hl hr
  intro C w
  have h : ∀ w, C w = M I .lmark (mask I l (M I p (mask I r (M I q (tailGap I w))))) 0 :=
    affine_coefficient_read I p q l r
  induction w with
  | nil =>
    change C [] = 0
    rw [h]
    simpa only [Module.End.mul_apply, map_zero, Pi.zero_apply] using
      congrArg (fun x : V4 => M I .lmark x 0) base
  | cons b w ih =>
    simp only [Module.End.mul_apply] at step
    rw [h (b :: w), step, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← h, ← h, List.foldr_cons, ih]

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.finite_qpn_mixed_marked_tail_recurrence
#print axioms LogicUnity.Lanes.AstraC4.finite_qpn_mixed_affine_tail_fold
