import LogicUnity.Lanes.AstraC4.TZeroClosure

/-! Bounds for a matching first singleton feeding an unequal t-zero singleton. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem npq_sink_product (I : MatrixInterp 4) (i : Fin 4) (sink : SinkSingleton I i)
    (a b : Sym) (ha : IsDigit a) (j : Fin 5) :
    I.eval [a,b] i.castSucc j = leading I a i i * I.mat b i.castSucc j +
      I.mat a i.castSucc (Fin.last 4) * (if j = Fin.last 4 then 1 else 0) := by
  rw [MatrixInterp.eval, MatrixInterp.eval, MatrixInterp.eval, Matrix.mul_one,
    Matrix.mul_apply, Fin.sum_univ_castSucc, I.bottom_row, Finset.sum_eq_single i]
  · rfl
  · intro k _ hk
    change leading I a i k * _ = 0
    rw [sink a ha k hk, zero_mul]
  · simp

private theorem npq_sink_equal (I : MatrixInterp 4) (i : Fin 4) (sink : SinkSingleton I i)
    (hw : I.WeaklyOrients) (matchN : leading I .t i i = leading I .f i i)
    (pos : 0 < leading I .f i i) :
    leading I .d0 i i = leading I .d1 i i ∧ leading I .d2 i i = leading I .d1 i i := by
  have h := digit_eq_diagonal I hw (r := .f1) trivial i.castSucc
  have k := digit_eq_diagonal I hw (r := .f2) trivial i.castSucc
  have prod (a b : Sym) (ha : IsDigit a) :
      I.eval [a,b] i.castSucc i.castSucc = leading I a i i * leading I b i i := by
    rw [npq_sink_product I i sink a b ha, if_neg i.castSucc_ne_last, mul_zero, add_zero]
    rfl
  simp only [Rule.lhs, Rule.rhs, prod .f _ trivial, prod .d0 _ trivial, prod .d1 _ trivial,
    matchN] at h k
  exact ⟨mul_right_cancel₀ pos.ne' (h.symm.trans (mul_comm _ _)),
    mul_left_cancel₀ pos.ne' (k.trans (mul_comm _ _))⟩

/-- A matching sink cannot have a common trit scale larger than both
the binary scale and one. This uses visibility even for a pure translation. -/
theorem strict_matching_sink_trit_bound (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) (i : Fin 4) (sink : SinkSingleton I i)
    (matchN : leading I .t i i = leading I .f i i) :
    leading I .d1 i i ≤ max 1 (leading I .f i i) := by
  let n := fun a => leading I a i i
  let x := fun a => I.mat a i.castSucc (Fin.last 4)
  have nn (a : Sym) : 0 ≤ x a := I.nonneg a _ _
  have nd (a : Sym) : 0 ≤ n a := I.nonneg a _ _
  have mt : n .t = n .f := matchN
  have rad {q : Rule} {a b c d : Sym} (l : q.lhs = [a,b]) (r : q.rhs = [c,d])
      (ha : IsDigit a) (hc : IsDigit c) : n c * x d + x c ≤ n a * x b + x a := by
    have e := hw q i.castSucc (Fin.last 4)
    rw [l, r, npq_sink_product I i sink _ _ ha, npq_sink_product I i sink _ _ hc,
      if_pos rfl, mul_one, mul_one] at e
    exact e
  have f1 := rad (q:=.f1) rfl rfl trivial trivial
  have f2 := rad (q:=.f2) rfl rfl trivial trivial
  have t0 := rad (q:=.t0) rfl rfl trivial trivial
  have t1 := rad (q:=.t1) rfl rfl trivial trivial
  have t2 := rad (q:=.t2) rfl rfl trivial trivial
  have tr := rad (q:=.tR) rfl rfl trivial trivial
  rw [mt] at t0 t1 t2 tr
  by_contra! bad
  obtain ⟨h1, hf⟩ : 1 < n .d1 ∧ n .f < n .d1 := max_lt_iff.mp bad
  have zeros : x .f = 0 ∧ x .t = 0 ∧ x .d0 = 0 ∧ x .d1 = 0 ∧ x .d2 = 0 ∧ x .rmark = 0 := by
    rcases (nd .f).eq_or_lt with zero | pos
    · rw [←zero, zero_mul, zero_add] at f1 f2 t0 t1
      have xf : x .f = 0 := by
        by_contra ne
        linarith only [f2, nn .d1, mul_lt_mul_of_pos_right h1 (lt_of_le_of_ne (nn .f) (Ne.symm ne))]
      have xt : x .t = 0 := by
        by_contra ne
        linarith only [t0, nn .d1, mul_lt_mul_of_pos_right h1 (lt_of_le_of_ne (nn .t) (Ne.symm ne))]
      have fr := (sinkSingleton_right_marker I i sink hw (Fin.last 4)).1
      change x .rmark ≤ n .f * x .rmark + x .f * _ at fr
      rw [←zero, zero_mul, xf, zero_mul] at fr
      exact ⟨xf, xt, by linarith only [f1, nn .d0, mul_nonneg (nd .d0) (nn .t), xf],
        by linarith only [f2, nn .d1, mul_nonneg (nd .d1) (nn .f), xf],
        by linarith only [t1, nn .d2, mul_nonneg (nd .d2) (nn .f), xt],
        by linarith only [fr, nn .rmark]⟩
    obtain ⟨_, eq⟩ := npq_sink_equal I i sink hw matchN pos
    change n .d2 = n .d1 at eq
    rw [eq] at t2 tr t1
    have cy : x .d2 ≤ x .t := by
      linarith only [tr, mul_le_mul_of_nonneg_right hf.le (nn .rmark)]
    have xt : x .t = 0 := by
      by_contra ne
      have p := lt_of_le_of_ne (nn .t) (Ne.symm ne)
      rcases le_total (n .f) 1 with h | h
      · linarith only [t2, mul_le_mul_of_nonneg_right h (nn .d2), mul_lt_mul_of_pos_right h1 p]
      · linarith only [t2, mul_le_mul_of_nonneg_left cy (sub_nonneg.mpr h), mul_lt_mul_of_pos_right hf p]
    have c := le_antisymm (cy.trans_eq xt) (nn .d2)
    rw [xt, c, add_zero, add_zero] at tr
    have R : x .rmark = 0 := by
      by_contra ne
      exact (not_lt_of_ge tr) (mul_lt_mul_of_pos_right hf (lt_of_le_of_ne (nn .rmark) (Ne.symm ne)))
    rw [c, mul_zero, zero_add] at f2
    have xf : x .f = 0 := by
      by_contra ne
      linarith only [f2, nn .d1, mul_lt_mul_of_pos_right h1 (lt_of_le_of_ne (nn .f) (Ne.symm ne))]
    have b : x .d1 = 0 := by linarith only [f2, xf, nn .d1, mul_nonneg (nd .d1) (nn .f)]
    rw [b, mul_zero, zero_add] at f1
    exact ⟨xf, xt, by linarith only [f1, xf, nn .d0, mul_nonneg (nd .d0) (nn .t)], b, c, R⟩
  obtain ⟨xf,xt,a,b,c,R⟩ := zeros
  rcases sinkSingleton_seen I i sink h00 hw hs with ⟨d,hd,hp⟩ | mark | mark
  · change 0 < x d at hp
    cases d <;> first | exact False.elim hd | (rw [xf] at hp; exact lt_irrefl _ hp) |
      (rw [xt] at hp; exact lt_irrefl _ hp) | (rw [a] at hp; exact lt_irrefl _ hp) |
      (rw [b] at hp; exact lt_irrefl _ hp) | (rw [c] at hp; exact lt_irrefl _ hp)
  · obtain ⟨lo,hi⟩ := sinkSingleton_of_positive_marker_entry I i sink hw 0 mark
    obtain ⟨_,e⟩ := npq_sink_equal I i sink hw matchN (lt_of_lt_of_le zero_lt_one lo)
    rw [e,matchN] at hi
    exact not_le_of_gt hf hi
  · exact not_lt_of_ge R.le mark

private theorem npq_scales {s u v h X Y a b : ℝ}
    (sp : 0 < s) (up : 0 ≤ u) (hp : 0 < h) (xp : 0 ≤ X) (yp : 0 ≤ Y) (ap : 0 ≤ a)
    (ne : s * X ≠ (s-u) * Y)
    (f0 : v * X + a * s ≤ u * a + X * h)
    (f1 : v * Y + a * s ≤ u * b + X * h)
    (t0 : b * s ≤ Y * h) :
    s * v ≤ max s u * h ∧
      (s * X < (s-u) * Y → v < h) := by
  have combined : s * v * Y + s * s * a ≤ h * (s * X + u * Y) := by
    linarith only [mul_le_mul_of_nonneg_left f1 sp.le, mul_le_mul_of_nonneg_left t0 up]
  constructor
  · rcases le_total u s with us | su
    · rw [max_eq_left us]
      rcases xp.eq_or_lt with x0 | x
      · rw [←x0, mul_zero] at ne combined
        have y := lt_of_le_of_ne yp (fun e => ne (by rw [←e, mul_zero]))
        apply le_of_mul_le_mul_right _ y
        linarith only [combined, mul_nonneg (mul_nonneg sp.le sp.le) ap,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right us hp.le) yp]
      · apply mul_le_mul_of_nonneg_left _ sp.le
        apply le_of_mul_le_mul_right _ x
        linarith only [f0, mul_le_mul_of_nonneg_right us ap]
    · rw [max_eq_right su]
      have d : 0 < s*X - (s-u)*Y := sub_pos.mpr (lt_of_le_of_ne
        (le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr su) yp) (mul_nonneg sp.le xp))
        (Ne.symm ne))
      apply le_of_mul_le_mul_right _ d
      linarith only [mul_le_mul_of_nonneg_left f0 (mul_nonneg sp.le sp.le),
        mul_le_mul_of_nonneg_left combined (sub_nonneg.mpr su)]
  · intro neg
    have y : 0 < Y := lt_of_le_of_ne yp (by
      intro ey
      rw [←ey, mul_zero] at neg
      exact not_lt_of_ge (mul_nonneg sp.le xp) neg)
    apply lt_of_mul_lt_mul_left _ (mul_nonneg sp.le y.le)
    linarith only [combined, mul_nonneg (mul_nonneg sp.le sp.le) ap, mul_lt_mul_of_pos_left neg hp]

private theorem npq_two_rows (I : MatrixInterp 4) (first mid : Fin 1 ↪ Fin 4)
    (pair : Fin 2 ↪ Fin 4) (ord : ThreeComponentOrder I first mid pair)
    (a b : Sym) (ha : IsDigit a) :
    I.eval [a,b] (mid 0).castSucc (first 0).castSucc =
      leading I a (mid 0) (mid 0) * leading I b (mid 0) (first 0) +
      leading I a (mid 0) (first 0) * leading I b (first 0) (first 0) := by
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0,rfl⟩
  have n : ord.level (first 0) = 0 := (ord.first_iff _).mpr ⟨0,rfl⟩
  have ne : mid 0 ≠ first 0 := by intro e; rw [e] at m; omega
  have e := congrFun (congrFun (leading_eval I [a,b]) (mid 0)) (first 0)
  simp only [Matrix.submatrix_apply, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at e
  rw [e, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {mid 0,first 0})]
  · simp [ne]
  · intro j _ h
    have hi : ord.level j ≠ 1 := by
      intro ej
      obtain ⟨k,rfl⟩ := (ord.middle_iff j).mp ej
      fin_cases k
      exact h (by simp)
    have hj : ord.level j ≠ 0 := by
      intro ej
      obtain ⟨k,rfl⟩ := (ord.first_iff j).mp ej
      fin_cases k
      exact h (by simp)
    rw [ord.zero a ha _ _ (by omega), zero_mul]

private theorem npq_rank (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (z : leading I .d1 (mid 0) (mid 0) = 0)
    (link : leading I .d1 (mid 0) (first 0) = 0) :
    leading I .d1 (first 0) (first 0) ≠ 0 := by
  intro zero
  let M := leading I .d1
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0,rfl⟩
  have n : ord.level (first 0) = 0 := (ord.first_iff _).mpr ⟨0,rfl⟩
  have coords (k : Fin 4) (hk : ord.level k ≠ 2) : k = first 0 ∨ k = mid 0 := by
    rcases show ord.level k = 0 ∨ ord.level k = 1 by omega with e|e
    · obtain ⟨j,rfl⟩ := (ord.first_iff _).mp e
      exact Or.inl (congrArg first (Subsingleton.elim _ _))
    · obtain ⟨j,rfl⟩ := (ord.middle_iff _).mp e
      exact Or.inr (congrArg mid (Subsingleton.elim _ _))
  have rows (i j : Fin 4) (h : i ∉ Set.range pair) : M i j = 0 := by
    have hi := mt (ord.last_iff i).mp h
    by_cases lt : ord.level i < ord.level j
    · exact ord.zero .d1 trivial _ _ lt
    rcases coords i hi with rfl|rfl <;> rcases coords j (by omega) with rfl|rfl
    · exact zero
    · omega
    · exact link
    · exact z
  have fact : (1 : Block).submatrix id pair * M.submatrix pair id = M := by
    ext i j
    conv_rhs => rw [← Matrix.one_mul M, Matrix.mul_apply]
    rw [Matrix.mul_apply]
    apply Fintype.sum_of_injective pair pair.injective
    · intro k hk
      rw [rows k j hk, mul_zero]
    · intro k
      rfl
  have low : 3 ≤ M.rank := strict_rank_ge_three I hw h00 hs (s:=.d1) trivial
  have high : M.rank ≤ 2 := by
    rw [←fact]
    exact (Matrix.rank_mul_le_right _ _).trans (by simpa using (M.submatrix pair id).rank_le_card_height)
  omega

/-- In NPQ the middle trit-zero scale has an upper bound controlled by
the binary scales and the visible first singleton. The negative sign of
the binary commutator forces a strict loss. -/
theorem strict_finite_npq_tZero_scales (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (z : leading I .t (mid 0) (mid 0) = 0)
    (z1 : leading I .d1 (mid 0) (mid 0) = 0) :
    let s := leading I .f (first 0) (first 0)
    let u := leading I .f (mid 0) (mid 0)
    let v := leading I .d0 (mid 0) (mid 0)
    let h := leading I .d1 (first 0) (first 0)
    let X := leading I .f (mid 0) (first 0)
    let Y := leading I .t (mid 0) (first 0)
    h ≤ max 1 s ∧ s * v ≤ max s u * h ∧
    (s * X < (s-u) * Y → v < h) ∧
    ((s = 0 ∧ 0 < Y ∧ v * Y ≤ u * leading I .d1 (mid 0) (first 0) + X * h) ∨
      (0 < s ∧ 0 < h ∧ leading I .d0 (first 0) (first 0) = h ∧
        leading I .d2 (first 0) (first 0) = h)) := by
  let n := fun a => leading I a (first 0) (first 0)
  let p := fun a => leading I a (mid 0) (mid 0)
  let b := fun a => leading I a (mid 0) (first 0)
  have np (a : Sym) : 0 ≤ p a := I.nonneg a _ _
  have nn (a : Sym) : 0 ≤ n a := I.nonneg a _ _
  have nb (a : Sym) : 0 ≤ b a := I.nonneg a _ _
  have sink := three_component_first_singleton_sink I first mid pair ord
  have mt : n .t = n .f := (strict_leftmost_pair_singleton_pattern I hw h00 hs first mid pair ord o hc).1
  have ne : n .f * b .f ≠ (n .f - p .f) * b .t :=
    strict_finite_npq_tZero_link I hw h00 hs first mid pair ord o hc finite z
  have rad {q : Rule} {a c d e : Sym} (l : q.lhs = [a,c]) (r : q.rhs = [d,e])
      (ha : IsDigit a) (hd : IsDigit d) :
      p d * b e + b d * n e ≤ p a * b c + b a * n c := by
    have w := hw q (mid 0).castSucc (first 0).castSucc
    rw [l,r,npq_two_rows I first mid pair ord _ _ ha,npq_two_rows I first mid pair ord _ _ hd] at w
    exact w
  have f0 := rad (q:=.f0) rfl rfl trivial trivial
  have f1 := rad (q:=.f1) rfl rfl trivial trivial
  have t0 := rad (q:=.t0) rfl rfl trivial trivial
  change p .t = 0 at z
  change p .d1 = 0 at z1
  rw [mt] at f1
  rw [mt,z,z1,zero_mul,zero_mul,zero_add,zero_add] at t0
  dsimp only
  refine ⟨strict_matching_sink_trit_bound I hw h00 hs _ sink mt, ?_⟩
  rcases (nn .f).eq_or_lt with zero|pos
  · have y : 0 < b .t := lt_of_le_of_ne (nb .t) (fun h =>
      ne (by rw [←zero,←h,zero_mul,mul_zero]))
    rw [←zero,mul_zero,add_zero] at f1
    refine ⟨?_, ?_, Or.inl ⟨zero.symm,y,?_⟩⟩
    · change n .f * p .d0 ≤ max (n .f) (p .f) * n .d1
      rw [←zero,zero_mul]
      exact mul_nonneg (le_max_left _ _) (nn .d1)
    · change n .f * b .f < (n .f - p .f) * b .t → _
      rw [←zero,zero_mul,zero_sub]
      exact fun lt => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (np .f)) y.le) lt).elim
    · exact f1
  obtain ⟨a,c⟩ := npq_sink_equal I _ sink hw mt pos
  change n .d0 = n .d1 at a
  rw [a] at f0 t0
  have hp : 0 < n .d1 := by
    by_contra! small
    have e := le_antisymm small (nn .d1)
    rw [e,mul_zero] at t0
    have l : b .d1 = 0 := le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; exact t0) pos) (nb .d1)
    exact npq_rank I hw h00 hs first mid pair ord z1 l e
  obtain ⟨bound,loss⟩ := npq_scales pos (np .f) hp (nb .f) (nb .t) (nb .d0) ne f0 f1 t0
  exact ⟨bound,loss,Or.inr ⟨pos,hp,a,c⟩⟩

end LogicUnity.Lanes.AstraC4
#print axioms LogicUnity.Lanes.AstraC4.strict_matching_sink_trit_bound
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_npq_tZero_scales
