import LogicUnity.Lanes.AstraC4.PairFiltration

/-! Adjacent digit links into a terminal singleton above an unequal regular middle. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem mul_middle_column (I : MatrixInterp 4)
    {n : ℕ} {first : Fin n ↪ Fin 4} {mid last : Fin 1 ↪ Fin 4}
    (ord : ThreeComponentOrder I first mid last) (M : Matrix (Fin 5) (Fin 5) ℝ)
    (a : Sym) (ad : IsDigit a) (i : Fin 5) :
    (M * I.mat a) i (mid 0).castSucc =
      M i (mid 0).castSucc * leading I a (mid 0) (mid 0) +
      M i (last 0).castSucc * leading I a (last 0) (mid 0) := by
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0, rfl⟩
  have l : ord.level (last 0) = 2 := (ord.last_iff _).mpr ⟨0, rfl⟩
  have ne : (mid 0).castSucc ≠ (last 0).castSucc := by
    intro h
    have same := congrArg ord.level (Fin.castSucc_injective _ h)
    rw [m, l] at same
    contradiction
  have hz (j : Fin 5) (hm : j ≠ (mid 0).castSucc) (hl : j ≠ (last 0).castSucc) :
      I.mat a j (mid 0).castSucc = 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) j hm hl
    · intro _ _
      rw [I.bottom_row, if_neg (Fin.castSucc_ne_last _)]
    · intro hm hl
      have k1 : ord.level k ≠ 1 := by
        intro h
        obtain ⟨u, rfl⟩ := (ord.middle_iff _).mp h
        fin_cases u
        exact hm rfl
      have k2 : ord.level k ≠ 2 := by
        intro h
        obtain ⟨u, rfl⟩ := (ord.last_iff _).mp h
        fin_cases u
        exact hl rfl
      exact ord.zero a ad k (mid 0) (by omega)
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
    ({(mid 0).castSucc, (last 0).castSucc} : Finset (Fin 5)))]
  · simp [ne, leading]
  · intro j _ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [hz j h.1 h.2, mul_zero]

/-- The weak radix inequality in the entry joining the two final singleton blocks. -/
theorem last_middle_radix (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    {n : ℕ} {first : Fin n ↪ Fin 4} {mid last : Fin 1 ↪ Fin 4}
    (ord : ThreeComponentOrder I first mid last)
    {r : Rule} {a b c d : Sym}
    (lhs : r.lhs = [a,b]) (rhs : r.rhs = [c,d]) (bd : IsDigit b) (dd : IsDigit d) :
    leading I c (last 0) (mid 0) * leading I d (mid 0) (mid 0) +
      leading I c (last 0) (last 0) * leading I d (last 0) (mid 0) ≤
    leading I a (last 0) (mid 0) * leading I b (mid 0) (mid 0) +
      leading I a (last 0) (last 0) * leading I b (last 0) (mid 0) := by
  have h := hw r (last 0).castSucc (mid 0).castSucc
  rw [lhs, rhs] at h
  simpa only [MatrixInterp.eval, Matrix.mul_one, mul_middle_column I ord _ b bd,
    mul_middle_column I ord _ d dd, leading, Matrix.submatrix_apply] using h

set_option maxHeartbeats 1000000 in
/-- A regular unequal middle singleton must have three positive ternary links
to the terminal singleton. The terminal binary diagonal bounds both middle
binary diagonals, with the exact losses imposed by the binary links. -/
theorem strict_qpn_regular_terminal_links (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (z : ∀ i, leading I (tritSym i) (mid 0) (mid 0) = 0)
    (hf : 0 < leading I .f (mid 0) (mid 0)) (ht : 0 < leading I .t (mid 0) (mid 0)) :
    let s := fun a => leading I a (mid 0) (mid 0)
    let t := fun a => leading I a (last 0) (last 0)
    let b := fun a => leading I a (last 0) (mid 0)
    0 < t .d1 ∧ (∀ i, 0 < b (tritSym i)) ∧
      t .d1 * b .f ≤ (t .f - s .f) * b .d0 ∧
      t .d1 * b .t ≤ (t .f - s .t) * b .d2 ∧
      s .f ≤ t .f ∧ s .t ≤ t .f := by
  dsimp only
  let s := fun a => leading I a (mid 0) (mid 0)
  let t := fun a => leading I a (last 0) (last 0)
  let b := fun a => leading I a (last 0) (mid 0)
  have sf : 0 < s .f := hf
  have st : 0 < s .t := ht
  have s0 : s .d0 = 0 := z 0
  have s1 : s .d1 = 0 := z 1
  have s2 : s .d2 = 0 := z 2
  have nn (a : Sym) : 0 ≤ b a := I.nonneg a _ _
  have nt (a : Sym) : 0 ≤ t a := I.nonneg a _ _
  have eq : t .t = t .f := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  have link : ∃ a, IsDigit a ∧ 0 < b a :=
    strict_rightmost_pair_singleton_link I hw h00 hs pair mid last ord o hc
  have rad {r : Rule} {a c d e : Sym} (hl : r.lhs = [a,c]) (hr : r.rhs = [d,e])
      (dc : IsDigit c) (de : IsDigit e) :
      b d * s e + t d * b e ≤ b a * s c + t a * b c :=
    last_middle_radix I hw ord hl hr dc de
  have A := rad (r := .f0) rfl rfl trivial trivial
  have B := rad (r := .f1) rfl rfl trivial trivial
  have C := rad (r := .f2) rfl rfl trivial trivial
  have D := rad (r := .t0) rfl rfl trivial trivial
  have E := rad (r := .t1) rfl rfl trivial trivial
  have G := rad (r := .t2) rfl rfl trivial trivial
  simp only [s0, s1, s2, eq, mul_zero, zero_add] at A B C D E G
  have collapse (h0 : b .d0 = 0) (h1 : b .d1 = 0) (h2 : b .d2 = 0) : False := by
    have col (a : Sym) (ha : IsDigit a) (i : Fin 5) (sz : s a = 0) (bz : b a = 0) :
        (I.mat .lmark * I.mat a) i (mid 0).castSucc = 0 := by
      rw [mul_middle_column I ord _ a ha]
      change I.mat .lmark i (mid 0).castSucc * s a + I.mat .lmark i (last 0).castSucc * b a = 0
      simp [sz, bz]
    have seen := sourceSingleton_seen I (last 0)
      (three_component_last_singleton_source I pair mid last ord) h00 hw hs
    have lv := hw .l0 0 (mid 0).castSucc
    have lq := hw .l1 0 (mid 0).castSucc
    simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, col .d0 trivial 0 s0 h0,
      col .d1 trivial 0 s1 h1, ← Matrix.mul_assoc] at lv lq
    rw [mul_middle_column I ord _ .t trivial] at lv
    rw [mul_middle_column I ord _ .f trivial, mul_middle_column I ord _ .f trivial] at lq
    change I.mat .lmark 0 (mid 0).castSucc * s .t + I.mat .lmark 0 (last 0).castSucc * b .t ≤ 0 at lv
    change (I.mat .lmark 0 (mid 0).castSucc * s .f + I.mat .lmark 0 (last 0).castSucc * b .f) * s .f +
      (I.mat .lmark * I.mat .f) 0 (last 0).castSucc * b .f ≤ 0 at lq
    have nnm := I.nonneg .lmark 0 (mid 0).castSucc
    have nm : 0 ≤ (I.mat .lmark * I.mat .f) 0 (last 0).castSucc := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)
    have bf : b .f = 0 := by
      by_contra ne
      have P := mul_pos seen (lt_of_le_of_ne (nn .f) (Ne.symm ne))
      linarith only [lq, mul_nonneg nm (nn .f),
        mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg nnm sf.le) P) sf]
    have bt : b .t = 0 := by
      by_contra ne
      linarith only [lv, mul_nonneg nnm st.le, mul_pos seen (lt_of_le_of_ne (nn .t) (Ne.symm ne))]
    obtain ⟨a, ad, ap⟩ := link
    cases a <;> simp_all [IsDigit]
  have tp : 0 < t .f := by
    by_contra! hn
    have tz := le_antisymm hn (nt .f)
    rw [tz, zero_mul] at A C G
    apply collapse
    · by_contra ne
      linarith only [A, mul_pos (lt_of_le_of_ne (nn .d0) (Ne.symm ne)) sf, mul_nonneg (nt .d0) (nn .f)]
    · by_contra ne
      linarith only [C, mul_pos (lt_of_le_of_ne (nn .d1) (Ne.symm ne)) sf, mul_nonneg (nt .d1) (nn .f)]
    · by_contra ne
      linarith only [G, mul_pos (lt_of_le_of_ne (nn .d2) (Ne.symm ne)) st, mul_nonneg (nt .d2) (nn .t)]
  obtain ⟨e0, e2, p⟩ := sourceSingleton_ternary_of_pos I (last 0)
    (three_component_last_singleton_source I pair mid last ord) h00 hw hs tp
  change t .d0 = t .d1 at e0
  change t .d2 = t .d1 at e2
  change 0 < t .d1 at p
  rw [e0] at A B
  rw [e2] at E G
  have a : 0 < b .d0 := by
    by_contra! h
    have h0 := le_antisymm h (nn .d0)
    rw [h0, mul_zero] at D
    have h1 : b .d1 = 0 := by
      by_contra ne
      linarith only [D, mul_pos (lt_of_le_of_ne (nn .d1) (Ne.symm ne)) st, mul_nonneg p.le (nn .t)]
    rw [h1, mul_zero] at E
    have h2 : b .d2 = 0 := by
      by_contra ne
      linarith only [E, mul_pos (lt_of_le_of_ne (nn .d2) (Ne.symm ne)) sf, mul_nonneg p.le (nn .f)]
    exact collapse h0 h1 h2
  have b1 : 0 < b .d1 := by
    by_contra! h
    rw [le_antisymm h (nn .d1), mul_zero] at B
    linarith only [B, mul_pos a st, mul_nonneg p.le (nn .t)]
  have c : 0 < b .d2 := by
    by_contra! h
    rw [le_antisymm h (nn .d2), mul_zero] at C
    linarith only [C, mul_pos b1 sf, mul_nonneg p.le (nn .f)]
  change 0 < t .d1 ∧ (∀ i, 0 < b (tritSym i)) ∧ _
  refine ⟨p, fun i => by fin_cases i <;> assumption, ?_, ?_, ?_, ?_⟩
  · change t .d1 * b .f ≤ (t .f - s .f) * b .d0
    nlinarith only [A]
  · change t .d1 * b .t ≤ (t .f - s .t) * b .d2
    nlinarith only [G]
  · change s .f ≤ t .f
    exact le_of_mul_le_mul_right (by linarith only [A, mul_nonneg p.le (nn .f)]) a
  · change s .t ≤ t .f
    exact le_of_mul_le_mul_right (by linarith only [G, mul_nonneg p.le (nn .t)]) c

/-- A terminal receiver below either middle binary scale excludes strictness,
including when the receiver has zero binary diagonal. -/
theorem no_strict_of_qpn_regular_terminal_underscale (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (z : ∀ i, leading I (tritSym i) (mid 0) (mid 0) = 0)
    (hf : 0 < leading I .f (mid 0) (mid 0)) (ht : 0 < leading I .t (mid 0) (mid 0))
    (underscale : leading I .f (last 0) (last 0) <
      max (leading I .f (mid 0) (mid 0)) (leading I .t (mid 0) (mid 0))) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨_, _, _, _, fBound, tBound⟩ :=
    strict_qpn_regular_terminal_links I hw h00 hs pair mid last ord o hc z hf ht
  exact (not_lt_of_ge (max_le fBound tBound)) underscale

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_qpn_regular_terminal_links
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_qpn_regular_terminal_underscale
