import LogicUnity.Lanes.AstraC4.RadixLine
import LogicUnity.Lanes.AstraC4.QPNEnd
import LogicUnity.Lanes.AstraC4.FiniteQPNFullPalette

/-! The full QPN palette needs only the action of adjacent digits on images
of masked words. The common difference line supplies this action for singular
as well as invertible binary matrices.-/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

private abbrev Q (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) (a : Sym) :=
  (componentMinor I pair a).mulVecLin

/-- Whenever binary zero acts nontrivially on the common difference line,
the three trits coincide on that line.-/
theorem finite_component_trits_agree_on_difference_line (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (left : Q I pair .f * (Q I pair .t - Q I pair .f) ≠ 0) :
    let D := Q I pair .t - Q I pair .f
    ∀ x ∈ D.ker, Q I pair .d0 x = Q I pair .d1 x ∧ Q I pair .d1 x = Q I pair .d2 x := by
  let M := Q I pair
  let D := M .t - M .f
  have ne : M .t ≠ M .f := by
    intro same
    apply left
    change M .f * (M .t - M .f) = 0
    rw [same, sub_self, mul_zero]
  obtain ⟨line, dim, inv⟩ := finite_component_difference_line I hw o pair hc ne finite
  have choose : ∃ y, M .f (D y) ≠ 0 := by
    by_contra! h
    exact left (LinearMap.ext fun y => by simpa only [Module.End.mul_apply, LinearMap.zero_apply] using h y)
  obtain ⟨y, hy⟩ := choose
  have yd : D y ∈ D.ker := line ▸ LinearMap.mem_range_self D y
  have fy := inv .f trivial _ yd
  have span : Submodule.span ℝ {M .f (D y)} = D.ker := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr fy)
    rw [finrank_span_singleton hy, dim]
  have R := componentMinor_linearRadix I o pair hc hw
  have Ty : M .t (D y) = M .f (D y) := sub_eq_zero.mp (LinearMap.mem_ker.mp yd)
  have a : M .d0 (M .f (D y)) = M .d1 (M .f (D y)) := by
    have z := LinearMap.mem_ker.mp (inv .d0 trivial _ yd)
    change M .t (M .d0 (D y)) - M .f (M .d0 (D y)) = 0 at z
    rw [show M .t (M .d0 (D y)) = M .d1 (M .t (D y)) from LinearMap.congr_fun R.t0 _,
      show M .f (M .d0 (D y)) = M .d0 (M .f (D y)) from LinearMap.congr_fun R.f0 _, Ty] at z
    exact (sub_eq_zero.mp z).symm
  have b : M .d1 (M .f (D y)) = M .d2 (M .f (D y)) := by
    have z := LinearMap.mem_ker.mp (inv .d2 trivial _ yd)
    change M .t (M .d2 (D y)) - M .f (M .d2 (D y)) = 0 at z
    rw [show M .t (M .d2 (D y)) = M .d2 (M .t (D y)) from LinearMap.congr_fun R.t2 _,
      show M .f (M .d2 (D y)) = M .d1 (M .f (D y)) from LinearMap.congr_fun R.f2 _, Ty] at z
    exact (sub_eq_zero.mp z).symm
  change ∀ x ∈ D.ker, M .d0 x = M .d1 x ∧ M .d1 x = M .d2 x
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℝ {M .f (D y)} from span.symm ▸ hx)
  simpa only [map_smul] using And.intro (congrArg (c • ·) a) (congrArg (c • ·) b)

/-- The three trits agree after a mixed word containing a binary difference.
Other factors may be any of the five digits.-/
theorem finite_component_mixed_word_trit_sharing (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (left : Q I pair .f * (Q I pair .t - Q I pair .f) ≠ 0)
    (w : List ThreeBlockFactor) (count : 1 ≤ w.countP Option.isNone) (a b : Fin 3) :
    Q I pair (tritSym a) * threeBlockAction (Q I pair) w =
      Q I pair (tritSym b) * threeBlockAction (Q I pair) w := by
  apply LinearMap.ext
  intro x
  let y := threeBlockAction (Q I pair) w x
  have h := finite_component_two_differences I hw o pair hc finite (none :: w)
    (by simpa only [List.countP_cons, Option.isNone_none, if_true] using Nat.succ_le_succ count) x
  have hy : y ∈ (Q I pair .t - Q I pair .f).ker := LinearMap.mem_ker.mpr h
  obtain ⟨h₀, h₂⟩ := finite_component_trits_agree_on_difference_line I hw o pair hc finite left y hy
  change Q I pair (tritSym a) y = Q I pair (tritSym b) y
  fin_cases a <;> fin_cases b <;> simp only [tritSym] <;>
    first | rfl | exact h₀ | exact h₂ | exact h₀.trans h₂ | exact h₀.symm |
      exact h₂.symm | exact (h₀.trans h₂).symm

private theorem qpn_pair_left_palette (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (left : Q I pair .f * (Q I pair .t - Q I pair .f) ≠ 0) (a b : Fin 3) :
    let M := Q I pair
    ∀ w, 1 ≤ w.count true →
      M (QPNFullPalette.digit (QPNFullPalette.rep a b) 0) * word (M .f) (M .t - M .f) w =
      M (QPNFullPalette.digit a b) * word (M .f) (M .t - M .f) w := by
  intro M w hwc
  have count (s : List Bool) : (blockMask s).countP Option.isNone = s.count true := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      change List.countP Option.isNone
        ((if a then none else some ⟨.f, trivial⟩) :: blockMask s) = (a :: s).count true
      cases a <;> simp [ih]
  have trits (i j : Fin 3) :
      M (tritSym i) * word (M .f) (M .t - M .f) w =
        M (tritSym j) * word (M .f) (M .t - M .f) w := by
    simpa only [blockMask_action] using
      finite_component_mixed_word_trit_sharing I hw o pair hc finite left (blockMask w) ((count w) ▸ hwc) i j
  have binary := (nonpersistent_actual_pair_binary_sharing I o pair hc finite w hwc).1
  fin_cases a <;> fin_cases b <;> simp [QPNFullPalette.digit, QPNFullPalette.rep, tritSym] <;>
    first | rfl | exact binary | exact trits 0 1 | exact trits 0 2

private abbrev F (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev D (I : MatrixInterp 4) := (leading I .t - leading I .f).mulVecLin
private abbrev mask (w : List Bool) : List MixedDigitFactor := (blockMask w).map Sum.inl
private abbrev digitDiff (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q') : MixedDigitFactor :=
  Sum.inr (⟨q, hq⟩, ⟨q', hq'⟩)

private theorem diff_lin (I : MatrixInterp 4) :
    D I = (leading I .t).mulVecLin - F I := LinearMap.ext fun y => Matrix.sub_mulVec (leading I .t) (leading I .f) y

private theorem zero_singleton {I : MatrixInterp 4} {mid : Fin 1 ↪ Fin 4}
    {p : Sym} (zp : leading I p (mid 0) (mid 0) = 0) : componentMinor I mid p = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact zp

private theorem qpn_left_digit_pad_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (matching : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0) = 0)
    (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q')
    (share : ∀ w, 1 ≤ w.count true →
      Q I pair q * word (Q I pair .f) (Q I pair .t - Q I pair .f) w =
      Q I pair q' * word (Q I pair .f) (Q I pair .t - Q I pair .f) w)
    (l r : List Bool) (hl : 1 ≤ l.count true) (hr : 1 ≤ r.count true) (x : V4) :
    word (F I) (D I) l (leading I p *ᵥ leading I q *ᵥ word (F I) (D I) r x) =
      word (F I) (D I) l (leading I p *ᵥ leading I q' *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p, digit⟩
  have H := three_component_mixed_product_zero I pair mid last ord
    ((digitDiff q q' hq hq')::mask r) [Sum.inl A] (mask l)
    (fun y => by
      have W := LinearMap.congr_fun (share r hr) y
      simp only [Module.End.mul_apply] at W
      change (((componentMinor I pair q).mulVecLin-
        (componentMinor I pair q').mulVecLin) *
        mixedDigitAction (fun a => (componentMinor I pair a).mulVecLin) (mask r)) y = 0
      rw [mixedDigitAction_original, blockMask_action, Module.End.mul_apply, LinearMap.sub_apply, W, sub_self])
    (fun y => by simp [A, mixedDigitAction, zero_singleton zp])
    (fun y => by
      rw [mixedDigitAction_original, blockMask_action]
      exact matching_singleton_word_zero I last matching y l hl) x
  have Z : word (F I) ((leading I .t).mulVecLin - F I) l
      (leading I p *ᵥ (((leading I q).mulVecLin - (leading I q').mulVecLin)
        (word (F I) ((leading I .t).mulVecLin - F I) r x))) = 0 := by
    rw [show (mask l ++ [Sum.inl A]) ++ digitDiff q q' hq hq'::mask r =
      (mask l ++ [Sum.inl A, digitDiff q q' hq hq']) ++ mask r by simp [List.append_assoc]] at H
    have E : ∀ (w : List Bool), mixedDigitAction (fun a => (leading I a).mulVecLin) (mask w) =
        word (F I) ((leading I .t).mulVecLin - F I) w := by
      intro w
      rw [mixedDigitAction_original, blockMask_action]
    rw [mixedDigitAction_append, mixedDigitAction_append, E, E] at H
    simpa only [mixedDigitAction, Module.End.mul_apply,
      A, digitDiff, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Sum.elim_inl, Sum.elim_inr,
      Option.elim_some, mul_one, Matrix.mulVecLin_apply] using H
  apply sub_eq_zero.mp
  simpa only [diff_lin, LinearMap.sub_apply, Matrix.mulVecLin_apply,
    show ∀ u v : V4, leading I p *ᵥ (u - v) = leading I p *ᵥ u - leading I p *ᵥ v from
      fun u v => (leading I p).mulVecLin.map_sub u v, map_sub] using Z

private theorem qpn_left_digit_pad_full_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (matching : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0) = 0)
    (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q')
    (share : ∀ w, 1 ≤ w.count true →
      Q I pair q * word (Q I pair .f) (Q I pair .t - Q I pair .f) w =
      Q I pair q' * word (Q I pair .f) (Q I pair .t - Q I pair .f) w) (l r : List Bool) (hl : 1 ≤ l.count true) :
    (1 ≤ r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [p, q] u l r - fullSplitCoefficient I [p, q] v l r =
      fullSplitCoefficient I [p, q'] u l r - fullSplitCoefficient I [p, q'] v l r) ∧
    (2 ≤ r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [p, q] u l r = fullSplitCoefficient I [p, q'] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1 ≤ r.count true) :
      word (F I) (D I) l ((I.eval [p, q]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) =
      word (F I) (D I) l ((I.eval [p, q']).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ←Matrix.mulVec_mulVec]
    exact qpn_left_digit_pad_share I pair mid last ord matching digit zp q q' hq hq' share l r hl hr x
  exact ⟨fun hr u v => fullSplitCoefficient_gap_agrees_of_leading I [p, q] [p, q'] l r
      (fun x => H r x hr) u v,
    fun hr u => full_coefficient_agrees_of_leading I [p, q] [p, q'] l H r hr u⟩

open QPNFullPalette

/-- The checked five-digit affine palette applies whenever binary zero is
nonzero on the finite pair's difference line, including singular binary zero.-/
theorem qpn_finite_full_palette_of_nonzero_left_difference (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (k j : ℕ) (pair : Fin 2 ↪ Fin 4)
    (mid last : Fin 1 ↪ Fin 4) (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (matching : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (left : Q I pair .f * (Q I pair .t - Q I pair .f) ≠ 0) (P : PadZeroProfile)
    (zp : ∀ i, leading I (P.letter i) (mid 0) (mid 0) = 0) :
    PadModelFor I (k + j) 3 (fun _ => true) (features k j) (padWord k P) := by
  have sharing := qpn_pair_left_palette I hw o pair hc finite left
  have zero (s : List (Fin 3)) : ∀ a b, (a, b) ∈ FinitePairSide.qpn.cuts → ∀ (x : V4) (l r : List Bool),
      a ≤ l.count true → b ≤ r.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
        ((I.eval (symbols P s)).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin r x) = 0 := by
    intro a b mem x l r ha hb
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by simpa [FinitePairSide.cuts] using mem
    have hd : IsDigit (digit (s.getD 1 0) (s.getD 2 0)) := digit_ok _ _
    simpa only [symbols, leading_eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] using two_pad_leading_zero I ord (P.letter_digit _) hd (Or.inl (zp _)) l r
      (fun y => LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair hc finite r hb) y)
      (fun y => matching_singleton_word_zero I last matching y l ha) x
  have share (s : List (Fin 3)) (key : SingletonAffineKey) :
      singletonAffineCoeff I (symbols P (tag s key)) key = singletonAffineCoeff I (symbols P s) key := by
    cases key with
    | offset l r =>
      by_cases h : 1 ≤ l.count true ∧ 2 ≤ r.count true
      · simpa [tag, symbols, singletonAffineCoeff, h] using
          (qpn_left_digit_pad_full_share I pair mid last ord matching (P.letter_digit (s.getD 0 0)) (zp _)
            (digit (rep (s.getD 1 0) (s.getD 2 0)) 0) (digit (s.getD 1 0) (s.getD 2 0))
            (digit_ok _ _) (digit_ok _ _) (sharing _ _) l r h.1).2 h.2 [.rmark]
      · have dh : decide (1 ≤ l.count true ∧ 2 ≤ r.count true) = false := decide_eq_false h
        simp only [tag, dh, Bool.false_eq_true, if_false]
    | tail t l r =>
      by_cases h : 1 ≤ l.count true ∧ 1 ≤ r.count true
      · simpa [tag, symbols, singletonAffineCoeff, h] using
          (qpn_left_digit_pad_full_share I pair mid last ord matching (P.letter_digit (s.getD 0 0)) (zp _)
            (digit (rep (s.getD 1 0) (s.getD 2 0)) 0) (digit (s.getD 1 0) (s.getD 2 0))
            (digit_ok _ _) (digit_ok _ _) (sharing _ _) l r h.1).1 h.2 (binWord t ++ [.rmark]) [.rmark]
      · have dh : decide (1 ≤ l.count true ∧ 1 ≤ r.count true) = false := decide_eq_false h
        simp only [tag, dh, Bool.false_eq_true, if_false]
  refine ⟨fun key => singletonAffineCoeff I (symbols P key.1) key.2, ?_⟩
  intro e h _ _
  have E := singleton_affine_eval_of_leading_splits I (symbols P e.trits)
    k j FinitePairSide.qpn.cuts (zero e.trits) e h
  rw [padWord, E]
  simp only [features, valueOfTerms, List.map_map, Function.comp_def, share]

/-- One regular full-palette balance discharges both finite branches. The
zero left action already has a checked adjacent binary-pad balance.-/
theorem no_strict_of_finite_qpn_regular_of_full_palette_balance (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (balance : PadModelFor I 5 3 (fun _ => true) (QPNFullPalette.features 2 3)
      (QPNFullPalette.padWord 2 .regular) → ∀ r, ¬ I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (zero : ∀ i, leading I (tritSym i) (mid 0) (mid 0) = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases left : Q I pair .f * (Q I pair .t - Q I pair .f) = 0
  · exact no_strict_of_finite_qpn_regular_left_annihilation I hw h00 pair mid last ord o hc finite zero left r hs
  have matching := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  exact balance (qpn_finite_full_palette_of_nonzero_left_difference I hw 2 3
    pair mid last ord o hc finite matching left .regular zero) r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.finite_component_trits_agree_on_difference_line
#print axioms LogicUnity.Lanes.AstraC4.finite_component_mixed_word_trit_sharing
#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_full_palette_of_nonzero_left_difference
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_qpn_regular_of_full_palette_balance
