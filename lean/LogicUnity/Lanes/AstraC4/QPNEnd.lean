import LogicUnity.Lanes.AstraC4.TZeroClosure
import LogicUnity.Lanes.AstraC4.SingletonOnePadCertificate
import LogicUnity.Lanes.AstraC4.PersistentPairEndPad
import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborPadNPNNRCertificate

/-! Marked link constraints and the adjacent-pad exclusion in finite QPN. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- A single middle trit excludes matching end blocks when the middle
singleton vanishes at that trit. The two ends can have different dimensions. -/
theorem no_strict_of_three_component_matching_end_blocks (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {n m : ℕ} (first : Fin n ↪ Fin 4) (mid : Fin 1 ↪ Fin 4) (last : Fin m ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid last)
    (matchFirst : (componentMinor I first .t).mulVecLin = (componentMinor I first .f).mulVecLin)
    (matchLast : (componentMinor I last .t).mulVecLin = (componentMinor I last .f).mulVecLin)
    (z : leading I .d1 (mid 0) (mid 0) = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_singleton_one_pad_model I hw h00
  apply singleton_affine_model_of_leading_splits I [.d1] 3 3 [(1,1)]
  intro a b hab x l r hl hr
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by simpa using hab
  have matchingWord {k : ℕ} (endBlock : Fin k ↪ Fin 4)
      (same : (componentMinor I endBlock .t).mulVecLin = (componentMinor I endBlock .f).mulVecLin)
      (w : List Bool) (count : 1 ≤ w.count true) (y : Fin k → ℝ) :
      word (componentMinor I endBlock .f).mulVecLin
        ((componentMinor I endBlock .t).mulVecLin - (componentMinor I endBlock .f).mulVecLin) w y = 0 := by
    rw [same, sub_self]
    simpa only [Module.End.one_apply] using
      word_right_pad_zero _ _ (1 : Module.End ℝ (Fin k → ℝ))
        (by rw [mul_one, one_mul]) (by rw [zero_mul]) w count y
  have mzero : componentMinor I mid .d1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact z
  have vanish := three_component_product_zero I first mid last ord (blockMask r)
    [some ⟨.d1, trivial⟩] (blockMask l)
    (fun y => by simpa only [blockMask_action] using matchingWord first matchFirst r hr y)
    (fun y => by simp [threeBlockAction, mzero])
    (fun y => by simpa only [blockMask_action] using matchingWord last matchLast l hl y) x
  have diff :
      (leading I .t - leading I .f).mulVecLin = (leading I .t).mulVecLin - (leading I .f).mulVecLin :=
    LinearMap.ext fun y => Matrix.sub_mulVec _ _ y
  rw [block_action_append, block_action_append, blockMask_action, blockMask_action] at vanish
  simp only [leading_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, diff]
  simpa only [Module.End.mul_apply, threeBlockAction,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some,
    Matrix.mulVecLin_apply] using vanish

/-- A matching QPN pair excludes every unequal middle profile, including
t-zero, since all those profiles have a zero middle-trit diagonal. -/
theorem no_strict_of_matching_qpn_middle_trit_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (matchPair : (componentMinor I pair .t).mulVecLin = (componentMinor I pair .f).mulVecLin)
    (z : leading I .d1 (mid 0) (mid 0) = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have eq := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  have same : componentMinor I last .t = componentMinor I last .f := by
    ext i j
    fin_cases i
    fin_cases j
    exact eq
  exact no_strict_of_three_component_matching_end_blocks I hw h00 pair mid last ord
    matchPair (congrArg Matrix.mulVecLin same) z r hs

/-- The same single-trit argument excludes matching NPQ. Here the binary
matching of the first singleton follows from the actual-pair layout theorem. -/
theorem no_strict_of_matching_npq_middle_trit_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (matchPair : (componentMinor I pair .t).mulVecLin = (componentMinor I pair .f).mulVecLin)
    (z : leading I .d1 (mid 0) (mid 0) = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have eq := (strict_leftmost_pair_singleton_pattern I hw h00 hs first mid pair ord o hc).1
  have same : componentMinor I first .t = componentMinor I first .f := by
    ext i j
    fin_cases i
    fin_cases j
    exact eq
  exact no_strict_of_three_component_matching_end_blocks I hw h00 first mid pair ord
    (congrArg Matrix.mulVecLin same) matchPair z r hs

/-- The checked adjacent balance excludes a regular middle singleton when
binary zero kills the pair difference from the left. -/
theorem no_strict_of_finite_qpn_regular_left_annihilation (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (zero : ∀ i, leading I (tritSym i) (mid 0) (mid 0) = 0)
    (left : (componentMinor I pair .f).mulVecLin *
      ((componentMinor I pair .t).mulVecLin - (componentMinor I pair .f).mulVecLin) = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have matching := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  let Q (a : Sym) := (componentMinor I pair a).mulVecLin
  let F := Q .f
  let E := Q .t - F
  have FE : F * E = 0 := left
  have EE : E * E = 0 := by
    have h := two_state_minor_word_zero_of_nonpersistent I o pair hc finite [true, true] (by decide)
    simpa only [word_cons, word_nil, if_true, mul_one] using h
  apply no_strict_of_zero_neighbor_pad_npnn_r_model I hw h00 _ r hs
  unfold zeroNeighborWord
  apply end_pair_affine_model
  intro i j x l u hl hu
  let a := tritSym i
  let b : Sym := if j = 0 then .f else .t
  have hb : IsDigit b := by unfold b; split <;> trivial
  have bz : Q b * E = 0 := by
    by_cases h : j = 0
    · simpa only [b, if_pos h] using FE
    · have T : Q .t = F + E := by dsimp [E]; abel
      rw [show b = .t by simp [b, h], T, add_mul, FE, EE, add_zero]
  have pad : ∀ w, 1 ≤ w.count true → Q b * word F E w = 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w c ih =>
      intro hw
      cases c
      · rw [word_append, ← mul_assoc, ih (by simpa [List.count_append] using hw), zero_mul]
      · rcases List.eq_nil_or_concat' w with rfl | ⟨v, d, rfl⟩
        · simpa only [List.nil_append, word_cons, if_true, word_nil, mul_one] using bz
        · simp only [word_append, word_cons, if_true, word_nil, mul_one, mul_assoc]
          cases d
          · simp only [Bool.false_eq_true, if_false, FE, mul_zero]
          · simp only [if_true, EE, mul_zero]
  let A : ThreeBlockFactor := some ⟨a, by fin_cases i <;> trivial⟩
  let B : ThreeBlockFactor := some ⟨b, hb⟩
  have mzero : componentMinor I mid a = 0 := by
    ext k v
    fin_cases k
    fin_cases v
    exact zero i
  have vanish := three_component_product_zero I pair mid last ord ([B] ++ blockMask u)
    [A] (blockMask l)
    (fun y => by
      rw [block_action_append, blockMask_action]
      simpa only [B, threeBlockAction, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Option.elim_some, mul_one, LinearMap.zero_apply] using
        LinearMap.congr_fun (pad u hu) y)
    (fun y => by simp [A, threeBlockAction, mzero])
    (fun y => by simpa only [blockMask_action] using matching_singleton_word_zero I last matching y l hl) x
  have diff :
      (leading I .t - leading I .f).mulVecLin = (leading I .t).mulVecLin - (leading I .f).mulVecLin :=
    LinearMap.ext fun y => Matrix.sub_mulVec _ _ y
  simp only [block_action_append, blockMask_action, Module.End.mul_apply] at vanish
  change word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
    ((I.eval [a, b]).submatrix Fin.castSucc Fin.castSucc *ᵥ
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin u x) = 0
  simp only [leading_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, ← Matrix.mulVec_mulVec, diff]
  simpa only [A, B, threeBlockAction, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Option.elim_some, mul_one, Matrix.mulVecLin_apply] using vanish

private theorem middle_column (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (M : Matrix (Fin 5) (Fin 5) ℝ)
    (a : Sym) (ha : IsDigit a) (i : Fin 5) :
    (M * I.mat a) i (mid 0).castSucc =
      M i (mid 0).castSucc * leading I a (mid 0) (mid 0) +
      M i (last 0).castSucc * leading I a (last 0) (mid 0) := by
  have hm : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0, rfl⟩
  have hl : ord.level (last 0) = 2 := (ord.last_iff _).mpr ⟨0, rfl⟩
  have ne : (mid 0).castSucc ≠ (last 0).castSucc := by
    intro h
    have q := congrArg ord.level (Fin.castSucc_injective _ h)
    omega
  rw [Matrix.mul_apply, ← Finset.sum_subset
    (Finset.subset_univ ({(mid 0).castSucc, (last 0).castSucc} : Finset (Fin 5)))]
  · simp [ne, leading]
  · intro j _ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    have z : I.mat a j (mid 0).castSucc = 0 := by
      revert h
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro _
        rw [I.bottom_row, if_neg (Fin.castSucc_ne_last _)]
      · intro ⟨km, kl⟩
        have h1 : ord.level k ≠ 1 := by
          intro q
          obtain ⟨v, rfl⟩ := (ord.middle_iff _).mp q
          fin_cases v
          exact km rfl
        have h2 : ord.level k ≠ 2 := by
          intro q
          obtain ⟨v, rfl⟩ := (ord.last_iff _).mp q
          fin_cases v
          exact kl rfl
        exact ord.zero a ha k (mid 0) (by omega)
    rw [z, mul_zero]

private theorem last_column (I : MatrixInterp 4) (last : Fin 4)
    (src : SourceSingleton I last) (M : Matrix (Fin 5) (Fin 5) ℝ)
    (a : Sym) (ha : IsDigit a) (i : Fin 5) :
    (M * I.mat a) i last.castSucc = M i last.castSucc * leading I a last last := by
  rw [Matrix.mul_apply, Finset.sum_eq_single last.castSucc]
  · rfl
  · intro j _ hj
    have z : I.mat a j last.castSucc = 0 := by
      revert hj
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro _
        rw [I.bottom_row, if_neg (Fin.castSucc_ne_last _)]
      · intro h
        exact src a ha k (fun eq => h (congrArg Fin.castSucc eq))
    rw [z, mul_zero]
  · simp

/-- A finite t-zero middle forces positive links for trits one and two.
The marked rules give a lower bound at the receiver scale, and the radix
rules compare the two link sizes in both directions. -/
theorem strict_finite_qpn_tZero_marked_links (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (tZero : leading I .t (mid 0) (mid 0) = 0)
    (d1Zero : leading I .d1 (mid 0) (mid 0) = 0)
    (d2Zero : leading I .d2 (mid 0) (mid 0) = 0) :
    let s := leading I .f (last 0) (last 0)
    let u := leading I .f (mid 0) (mid 0)
    let β := leading I .d1 (last 0) (last 0)
    let b := fun a => leading I a (last 0) (mid 0)
    let p₀ := leading I .d0 (mid 0) (mid 0)
    s ^ 2 ≤ β ∧ 0 < b .d1 ∧ 0 < b .d2 ∧
      (s + u) * b .f ≤ b .d1 ∧ s * b .t ≤ b .d2 ∧
      u * b .d1 + β * b .f ≤ s * b .d2 ∧
      u * b .d2 + β * b .f ≤ s * b .d1 ∧
      2 * β * b .f ≤ (s - u) * (b .d1 + b .d2) ∧
      β * b .t ≤ s * b .d2 ∧ (p₀ < β → 0 < b .d0) := by
  dsimp only
  let p (a : Sym) := leading I a (mid 0) (mid 0)
  let n (a : Sym) := leading I a (last 0) (last 0)
  let b (a : Sym) := leading I a (last 0) (mid 0)
  let Lp := I.mat .lmark 0 (mid 0).castSucc
  let Ln := I.mat .lmark 0 (last 0).castSucc
  let u := p .f
  let s := n .f
  let β := n .d1
  have zp : p .t = 0 := tZero
  have z1 : p .d1 = 0 := d1Zero
  have z2 : p .d2 = 0 := d2Zero
  have hp : 0 < u := by
    have h := strict_rightmost_pair_middle_unequal I hw h00 hs pair mid last ord o hc
    change p .t ≠ u at h
    rw [zp] at h
    exact lt_of_le_of_ne (I.nonneg _ _ _) h
  have gap : u < s :=
    strict_finite_qpn_tZero_scale I hw h00 hs pair mid last ord o hc finite zp z1 z2
  have sp := hp.trans gap
  have src := three_component_last_singleton_source I pair mid last ord
  have seen : 0 < Ln := sourceSingleton_seen I (last 0) src h00 hw hs
  have mt : n .t = s := sourceSingleton_binary_eq I (last 0) src h00 hw hs
  obtain ⟨m0, m2, bp⟩ := sourceSingleton_ternary_of_pos I (last 0) src h00 hw hs sp
  change n .d0 = β at m0
  change n .d2 = β at m2
  change 0 < β at bp
  have nn (a : Sym) : 0 ≤ b a := I.nonneg _ _ _
  have Lnn : 0 ≤ Lp := I.nonneg _ _ _
  have rad {q : Rule} {a c d e : Sym} (hl : q.lhs = [a,c]) (hr : q.rhs = [d,e])
      (dc : IsDigit c) (de : IsDigit e) :
      b d * p e + n d * b e ≤ b a * p c + n a * b c :=
    last_middle_radix I hw ord hl hr dc de
  have f0 := rad (q := .f0) rfl rfl trivial trivial
  have f2 := rad (q := .f2) rfl rfl trivial trivial
  have t0 := rad (q := .t0) rfl rfl trivial trivial
  have t1 := rad (q := .t1) rfl rfl trivial trivial
  have t2 := rad (q := .t2) rfl rfl trivial trivial
  simp only [zp,z1,z2,mt,m0,m2,mul_zero,zero_add] at f0 f2 t0 t1 t2
  have fc : u * b .d1 + β * b .f ≤ s * b .d2 := by
    simpa only [u, mul_comm (p .f) (b .d1)] using f2
  have tb : u * b .d2 + β * b .f ≤ s * b .d1 := by
    simpa only [u, mul_comm (p .f) (b .d2)] using t1
  have noncomm := strict_finite_qpn_tZero_link I hw h00 hs pair mid last ord o hc finite zp
  change s * b .f ≠ (s - u) * b .t at noncomm
  have posb : 0 < b .f ∨ 0 < b .t := by
    rcases (nn .f).eq_or_lt with hf | hf
    · rcases (nn .t).eq_or_lt with ht | ht
      · exact (noncomm (by rw [← hf, ← ht, mul_zero, mul_zero])).elim
      · exact Or.inr ht
    · exact Or.inl hf
  have lower1 := hw .l1 0 (mid 0).castSucc
  have lower2 := hw .l2 0 (mid 0).castSucc
  have lowerN := hw .l1 0 (last 0).castSucc
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
    ← Matrix.mul_assoc] at lower1 lower2 lowerN
  rw [middle_column I pair mid last ord _ .f trivial,
    middle_column I pair mid last ord _ .f trivial, last_column I _ src _ .f trivial,
    middle_column I pair mid last ord _ .d1 trivial] at lower1
  rw [middle_column I pair mid last ord _ .t trivial,
    last_column I _ src _ .f trivial, middle_column I pair mid last ord _ .d2 trivial] at lower2
  rw [last_column I _ src _ .f trivial, last_column I _ src _ .f trivial,
    last_column I _ src _ .d1 trivial] at lowerN
  change (Lp * u + Ln * b .f) * u + Ln * s * b .f ≤ Lp * p .d1 + Ln * b .d1 at lower1
  change (I.mat .lmark * I.mat .f) 0 (mid 0).castSucc * p .t + Ln * s * b .t ≤
    Lp * p .d2 + Ln * b .d2 at lower2
  change Ln * s * s ≤ Ln * β at lowerN
  rw [z1,mul_zero,zero_add] at lower1
  rw [zp,z2,mul_zero,mul_zero,zero_add,zero_add] at lower2
  have scale : s ^ 2 ≤ β :=
    le_of_mul_le_mul_left (by simpa only [pow_two, mul_assoc] using lowerN) seen
  have bx : (s + u) * b .f ≤ b .d1 := by
    apply le_of_mul_le_mul_left _ seen
    nlinarith only [lower1, mul_nonneg (mul_nonneg Lnn hp.le) hp.le]
  have cy : s * b .t ≤ b .d2 :=
    le_of_mul_le_mul_left (by simpa only [mul_assoc] using lower2) seen
  have bpos : 0 < b .d1 := by
    rcases posb with hf | ht
    · exact (mul_pos (add_pos sp hp) hf).trans_le bx
    · have cpos := (mul_pos sp ht).trans_le cy
      have h := (mul_pos hp cpos).trans_le
        ((le_add_of_nonneg_right (mul_nonneg bp.le (nn .f))).trans tb)
      exact pos_of_mul_pos_right h sp.le
  have cpos : 0 < b .d2 := by
    have h := (mul_pos hp bpos).trans_le
      ((le_add_of_nonneg_right (mul_nonneg bp.le (nn .f))).trans fc)
    exact pos_of_mul_pos_right h sp.le
  refine ⟨scale, bpos, cpos, bx, cy, fc, tb, ?_, t2, ?_⟩
  · nlinarith only [fc, tb]
  · change p .d0 < β → 0 < b .d0
    intro below
    by_contra! no
    have az := le_antisymm no (nn .d0)
    simp only [az, zero_mul, mul_zero, zero_add, add_zero] at f0 t0
    rcases posb with h | h
    · exact (not_le_of_gt (mul_lt_mul_of_pos_right below h)) (by simpa only [mul_comm] using f0)
    · exact (not_le_of_gt (mul_lt_mul_of_pos_right below h)) (by simpa only [mul_comm] using t0)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_three_component_matching_end_blocks
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_matching_qpn_middle_trit_zero
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_matching_npq_middle_trit_zero
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_qpn_regular_left_annihilation
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_qpn_tZero_marked_links
