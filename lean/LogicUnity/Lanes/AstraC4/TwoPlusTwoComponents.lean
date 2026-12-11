import LogicUnity.Lanes.AstraC4.TwoStatePersistence
import LogicUnity.Lanes.AstraC4.TwoSidedTritLayout

/-! Two ternary pads bound the binary difference degree across two leading components. -/

namespace LogicUnity.Lanes.AstraC4.DifferenceSpace

variable {K V U W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- A right pad sends each column into the source bound. After the source
threshold, the word lands in the sink, where the left pad supplies a second bound. -/
theorem word_zero_between_pads_of_intertwines (F E P Q : Module.End K V)
    (f e p : Module.End K U) (g d q : Module.End K W)
    (J : V →ₗ[K] U) (L : W →ₗ[K] V)
    (hJ : ∀ x, J x = 0 → ∃ y, L y = x)
    (hF : ∀ x, J (F x) = f (J x)) (hE : ∀ x, J (E x) = e (J x))
    (hP : ∀ x, J (P x) = p (J x))
    (hG : ∀ x, L (g x) = F (L x)) (hD : ∀ x, L (d x) = E (L x))
    (hQ : ∀ x, L (q x) = Q (L x))
    (k l : ℕ)
    (source : ∀ x w, k ≤ List.count true w → word f e w (p x) = 0)
    (sink : ∀ x w, l ≤ List.count true w → q (word g d w x) = 0)
    (x : V) (w : List Bool) (hw : k + l ≤ w.count true) :
    Q (word F E w (P x)) = 0 := by
  have enters : wordSpace F E (P x) k ≤ J.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [word_intertwines F E f e J hF hE, hP, source _ u hu]
  have stays : ∀ v ∈ J.ker, wordSpace F E v l ≤ Q.ker := by
    intro v hv
    obtain ⟨y, rfl⟩ := hJ v (LinearMap.mem_ker.mp hv)
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← word_intertwines g d F E L hG hD, ← hQ, sink _ u hu, map_zero]
  exact LinearMap.mem_ker.mp (wordSpace_le_of_filtration F E (P x) enters stays
    (word_mem F E (P x) (k + l) w hw))

/-- A commuting pad annihilated by the difference on its image kills any
positive-count word when placed on the right. -/
theorem word_right_pad_zero (F E P : Module.End K V)
    (commute : F * P = P * F) (zero : E * P = 0)
    (w : List Bool) (hw : 1 ≤ w.count true) (x : V) : word F E w (P x) = 0 := by
  have mem (u : List Bool) (hu : u.count true = 0) (v : V) :
      word F E u (P v) = P (word F E u v) := by
    induction u with
    | nil => simp
    | cons b u ih =>
      cases b with
      | true => simp at hu
      | false =>
        simp only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply]
        rw [ih (by simpa using hu), ← Module.End.mul_apply, commute]
        rfl
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b with
    | false =>
      change F (word F E w (P x)) = 0
      rw [ih (by simpa using hw), map_zero]
    | true =>
      change E (word F E w (P x)) = 0
      by_cases h : 1 ≤ w.count true
      · rw [ih h, map_zero]
      · rw [mem w (by omega), ← Module.End.mul_apply, zero, LinearMap.zero_apply]

/-- A commuting pad that annihilates the image of the difference kills any
positive-count word when placed on the left. -/
theorem word_left_pad_zero (F E Q : Module.End K V)
    (commute : F * Q = Q * F) (zero : Q * E = 0)
    (w : List Bool) (hw : 1 ≤ w.count true) (x : V) : Q (word F E w x) = 0 := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b with
    | false =>
      change Q (F (word F E w x)) = 0
      rw [← Module.End.mul_apply, ← commute, Module.End.mul_apply, ih (by simpa using hw),
        map_zero]
    | true =>
      change Q (E (word F E w x)) = 0
      rw [← Module.End.mul_apply, zero, LinearMap.zero_apply]

end LogicUnity.Lanes.AstraC4.DifferenceSpace

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

/-- The complementary components exhaust the leading coordinates, and the
source rows have zero entries in the sink columns for every digit. -/
structure TwoComponentOrder (I : MatrixInterp 4) {n m : ℕ}
    (source : Fin n ↪ Fin 4) (sink : Fin m ↪ Fin 4) : Prop where
  cover : ∀ i, i ∈ Set.range source ∨ i ∈ Set.range sink
  zero : ∀ a, IsDigit a → ∀ i j, leading I a (source i) (sink j) = 0

/-- Distinct support components cannot share a leading coordinate. -/
theorem two_state_components_disjoint (I : MatrixInterp 4) (os ot : Fin 4)
    (source sink : Fin 2 ↪ Fin 4) (distinct : ¬ InClass I os ot)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink) (i j : Fin 2) :
    source i ≠ sink j := by
  intro eq
  have h := (hcs (source i)).mpr ⟨i, rfl⟩
  have h' := (hct (source i)).mpr ⟨j, eq.symm⟩
  exact distinct ⟨returns_trans I h'.2 h.1, returns_trans I h.2 h'.1⟩

/-- Two distinct two-state support components exhaust the leading coordinates.
In one of the two orders all digit blocks are upper triangular by component. -/
theorem two_component_order_or_swap (I : MatrixInterp 4) (os ot : Fin 4)
    (source sink : Fin 2 ↪ Fin 4) (distinct : ¬ InClass I os ot)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink) :
    TwoComponentOrder I source sink ∨ TwoComponentOrder I sink source := by
  let E : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim source sink
  have disjoint := two_state_components_disjoint I os ot source sink distinct hcs hct
  have injective : Function.Injective E := by
    intro x y eq
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (source.injective eq)
    · exact (disjoint i j eq).elim
    · exact (disjoint j i eq.symm).elim
    · exact congrArg Sum.inr (sink.injective eq)
  have onto : Function.Surjective E :=
    ((Fintype.bijective_iff_injective_and_card E).mpr ⟨injective, by simp⟩).2
  have covers (i : Fin 4) : i ∈ Set.range source ∨ i ∈ Set.range sink := by
    obtain ⟨j | j, rfl⟩ := onto i
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have links (i : Fin 2) := (hcs (source i)).mpr ⟨i, rfl⟩
  have linkt (j : Fin 2) := (hct (sink j)).mpr ⟨j, rfl⟩
  by_cases h : returnsTo I os ot
  · right
    refine ⟨fun i => (covers i).symm, ?_⟩
    intro a ha j i
    by_contra hij
    exact distinct ⟨returns_trans I (linkt j).2
      (returns_trans I (leading_supported I ha _ _ hij) (links i).1), h⟩
  · left
    refine ⟨covers, ?_⟩
    intro a ha i j
    by_contra hij
    exact h (returns_trans I (links i).2
      (returns_trans I (leading_supported I ha _ _ hij) (linkt j).1))

private theorem source_project_digit (I : MatrixInterp 4) {n m : ℕ}
    (source : Fin n ↪ Fin 4) (sink : Fin m ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (a : Sym) (ha : IsDigit a) (x : V4) :
    componentProject source ((leading I a).mulVecLin x) =
      (componentMinor I source a).mulVecLin (componentProject source x) := by
  funext i
  change ∑ j, leading I a (source i) j * x j = ∑ j, leading I a (source i) (source j) * x (source j)
  symm
  apply Fintype.sum_of_injective source source.injective
  · intro j hj
    obtain ⟨k, rfl⟩ := (order.cover j).resolve_left hj
    rw [order.zero a ha, zero_mul]
  · intro j
    rfl

private theorem sink_include_digit (I : MatrixInterp 4) {n m : ℕ}
    (source : Fin n ↪ Fin 4) (sink : Fin m ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (a : Sym) (ha : IsDigit a) (x : Fin m → ℝ) :
    componentInclude sink ((componentMinor I sink a).mulVecLin x) =
      (leading I a).mulVecLin (componentInclude sink x) := by
  have sum (i : Fin 4) : ((leading I a).mulVecLin (componentInclude sink x)) i =
      ∑ j, leading I a i (sink j) * x j := by
    change ∑ j, leading I a i j * componentInclude sink x j = _
    symm
    apply Fintype.sum_of_injective sink sink.injective
    · intro j hj
      rw [componentInclude_out sink x hj, mul_zero]
    · intro j
      rw [componentInclude_at]
  funext i
  rw [sum]
  by_cases hi : i ∈ Set.range sink
  · obtain ⟨j, rfl⟩ := hi
    rw [componentInclude_at]
    rfl
  · rw [componentInclude_out sink _ hi]
    obtain ⟨k, rfl⟩ := (order.cover i).resolve_right hi
    simp only [order.zero a ha, zero_mul, Finset.sum_const_zero]

/-- An absent pad leaves the column unchanged. -/
abbrev digitOrIdentity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Sym → Module.End ℝ V) (a : Option Sym) : Module.End ℝ V := a.elim 1 D

/-- Coordinate form of a two-sided bound allowing an unpadded side. -/
theorem two_component_word_zero_between_optional_digits (I : MatrixInterp 4) {n m : ℕ}
    (source : Fin n ↪ Fin 4) (sink : Fin m ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (a b : Option Sym) (ha : a.elim True IsDigit) (hb : b.elim True IsDigit) (k l : ℕ)
    (upper : ∀ x w, k ≤ List.count true w →
      word (componentMinor I source .f).mulVecLin
        ((componentMinor I source .t).mulVecLin - (componentMinor I source .f).mulVecLin) w
        (digitOrIdentity (fun d => (componentMinor I source d).mulVecLin) b x) = 0)
    (lower : ∀ x w, l ≤ List.count true w →
      digitOrIdentity (fun d => (componentMinor I sink d).mulVecLin) a
        (word (componentMinor I sink .f).mulVecLin
          ((componentMinor I sink .t).mulVecLin - (componentMinor I sink .f).mulVecLin) w x) = 0)
    (x : V4) (w : List Bool) (hw : k + l ≤ w.count true) :
    digitOrIdentity (fun d => (leading I d).mulVecLin) a (word (leading I .f).mulVecLin
      (leading I .t - leading I .f).mulVecLin w (digitOrIdentity (fun d => (leading I d).mulVecLin) b x)) = 0 := by
  let J := componentProject source
  let L := componentInclude sink
  let D := fun a => (leading I a).mulVecLin
  let S := fun a => (componentMinor I source a).mulVecLin
  let T := fun a => (componentMinor I sink a).mulVecLin
  have lift (v : V4) (hv : J v = 0) : ∃ y, L y = v := by
    refine ⟨componentProject sink v, ?_⟩
    funext i
    by_cases hi : i ∈ Set.range sink
    · obtain ⟨j, rfl⟩ := hi
      exact componentInclude_at sink _ j
    · rw [componentInclude_out sink _ hi]
      obtain ⟨j, rfl⟩ := (order.cover i).resolve_right hi
      exact (congrFun hv j).symm
  have project (a : Sym) (h : IsDigit a) (v : V4) : J (D a v) = S a (J v) :=
    source_project_digit I source sink order a h v
  have embed (a : Sym) (h : IsDigit a) (v : Fin m → ℝ) : L (T a v) = D a (L v) :=
    sink_include_digit I source sink order a h v
  have projectE (v : V4) : J ((D .t - D .f) v) = (S .t - S .f) (J v) := by
    simp only [LinearMap.sub_apply, map_sub, project .t trivial, project .f trivial]
  have embedE (v : Fin m → ℝ) : L ((T .t - T .f) v) = (D .t - D .f) (L v) := by
    simp only [LinearMap.sub_apply, map_sub, embed .t trivial, embed .f trivial]
  have projectP (v : V4) : J (digitOrIdentity D b v) = digitOrIdentity S b (J v) := by
    cases b with
    | none => rfl
    | some b => exact project b hb v
  have embedQ (v : Fin m → ℝ) : L (digitOrIdentity T a v) = digitOrIdentity D a (L v) := by
    cases a with
    | none => rfl
    | some a => exact embed a ha v
  have eqE : (leading I .t - leading I .f).mulVecLin = D .t - D .f := by
    apply LinearMap.ext
    intro v
    change (leading I .t - leading I .f) *ᵥ v = leading I .t *ᵥ v - leading I .f *ᵥ v
    exact Matrix.sub_mulVec _ _ _
  rw [eqE]
  exact word_zero_between_pads_of_intertwines
    (D .f) (D .t - D .f) (digitOrIdentity D b) (digitOrIdentity D a)
    (S .f) (S .t - S .f) (digitOrIdentity S b) (T .f) (T .t - T .f) (digitOrIdentity T a)
    J L lift (project .f trivial) projectE projectP (embed .f trivial) embedE embedQ
    k l upper lower x w hw

/-- The source and sink bounds can use separate digits and difference thresholds. -/
theorem two_component_word_zero_between_digits (I : MatrixInterp 4) {n m : ℕ}
    (source : Fin n ↪ Fin 4) (sink : Fin m ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (a b : Sym) (ha : IsDigit a) (hb : IsDigit b) (k l : ℕ)
    (upper : ∀ x w, k ≤ List.count true w →
      word (componentMinor I source .f).mulVecLin
        ((componentMinor I source .t).mulVecLin - (componentMinor I source .f).mulVecLin) w
        ((componentMinor I source b).mulVecLin x) = 0)
    (lower : ∀ x w, l ≤ List.count true w →
      (componentMinor I sink a).mulVecLin
        (word (componentMinor I sink .f).mulVecLin
          ((componentMinor I sink .t).mulVecLin - (componentMinor I sink .f).mulVecLin) w x) = 0)
    (x : V4) (w : List Bool) (hw : k + l ≤ w.count true) :
    (leading I a).mulVecLin (word (leading I .f).mulVecLin
      (leading I .t - leading I .f).mulVecLin w ((leading I b).mulVecLin x)) = 0 :=
  two_component_word_zero_between_optional_digits I source sink order (some a) (some b) ha hb
    k l upper lower x w hw

/-- On a persistent regular-binary two-state component, any trit commutes with
binary zero and annihilates the binary difference on both sides. -/
theorem persistent_two_state_ternary_annihilation (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (c : Fin 3) :
    let D := fun a => (componentMinor I e a).mulVecLin
    let P := D (tritSym c)
    let E := D .t - D .f
    D .f * P = P * D .f ∧ E * P = 0 ∧ P * E = 0 := by
  let D := fun a => (componentMinor I e a).mulVecLin
  let A := D .d0
  obtain ⟨_, _, _, ba, ca, agree, _, rangeE⟩ :=
    persistent_two_state_component_structure I hw h00 hs o e hc hf ht persistent
  have pad : D (tritSym c) = A := by
    fin_cases c
    · rfl
    · exact congrArg Matrix.mulVecLin ba
    · exact congrArg Matrix.mulVecLin ca
  change D .f * D (tritSym c) = D (tritSym c) * D .f ∧
    (D .t - D .f) * D (tritSym c) = 0 ∧ D (tritSym c) * (D .t - D .f) = 0
  rw [pad]
  refine ⟨(componentMinor_linearRadix I o e hc hw).f0, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change D .t (A x) - D .f (A x) = 0
    exact sub_eq_zero.mpr (agree _ (LinearMap.mem_range_self A x))
  · apply LinearMap.ext
    intro x
    have mem : (D .t - D .f) x ∈ A.ker :=
      rangeE ▸ LinearMap.mem_range_self (D .t - D .f) x
    exact LinearMap.mem_ker.mp mem

/-- Two differences vanish between any two ternary digits in a `2+2` support
with two persistent components and four regular binary minors. -/
theorem strict_two_plus_two_regular_word_zero_between_trits (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (source sink : Fin 2 ↪ Fin 4) (order : TwoComponentOrder I source sink)
    (os ot : Fin 4)
    (hcs : ∀ i, InClass I os i ↔ i ∈ Set.range source)
    (hct : ∀ i, InClass I ot i ↔ i ∈ Set.range sink)
    (regular : ∀ o ∈ ({os, ot} : Set (Fin 4)),
      (localDigit I o .f).det ≠ 0 ∧ (localDigit I o .t).det ≠ 0)
    (persistent : ∀ o ∈ ({os, ot} : Set (Fin 4)), ∀ k : ℕ, ∃ w : List Bool,
      k ≤ w.count true ∧ bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (a b : Fin 3) (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    (leading I (tritSym a)).mulVecLin (word (leading I .f).mulVecLin
      (leading I .t - leading I .f).mulVecLin w ((leading I (tritSym b)).mulVecLin x)) = 0 := by
  have hs' : os ∈ ({os, ot} : Set (Fin 4)) := by simp
  have ht' : ot ∈ ({os, ot} : Set (Fin 4)) := by simp
  obtain ⟨cs, zs, _⟩ := persistent_two_state_ternary_annihilation I hw h00 hs os source hcs
    (regular _ hs').1 (regular _ hs').2 (persistent _ hs') b
  obtain ⟨ct, _, zt⟩ := persistent_two_state_ternary_annihilation I hw h00 hs ot sink hct
    (regular _ ht').1 (regular _ ht').2 (persistent _ ht') a
  exact two_component_word_zero_between_digits I source sink order _ _
    (by fin_cases a <;> trivial) (by fin_cases b <;> trivial) 1 1
    (fun v u hu => word_right_pad_zero _ _ _ cs zs u hu v)
    (fun v u hu => word_left_pad_zero _ _ _ ct zt u hu v) x w hwc

private theorem two_sided_leading_binWord_expansion (I : MatrixInterp 4) (p : List Bool) :
    linearWord I (binWord p) = ((allMasks p.length).map (fun m =>
      if fitsB m p then bitTerm (leading I .f) (leading I .t - leading I .f) m else 0)).sum := by
  unfold linearWord
  rw [eval_binWord]
  ext i j
  simp only [Matrix.submatrix_apply, list_sum_apply, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  by_cases hm : fitsB m p
  · simpa [hm, Matrix.submatrix_apply] using
      congrFun (congrFun (homogeneous_bitTerm_leading I m) i) j
  · simp [hm]

/-- A bound between permitted trit pairs gives the original marked values as
empty-tail offsets plus suffix-dependent bit moments through the cutoff. -/
theorem pad_bit_model_of_two_sided_trits_where (I : MatrixInterp 4) (k D : ℕ)
    (allow : List (Fin 3) → Bool)
    (zero : ∀ a b : Fin 3, allow [a, b] = true → ∀ (x : V4) (m : List Bool), D < m.count true →
      (leading I (tritSym a)).mulVecLin (word (leading I .f).mulVecLin
        (leading I .t - leading I .f).mulVecLin m ((leading I (tritSym b)).mulVecLin x)) = 0) :
    PadModelFor I k 2 (fun e => allow e.trits) (bitPadTerms k D) twoSidedTritPadWord := by
  let left (c : List (Fin 3)) := linearWord I ((c.take 1).map tritSym)
  let right (c : List (Fin 3)) := linearWord I ((c.drop 1).map tritSym)
  let offset (p : List Bool) (c : List (Fin 3)) := I.eval (twoSidedTritPadWord ⟨p, c, []⟩) 0 4
  let seed (s : List Bool) := suffixColumn I (binWord s ++ [.rmark]) - suffixColumn I [.rmark]
  let term (c : List (Fin 3)) (s m : List Bool) := leftMarkerRow I (left c *ᵥ
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m (right c *ᵥ seed s))
  let value : PadBitKey → ℝ
    | .offset p c => offset p c
    | .term c s m => term c s m
  refine ⟨value, ?_⟩
  intro e hp hc admissible
  by_cases ht : e.tailBits = []
  · simp [bitPadTerms, valueOfTerms, value, offset, twoSidedTritPadWord, ht]
  let pre := (e.trits.take 1).map tritSym ++ binWord e.prefixBits ++ (e.trits.drop 1).map tritSym
  have gap := marked_gap_eq (d := 3) I pre (binWord e.tailBits ++ [.rmark]) [.rmark]
  let read : Block →+ ℝ :=
    { toFun := fun M => leftMarkerRow I (left e.trits *ᵥ (M *ᵥ (right e.trits *ᵥ seed e.tailBits)))
      map_zero' := by simp
      map_add' := by intro A B; rw [Matrix.add_mulVec, Matrix.mulVec_add, map_add] }
  have gap' : I.eval (twoSidedTritPadWord e) 0 4 - offset e.prefixBits e.trits =
      read (linearWord I (binWord e.prefixBits)) := by
    have linear : linearWord I pre = (pre.map (leading I)).prod := leading_eval I pre
    rw [← linear] at gap
    simpa only [pre, linearWord_append, ← Matrix.mulVec_mulVec, left, right, seed,
      read, AddMonoidHom.coe_mk, ZeroHom.coe_mk, offset, twoSidedTritPadWord,
      binWord, List.map_nil, List.nil_append, List.append_assoc,
      show Fin.last (3 + 1) = (4 : Fin 5) from rfl] using gap
  rw [two_sided_leading_binWord_expansion, hp, map_list_sum, List.map_map] at gap'
  have van (m : List Bool) (hm : D < m.count true) : term e.trits e.tailBits m = 0 := by
    obtain ⟨a, b, shape⟩ := List.length_eq_two.mp hc
    have ab := zero a b (shape ▸ admissible) (seed e.tailBits) m hm
    simpa [term, shape, left, right, linearWord, leading, MatrixInterp.eval] using
      congrArg (leftMarkerRow I) ab
  have readTerm (m : List Bool) : read (bitTerm (leading I .f) (leading I .t - leading I .f) m) =
      term e.trits e.tailBits m := by
    simp only [term, difference_word_apply]
    rfl
  have filterSum (ms : List (List Bool)) :
      (ms.map (fun m => read
        (if fitsB m e.prefixBits then bitTerm (leading I .f) (leading I .t - leading I .f) m else 0))).sum =
      ((ms.filter (fun m => decide (m.count true ≤ D) && fitsB m e.prefixBits)).map
        (fun m => term e.trits e.tailBits m)).sum := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      cases fit : fitsB m e.prefixBits with
      | false => simp [fit, ih]
      | true =>
        by_cases hd : m.count true ≤ D
        · simp [fit, hd, ih, readTerm]
        · simp [fit, hd, ih, readTerm, van m (Nat.lt_of_not_ge hd)]
  have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
  simp only [bitPadTerms, hn, Bool.false_eq_true, ↓reduceIte, valueOfTerms, List.map_cons,
    List.sum_cons, List.map_map, Function.comp_def, value, Nat.cast_one, one_mul]
  have gap'' := gap'.trans (filterSum (allMasks k))
  exact (sub_eq_iff_eq_add.mp gap'').trans (add_comm _ _)

/-- When both trit positions are free, every pair uses the same cutoff. -/
theorem pad_bit_model_of_two_sided_trits (I : MatrixInterp 4) (k D : ℕ)
    (zero : ∀ (a b : Fin 3) (x : V4) (m : List Bool), D < m.count true →
      (leading I (tritSym a)).mulVecLin (word (leading I .f).mulVecLin
        (leading I .t - leading I .f).mulVecLin m ((leading I (tritSym b)).mulVecLin x)) = 0) :
    PadModelFor I k 2 (fun _ => true) (bitPadTerms k D) twoSidedTritPadWord :=
  pad_bit_model_of_two_sided_trits_where I k D (fun _ => true) (fun a b _ => zero a b)

end
end LogicUnity.Lanes.AstraC4
