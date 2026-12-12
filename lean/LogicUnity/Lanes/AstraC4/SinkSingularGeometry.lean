import LogicUnity.Lanes.AstraC4.SinkMiddlePaddedDegree
import LogicUnity.Lanes.AstraC4.SourceSingularBinaryOne
import LogicUnity.Lanes.AstraC4.TwoStatePersistence

/-! Image planes and kernel lines of singular binary digits on a sink complement. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

noncomputable section

/-- A singular binary zero on the three-state complement forces a positive
sink diagonal. Its image plane and kernel line split the component. -/
theorem strict_sink_three_state_singular_f_split (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) :
    let F := threeStateDigit I s .f
    0 < leading I .f s s ∧ finrank ℝ F.range = 2 ∧
      finrank ℝ (F * F).range = 2 ∧ IsCompl F.range F.ker := by
  let F := threeStateDigit I s .f
  let G := (leading I .f).mulVecLin
  let J := componentInclude (threeStateEmbedding s)
  have inj : Function.Injective J := fun x y h => by
    simpa only [J, componentProject_include] using congrArg (componentProject (threeStateEmbedding s)) h
  have eq (x) : J (F x) = G (J x) := sink_componentInclude_digit I s sink .f trivial x
  have rf : finrank ℝ F.range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .f trivial hf
  have square := strict_square_f_rank I hw h00 hs
  rw [pow_two, Matrix.rank, Matrix.mulVecLin_mul] at square
  change 3 ≤ finrank ℝ (G * G).range at square
  have pos : 0 < leading I .f s s := by
    apply lt_of_le_of_ne (I.nonneg .f s.castSucc s.castSucc)
    intro hz
    have bound : (G * G).range ≤ F.range.map J := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := sink_zero_digit_included I s sink .f trivial hz.symm x
      change G (G x) ∈ F.range.map J
      change J y = G x at hy
      exact ⟨F y, LinearMap.mem_range_self _ _, (eq y).trans (congrArg G hy)⟩
    have d := (Submodule.equivMapOfInjective J inj F.range).finrank_eq
    have b := Submodule.finrank_mono bound
    omega
  have kernel : (F * F).ker.map J ≤ (G * G).ker := by
    rintro _ ⟨x, hx, rfl⟩
    change G (G (J x)) = 0
    rw [← eq, ← eq, show F (F x) = 0 from hx, map_zero]
  have k := Submodule.finrank_mono kernel
  have d := (Submodule.equivMapOfInjective J inj (F * F).ker).finrank_eq
  have g := (G * G).finrank_range_add_finrank_ker
  have f := (F * F).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at g f
  have le : (F * F).range ≤ F.range := LinearMap.range_comp_le_range _ _
  have b := Submodule.finrank_mono le
  have sq : finrank ℝ (F * F).range = 2 := by omega
  refine ⟨pos, rf, sq, (Submodule.isCompl_iff_disjoint _ _
    F.finrank_range_add_finrank_ker.symm.le).mpr ?_⟩
  apply Submodule.disjoint_ker_of_finrank_le
  rw [← LinearMap.range_comp]
  exact rf.le.trans sq.ge

/-- When exactly one binary digit is singular, the middle trit has rank two
on the same three coordinates, for either singleton orientation. -/
theorem strict_three_state_middle_rank_two_of_one_singular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (h : ((localDigit I o .f).det = 0 ∧ (localDigit I o .t).det ≠ 0) ∨
      ((localDigit I o .f).det ≠ 0 ∧ (localDigit I o .t).det = 0)) :
    finrank ℝ (threeStateDigit I s .d1).range = 2 := by
  apply strict_singular_three_state_rank_two I hw h00 hs s o hc .d1 trivial
  by_contra hb
  have agree := binary_singular_iff_of_regular_middle (local_relations I hw o) hb
  rcases h with ⟨hf,ht⟩ | ⟨hf,ht⟩
  · exact ht (agree.mp hf)
  · exact hf (agree.mpr ht)

/-- With regular binary one, the first two ternary digits have the same image
and kernel as binary zero. Binary one preserves both summands bijectively.
Ternary two maps the plane onto itself and preserves the line. -/
theorem strict_sink_three_state_singular_f_regular_t (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (_sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0) :
    let D := threeStateDigit I s
    let P := (D .f).range
    let K := (D .f).ker
    (D .d0).range = P ∧ (D .d1).range = P ∧
      (D .d0).ker = K ∧ (D .d1).ker = K ∧
      P.map (D .t) = P ∧ K.map (D .t) = K ∧
      P.map (D .d2) = P ∧ K.map (D .d2) ≤ K := by
  let F := threeStateDigit I s .f
  let T := threeStateDigit I s .t
  let A := threeStateDigit I s .d0
  let B := threeStateDigit I s .d1
  let C := threeStateDigit I s .d2
  have rel : LinearRadix F T A B C := componentMinor_linearRadix I o (threeStateEmbedding s)
    (threeState_class_range I s o hc) hw
  have bt : Function.Bijective T := threeStateDigit_bijective I s o hc .t ht
  have rf : Module.finrank ℝ F.range = 2 :=
    strict_singular_three_state_rank_two I hw h00 hs s o hc .f trivial hf
  have rb : Module.finrank ℝ B.range = 2 :=
    strict_three_state_middle_rank_two_of_one_singular I hw h00 hs s o hc (Or.inl ⟨hf, ht⟩)
  exact rel.regular_binary_one_geometry bt (rf.trans rb.symm)

/-- On the singular-zero, regular-one component, two differences together with
any occurrence of binary zero annihilate the entire three-state action. -/
theorem strict_sink_three_state_mixed_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (w : List Bool) (hwc : 2 ≤ w.count true) (hz : false ∈ w) :
    let D := threeStateDigit I s
    DifferenceSpace.word (D .f) (D .t - D .f) w = 0 := by
  let D := threeStateDigit I s
  let F := D .f
  let T := D .t
  let P := F.range
  let K := F.ker
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨_, rank, _, split⟩ := strict_sink_three_state_singular_f_split I hw h00 hs s o sink hc hf
  obtain ⟨ar, br, ak, _, tp, tk, cp, _⟩ :=
    strict_sink_three_state_singular_f_regular_t I hw h00 hs s o sink hc hf ht
  have fp : P.map F ≤ P := LinearMap.map_le_range
  have ap : P.map (D .d0) ≤ P := LinearMap.map_le_range.trans ar.le
  have bp : P.map (D .d1) ≤ P := LinearMap.map_le_range.trans br.le
  let f := ternaryRestrict P F fp
  let t := ternaryRestrict P T tp.le
  have uf : IsUnit f := ternaryRestrict_isUnit_of_disjoint P fp split.disjoint
  have bt := threeStateDigit_bijective I s o hc .t ht
  have ut : IsUnit t := (Module.End.isUnit_iff _).mpr
    (ternaryRestrictEquiv P (LinearEquiv.ofBijective T bt) tp).bijective
  have ua := ternaryRestrict_isUnit_of_disjoint P ap (ak.symm ▸ split.disjoint)
  have plane := (rel.restrict P fp tp.le ap bp cp.le).two_differences_zero_dim_two rank uf ut ua w hwc
  have onP (x : P) : DifferenceSpace.word F (T-F) w x = 0 := by
    have eq := DifferenceSpace.word_intertwines f (t-f) F (T-F) P.subtype (fun _ => rfl) (fun _ => rfl) w x
    change DifferenceSpace.word f (t-f) w = 0 at plane
    rw [plane, LinearMap.zero_apply, map_zero] at eq
    exact eq.symm
  let tK := ternaryRestrict K T tk.le
  have onK (x : K) : DifferenceSpace.word F (T-F) w x = 0 := by
    have z : DifferenceSpace.word (0 : Module.End ℝ K) tK w = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨false, hz, rfl⟩)
    have eq := DifferenceSpace.word_intertwines 0 tK F (T-F) K.subtype
      (fun v => (show F v = 0 from v.property).symm)
      (fun v => by change T v = T v - F v; rw [show F v = 0 from v.property, sub_zero]) w x
    rw [z, LinearMap.zero_apply, map_zero] at eq
    exact eq.symm
  apply LinearMap.ext
  intro x
  obtain ⟨p, hp, k, hk, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ P ⊔ K by rw [split.sup_eq_top]; trivial)
  change DifferenceSpace.word F (T-F) w (p + k) = 0
  rw [map_add, onP ⟨p,hp⟩, onK ⟨k,hk⟩, zero_add]

/-- With regular binary zero, the last two ternary digits share the image and
kernel of binary one. Binary zero acts bijectively on each summand. -/
theorem strict_sink_three_state_regular_f_singular_t (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (_sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0) :
    let D := threeStateDigit I s
    let P := (D .t).range
    let K := (D .t).ker
    (D .d2).range = P ∧ (D .d1).range = P ∧
      (D .d2).ker = K ∧ (D .d1).ker = K ∧
      P.map (D .f) = P ∧ K.map (D .f) = K ∧
      P.map (D .d0) = P ∧ K.map (D .d0) ≤ K := by
  let F := threeStateDigit I s .f
  let T := threeStateDigit I s .t
  let A := threeStateDigit I s .d0
  let B := threeStateDigit I s .d1
  let C := threeStateDigit I s .d2
  have rel : LinearRadix F T A B C := componentMinor_linearRadix I o (threeStateEmbedding s)
    (threeState_class_range I s o hc) hw
  have bf : Function.Bijective F := threeStateDigit_bijective I s o hc .f hf
  have rt : Module.finrank ℝ T.range = 2 :=
    strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have rb : Module.finrank ℝ B.range = 2 :=
    strict_three_state_middle_rank_two_of_one_singular I hw h00 hs s o hc (Or.inr ⟨hf, ht⟩)
  exact rel.reverse_digits.regular_binary_one_geometry bf (rt.trans rb.symm)

/-- On the image of a singular binary one, any two differences kill a
binary word when binary zero is regular. -/
theorem strict_three_state_singular_t_word_zero_on_range (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (w : List Bool) (hwc : 2 ≤ w.count true) (x : Fin 3 → ℝ)
    (hx : x ∈ (threeStateDigit I s .t).range) :
    let D := threeStateDigit I s
    DifferenceSpace.word (D .f) (D .t - D .f) w x = 0 := by
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  exact rel.two_differences_zero_on_binary_one_range (threeStateDigit_bijective I s o hc .f hf)
    (strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht)
    (strict_three_state_middle_rank_two_of_one_singular I hw h00 hs s o hc (Or.inr ⟨hf, ht⟩)) w hwc x hx
/-- On the three-state component, regular binary zero and singular
binary one force binary one and its square to have rank two. The binary-one
image plane and kernel line are complementary. -/
theorem strict_three_state_singular_t_split (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0) :
    let T := threeStateDigit I s .t
    finrank ℝ T.range = 2 ∧ finrank ℝ (T * T).range = 2 ∧ IsCompl T.range T.ker := by
  let D := threeStateDigit I s
  let T := D .t
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have rt : finrank ℝ T.range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have rb : finrank ℝ (D .d1).range = 2 := strict_three_state_middle_rank_two_of_one_singular I hw h00 hs s o hc (Or.inr ⟨hf, ht⟩)
  have split : IsCompl T.range T.ker := rel.reverse_digits.image_ker_compl_of_regular_binary_one
    (threeStateDigit_bijective I s o hc .f hf) (rt.trans rb.symm)
  have inj : Function.Injective (T.domRestrict T.range) :=
    LinearMap.injective_domRestrict_iff.mpr (disjoint_iff.mp split.disjoint)
  have sq := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at sq
  exact ⟨rt, sq.trans rt, split⟩

/-- Two differences annihilate the singular binary-zero image on the right,
and the singular binary zero annihilates their range on the left. -/
theorem strict_sink_three_state_singular_f_word_products (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (w : List Bool) (hwc : 2 ≤ w.count true) :
    let D := threeStateDigit I s
    let W := DifferenceSpace.word (D .f) (D .t - D .f) w
    W * D .f = 0 ∧ D .f * W = 0 := by
  constructor
  · simpa using strict_sink_three_state_mixed_word_zero I hw h00 hs s o sink hc hf ht
      (w ++ [false]) (by simpa using hwc) (by simp)
  · simpa using strict_sink_three_state_mixed_word_zero I hw h00 hs s o sink hc hf ht
      (false :: w) (by simpa using hwc) (by simp)

/-- Two differences annihilate the singular binary-one image on the right,
and the singular binary one annihilates their range on the left. -/
theorem strict_sink_three_state_singular_t_word_products (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (w : List Bool) (hwc : 2 ≤ w.count true) :
    let D := threeStateDigit I s
    let W := DifferenceSpace.word (D .f) (D .t - D .f) w
    W * D .t = 0 ∧ D .t * W = 0 := by
  let D := threeStateDigit I s
  let F := D .f
  let T := D .t
  let W := DifferenceSpace.word F (T - F) w
  have onP (p) (hp : p ∈ T.range) : W p = 0 :=
    strict_three_state_singular_t_word_zero_on_range I hw h00 hs s o hc hf ht w hwc p hp
  refine ⟨LinearMap.ext (fun x => onP (T x) (LinearMap.mem_range_self T x)), ?_⟩
  obtain ⟨_, _, split⟩ := strict_three_state_singular_t_split I hw h00 hs s o hc hf ht
  obtain ⟨_, _, _, _, _, fk, _, _⟩ := strict_sink_three_state_regular_f_singular_t I hw h00 hs s o sink hc hf ht
  have stable (u : List Bool) (k) (hk : k ∈ T.ker) : DifferenceSpace.word F (T - F) u k ∈ T.ker := by
    induction u with
    | nil => exact hk
    | cons b u ih =>
      let y := DifferenceSpace.word F (T - F) u k
      have fy : F y ∈ T.ker := fk.le ⟨y, ih, rfl⟩
      cases b
      · exact fy
      · change T y - F y ∈ T.ker
        rw [show T y = 0 from ih, zero_sub]
        exact T.ker.neg_mem fy
  apply LinearMap.ext
  intro x
  obtain ⟨p, hp, k, hk, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ T.range ⊔ T.ker by rw [split.sup_eq_top]; trivial)
  change T (W (p + k)) = 0
  rw [map_add, onP p hp, zero_add]
  exact stable w k hk

open DifferenceSpace

/-- A left annihilator of two differences on the component lifts to a
left annihilator of three differences when the sink binaries agree. -/
private theorem lift_left_word_zero (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (diag : leading I .t s s = leading I .f s s)
    (a : Sym) (ha : IsDigit a)
    (kill : ∀ u : List Bool, 2 ≤ u.count true →
      threeStateDigit I s a * word (threeStateDigit I s .f)
        (threeStateDigit I s .t - threeStateDigit I s .f) u = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    (leading I a).mulVecLin (word (leading I .f).mulVecLin
      (leading I .t - leading I .f).mulVecLin w x) = 0 := by
  let J := componentInclude (threeStateEmbedding s)
  let F := (leading I .f).mulVecLin
  let E := (leading I .t - leading I .f).mulVecLin
  have step (y : V4) (hy : y ∈ J.range) :
      wordSpace F E y 2 ≤ (leading I a).mulVecLin.ker := by
    obtain ⟨v, rfl⟩ := hy
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change (leading I a).mulVecLin (word F E u (J v)) = 0
    rw [← sink_included_word I s sink, ← sink_componentInclude_digit I s sink a ha]
    have z := LinearMap.congr_fun (kill u hu) v
    change threeStateDigit I s a _ = 0 at z
    rw [z, map_zero]
  exact wordSpace_le_of_filtration F E x (sink_word_enters_component I s sink diag x) step
    (word_mem F E x 3 w hwc)

/-- A zero middle diagonal enters the component before the fixed digit
is applied, so the component's right annihilator lifts at the same degree. -/
private theorem lift_right_middle_pad_zero (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (hb : leading I .d1 s s = 0) (a : Sym) (ha : IsDigit a)
    (w : List Bool) (kill : word (threeStateDigit I s .f)
      (threeStateDigit I s .t - threeStateDigit I s .f) w * threeStateDigit I s a = 0)
    (x : V4) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin ((leading I .d1).mulVecLin x)) = 0 := by
  obtain ⟨v, hv⟩ := sink_zero_digit_included I s sink .d1 trivial hb x
  rw [← hv, ← sink_componentInclude_digit I s sink a ha, ← sink_included_word I s sink]
  have z := LinearMap.congr_fun kill v
  change word _ _ w (threeStateDigit I s a v) = 0 at z
  rw [z, map_zero]

/-- At a matching sink, singular binary zero kills three differences on its right. -/
theorem strict_sink_singular_f_left_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (diag : leading I .t s s = leading I .f s s) (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    (leading I .f).mulVecLin (word (leading I .f).mulVecLin
      (leading I .t - leading I .f).mulVecLin w x) = 0 :=
  lift_left_word_zero I s sink diag .f trivial
    (fun u hu => (strict_sink_three_state_singular_f_word_products I hw h00 hs s o sink hc hf ht u hu).2)
    x w hwc

/-- Binary zero followed by a middle trit with zero sink diagonal is a right pad
for two differences when it is the unique singular binary on the complement. -/
theorem strict_sink_singular_f_middle_pad_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (hb : leading I .d1 s s = 0) (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I .f).mulVecLin ((leading I .d1).mulVecLin x)) = 0 :=
  lift_right_middle_pad_zero I s sink hb .f trivial w
    (strict_sink_three_state_singular_f_word_products I hw h00 hs s o sink hc hf ht w hwc).1 x

/-- At a matching sink, singular binary one kills three differences on its right. -/
theorem strict_sink_singular_t_left_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (diag : leading I .t s s = leading I .f s s) (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    (leading I .t).mulVecLin (word (leading I .f).mulVecLin
      (leading I .t - leading I .f).mulVecLin w x) = 0 :=
  lift_left_word_zero I s sink diag .t trivial
    (fun u hu => (strict_sink_three_state_singular_t_word_products I hw h00 hs s o sink hc hf ht u hu).2)
    x w hwc

/-- Binary one followed by a middle trit with zero sink diagonal is a right pad
for two differences when it is the unique singular binary on the complement. -/
theorem strict_sink_singular_t_middle_pad_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (hb : leading I .d1 s s = 0) (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I .t).mulVecLin ((leading I .d1).mulVecLin x)) = 0 :=
  lift_right_middle_pad_zero I s sink hb .t trivial w
    (strict_sink_three_state_singular_t_word_products I hw h00 hs s o sink hc hf ht w hwc).1 x

end
end LogicUnity.Lanes.AstraC4
