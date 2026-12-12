import LogicUnity.Lanes.AstraC4.EndPairLine

/-! Rank detects the middle component of the ambient sandwich when the
pair action of a zero-middle digit annihilates the difference line. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section

variable {I : MatrixInterp 4} {pair : Fin 2 ↪ Fin 4} {mid last : Fin 1 ↪ Fin 4}

private abbrev M (I : MatrixInterp 4) (a : Sym) := (leading I a).mulVecLin
private abbrev Q (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) (a : Sym) :=
  (componentMinor I pair a).mulVecLin
private abbrev E (I : MatrixInterp 4) := M I .t - M I .f
private abbrev D (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) := Q I pair .t - Q I pair .f

private theorem pair_projection (ord : ThreeComponentOrder I pair mid last)
    (a : Sym) (ha : IsDigit a) (x : V4) :
    componentProject pair (M I a x) = Q I pair a (componentProject pair x) := by
  funext i
  change ∑ j, leading I a (pair i) j * x j =
    ∑ j, leading I a (pair i) (pair j) * x (pair j)
  symm
  apply Fintype.sum_of_injective pair pair.injective
  · intro j hj
    have hi := (ord.first_iff (pair i)).mpr ⟨i,rfl⟩
    have hn := mt (ord.first_iff j).mp hj
    rw [ord.zero a ha _ _ (by omega), zero_mul]
  · intro j
    rfl

private theorem diff_projection (ord : ThreeComponentOrder I pair mid last) (x : V4) :
    componentProject pair (E I x) = D I pair (componentProject pair x) := by
  change componentProject pair (M I .t x - M I .f x) = _
  rw [map_sub, pair_projection ord .t trivial, pair_projection ord .f trivial]
  rfl

private theorem middle_of_zero_pair (ord : ThreeComponentOrder I pair mid last)
    (a : Sym) (ha : IsDigit a) (x : V4) (hx : componentProject pair x = 0) :
    M I a x (mid 0) = leading I a (mid 0) (mid 0) * x (mid 0) := by
  have hm := (ord.middle_iff (mid 0)).mpr ⟨0,rfl⟩
  change ∑ j, leading I a (mid 0) j * x j = _
  rw [Finset.sum_eq_single (mid 0)]
  · intro j _ ne
    by_cases hj : ord.level j = 0
    · obtain ⟨i,rfl⟩ := (ord.first_iff j).mp hj
      rw [show x (pair i) = 0 from congrFun hx i, mul_zero]
    · have hmid : ord.level j ≠ 1 := by
        intro h
        obtain ⟨i,rfl⟩ := (ord.middle_iff j).mp h
        fin_cases i
        exact ne rfl
      rw [ord.zero a ha _ _ (by omega), zero_mul]
  · simp

private theorem terminal_supported (ord : ThreeComponentOrder I pair mid last)
    (x : V4) (hp : componentProject pair x = 0) (hm : x (mid 0) = 0) :
    x ∈ Submodule.span ℝ {Pi.single (last 0) (1 : ℝ)} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x (last 0), funext fun i => ?_⟩
  by_cases he : i = last 0
  · subst i
    simp
  · simp [Pi.single_eq_of_ne he]
    symm
    have hn : ord.level i ≠ 2 := by
      intro h
      obtain ⟨j,rfl⟩ := (ord.last_iff i).mp h
      fin_cases j
      exact he rfl
    by_cases hf : ord.level i = 0
    · obtain ⟨j,rfl⟩ := (ord.first_iff i).mp hf
      exact congrFun hp j
    · obtain ⟨j,rfl⟩ := (ord.middle_iff i).mp (by omega)
      fin_cases j
      exact hm

private theorem terminal_annihilated (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    {x : V4} (hx : x ∈ Submodule.span ℝ {Pi.single (last 0) (1 : ℝ)}) :
    E I x = 0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [←hc, map_smul]
  suffices E I (Pi.single (last 0) 1) = 0 by rw [this, smul_zero]
  funext i
  change (leading I .t *ᵥ Pi.single (last 0) 1) i -
    (leading I .f *ᵥ Pi.single (last 0) 1) i = 0
  simp only [mulVec_single_one]
  by_cases h : i = last 0
  · simpa [h] using sub_eq_zero.mpr same
  · have nl := (ord.last_iff (last 0)).mpr ⟨0,rfl⟩
    have nh : ord.level i ≠ 2 := by
      intro eq
      obtain ⟨j,rfl⟩ := (ord.last_iff i).mp eq
      fin_cases j
      exact h rfl
    simp [ord.zero .t trivial _ _ (by omega : ord.level i < ord.level (last 0)),
      ord.zero .f trivial _ _ (by omega : ord.level i < ord.level (last 0))]

private theorem pullback_range (d : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    (d.comp (componentProject pair)).range = d.range := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨componentProject pair v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨componentInclude pair v, by simp⟩

/-- If a digit vanishes on a given pair line and on the middle diagonal,
rank at least three forces the middle link to detect the pair line.
The test works for every lift, with arbitrary singleton coordinates. -/
theorem qpn_zero_middle_digit_detects_annihilated_line (ord : ThreeComponentOrder I pair mid last)
    (d : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (dim : finrank ℝ d.ker = 1)
    (a : Sym) (ha : IsDigit a) (za : leading I a (mid 0) (mid 0) = 0)
    (rank : 3 ≤ (leading I a).rank)
    (ann : ∀ v ∈ d.ker, Q I pair a v = 0)
    (x : V4) (hx : componentProject pair x ∈ d.ker) :
    M I a x (mid 0) = 0 ↔ componentProject pair x = 0 := by
  refine ⟨?_, fun h => by rw [middle_of_zero_pair ord a ha x h, za, zero_mul]⟩
  intro zero
  by_contra ne
  let K := (d.comp (componentProject pair)).ker
  let W : Submodule ℝ V4 := Submodule.span ℝ {Pi.single (last 0) (1 : ℝ)}
  have span : Submodule.span ℝ {componentProject pair x} = d.ker := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    rw [finrank_span_singleton ne, dim]
  have dimK : finrank ℝ K = 3 := by
    have hu := (d.comp (componentProject pair)).finrank_range_add_finrank_ker
    have hd := d.finrank_range_add_finrank_ker
    rw [pullback_range] at hu
    simp only [Module.finrank_fin_fun, dim] at hu hd
    change finrank ℝ (d.comp (componentProject pair)).ker = 3
    omega
  have maps (v : V4) (hv : v ∈ K) : M I a v ∈ W := by
    have p : componentProject pair v ∈ d.ker := hv
    have hq := ann _ p
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ p)
    have hm := middle_of_zero_pair ord a ha (v - c • x) (by rw [map_sub, map_smul, hc, sub_self])
    rw [za,zero_mul,map_sub,map_smul] at hm
    change M I a v (mid 0) - c * M I a x (mid 0) = 0 at hm
    rw [zero,mul_zero,sub_zero] at hm
    exact terminal_supported ord _ ((pair_projection ord a ha v).trans hq) hm
  let A := (M I a).comp K.subtype
  have low : A.range ≤ W := by rintro _ ⟨v,rfl⟩; exact maps _ v.property
  have exactW : finrank ℝ W = 1 :=
    finrank_span_singleton (by intro e; simpa using congrFun e (last 0))
  let inc : A.ker →ₗ[ℝ] (M I a).ker :=
    (K.subtype.comp A.ker.subtype).codRestrict _ (fun v => v.property)
  have bound := LinearMap.finrank_le_finrank_of_injective (f := inc)
    (by intro v w h; exact Subtype.ext (Subtype.ext (congrArg (fun z : (M I a).ker => z.val) h)))
  have rr := A.finrank_range_add_finrank_ker
  have rm := (M I a).finrank_range_add_finrank_ker
  have rw' := Submodule.finrank_mono low
  rw [exactW] at rw'
  rw [dimK] at rr
  simp only [Module.finrank_fin_fun] at rm
  change 3 ≤ finrank ℝ (M I a).range at rank
  omega

/-- Once a product has lost the pair component, a word before the next
difference contributes only its middle diagonals. The last singleton
can receive arbitrary links because the difference annihilates it. -/
theorem qpn_left_singleton_scale (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (U : Module.End ℝ V4) (zero_pair : ∀ x, componentProject pair (U x) = 0)
    (w : List Sym) (digits : ∀ a ∈ w, IsDigit a) :
    E I * (w.map (M I)).prod * U =
      (w.map (fun a => leading I a (mid 0) (mid 0))).prod • (E I * U) := by
  let p := fun a => leading I a (mid 0) (mid 0)
  apply LinearMap.ext
  intro x
  have track : componentProject pair ((w.map (M I)).prod (U x)) = 0 ∧
      (w.map (M I)).prod (U x) (mid 0) = (w.map p).prod * U x (mid 0) := by
    induction w with
    | nil => simp [zero_pair]
    | cons a w ih =>
      obtain ⟨hpair,hmid⟩ := ih (fun b hb => digits b (List.mem_cons_of_mem a hb))
      have ha := digits a (by simp)
      simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
      rw [pair_projection ord a ha, middle_of_zero_pair ord a ha _ hpair,
        hpair,map_zero,hmid,mul_assoc]
      exact ⟨rfl,rfl⟩
  let c := (w.map p).prod
  let y := (w.map (M I)).prod (U x) - c • U x
  have z : E I y = 0 := by
    apply terminal_annihilated ord same
    apply terminal_supported ord
    · dsimp only [y]
      rw [map_sub,map_smul,track.1,zero_pair,smul_zero,sub_zero]
    · change (w.map (M I)).prod (U x) (mid 0) - c * U x (mid 0) = 0
      exact sub_eq_zero.mpr track.2
  simp only [y,map_sub,map_smul,sub_eq_zero] at z
  exact z

/-- Inserting a digit word between the two leftmost differences of a
finite QPN sandwich multiplies it by the product of the middle diagonals.
The intervening word on the pair side is arbitrary as well. -/
theorem finite_qpn_three_difference_left_scale (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (w v : List Sym) (wd : ∀ a ∈ w, IsDigit a) (vd : ∀ a ∈ v, IsDigit a) :
    let U := E I * (v.map (M I)).prod * E I
    E I * (w.map (M I)).prod * U =
      (w.map (fun a => leading I a (mid 0) (mid 0))).prod • (E I * U) := by
  intro U
  have step (s : List Sym) (sd : ∀ a ∈ s, IsDigit a) (x : V4) :
      componentProject pair ((s.map (M I)).prod x) =
        (s.map (Q I pair)).prod (componentProject pair x) := by
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
      rw [pair_projection ord a (sd a (by simp)),
        ih (fun b hb => sd b (List.mem_cons_of_mem a hb))]
  apply qpn_left_singleton_scale ord same U _ w wd
  intro x
  change componentProject pair (E I ((v.map (M I)).prod (E I x))) = 0
  rw [diff_projection ord,step v vd,diff_projection ord]
  exact LinearMap.congr_fun (finite_component_mixed_word_zero I hw o pair hc finite v vd)
    (componentProject pair x)


/-- In the left-annihilating singular branch, the middle coordinate alone
detects the difference line through the ambient sandwich with binary one.
Its range has dimension one and is transverse to the terminal singleton. -/
theorem strict_finite_qpn_tZero_left_annihilation (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (zt : leading I .t (mid 0) (mid 0) = 0)
    (fd : Q I pair .f * D I pair = 0) :
    let U := E I * M I .t * E I
    let V := (D I pair).comp (componentProject pair)
    (∀ x, U x (mid 0) = 0 ↔ V x = 0) ∧ U.ker = V.ker ∧
      finrank ℝ U.range = 1 ∧
      ∀ a, IsDigit a → leading I a (mid 0) (mid 0) = 0 → E I * M I a * U = 0 := by
  have unequal := strict_rightmost_pair_middle_unequal I hw h00 hs pair mid last ord o hc
  have zb := three_component_middle_unequal_zero I hw pair mid last ord unequal
  have ne : Q I pair .t ≠ Q I pair .f := fun eq =>
    no_strict_of_matching_qpn_middle_trit_zero I hw h00 pair mid last ord eq zb r hs
  obtain ⟨line,dim,_⟩ := finite_component_difference_line I hw o pair hc ne finite
  have same := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  have fne : leading I .f (mid 0) (mid 0) ≠ 0 := by
    intro h
    exact unequal (zt.trans h.symm)
  have ann (v : Fin 2 → ℝ) (hv : v ∈ (D I pair).ker) : Q I pair .t v = 0 := by
    have h := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    rw [show Q I pair .t v = Q I pair .f v from h]
    obtain ⟨w,rfl⟩ := show v ∈ (D I pair).range from line.symm ▸ hv
    exact LinearMap.congr_fun fd w
  let U := E I * M I .t * E I
  let V := (D I pair).comp (componentProject pair)
  have enters (x : V4) : componentProject pair (E I x) ∈ (D I pair).ker := by
    rw [diff_projection ord,←line]
    exact LinearMap.mem_range_self _ _
  have zero_pair (x : V4) : componentProject pair (M I .t (E I x)) = 0 :=
    (pair_projection ord .t trivial _).trans (ann _ (enters x))
  have test (x : V4) : U x (mid 0) = 0 ↔ V x = 0 := by
    change E I (M I .t (E I x)) (mid 0) = 0 ↔ _
    change (M I .t (M I .t (E I x))) (mid 0) - (M I .f (M I .t (E I x))) (mid 0) = 0 ↔ _
    rw [middle_of_zero_pair ord .t trivial _ (zero_pair x),
      middle_of_zero_pair ord .f trivial _ (zero_pair x), zt, zero_mul, zero_sub, neg_eq_zero]
    have H := qpn_zero_middle_digit_detects_annihilated_line ord (D I pair) dim .t trivial zt
      (strict_rank_ge_three I hw h00 hs (s := .t) trivial) ann _ (enters x)
    rw [diff_projection ord] at H
    exact (mul_eq_zero_iff_left fne).trans H
  have ker : U.ker = V.ker := by
    ext x
    change U x = 0 ↔ V x = 0
    exact ⟨fun h => (test x).mp (congrFun h (mid 0)), fun h => by
      change E I (M I .t (E I x)) = 0
      apply terminal_annihilated ord same
      apply terminal_supported ord _ (zero_pair x)
      apply (middle_of_zero_pair ord .t trivial _ ((diff_projection ord x).trans h)).trans
      rw [zt,zero_mul]⟩
  refine ⟨test,ker,?_,?_⟩
  · have hu := U.finrank_range_add_finrank_ker
    have hv := V.finrank_range_add_finrank_ker
    rw [ker] at hu
    have vr : V.range = (D I pair).range := pullback_range _
    rw [vr,line,dim] at hv
    change finrank ℝ U.range = 1
    omega
  · intro a ha za
    apply LinearMap.ext
    intro x
    have pu : componentProject pair (U x) = 0 := by
      change componentProject pair (E I (M I .t (E I x))) = 0
      rw [diff_projection ord,zero_pair,map_zero]
    change E I (M I a (U x)) = 0
    apply terminal_annihilated ord same
    apply terminal_supported ord _
    · rw [pair_projection ord a ha,pu,map_zero]
    · rw [middle_of_zero_pair ord a ha _ pu,za,zero_mul]


end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_zero_middle_digit_detects_annihilated_line
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_qpn_tZero_left_annihilation

#print axioms LogicUnity.Lanes.AstraC4.qpn_left_singleton_scale
#print axioms LogicUnity.Lanes.AstraC4.finite_qpn_three_difference_left_scale
