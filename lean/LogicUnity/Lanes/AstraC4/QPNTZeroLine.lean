import LogicUnity.Lanes.AstraC4.EndPairLine

/-! For a finite actual QPN pair with vanishing middle t, the joint
kernel of two ambient products detects the difference line exactly. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
  Matrix DifferenceSpace Module

noncomputable section
namespace QPNTZero

variable {I : MatrixInterp 4} {pair : Fin 2 ↪ Fin 4} {mid last : Fin 1 ↪ Fin 4}

private abbrev M (I : MatrixInterp 4) (a : Sym) := (leading I a).mulVecLin
private abbrev Q (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) (a : Sym) :=
  (componentMinor I pair a).mulVecLin
private abbrev E (I : MatrixInterp 4) := M I .t - M I .f
private abbrev D (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) := Q I pair .t - Q I pair .f

private theorem proj (ord : ThreeComponentOrder I pair mid last)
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

private theorem projE (ord : ThreeComponentOrder I pair mid last) (x : V4) :
    componentProject pair (E I x) = D I pair (componentProject pair x) := by
  change componentProject pair (M I .t x - M I .f x) = _
  rw [map_sub, proj ord .t trivial, proj ord .f trivial]
  rfl

/-- The two observations factor through the pair projection, even in
the presence of unrestricted links into and out of the middle state. -/
private theorem on_kernel (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (a : Sym) (ha : IsDigit a) (z : leading I a (mid 0) (mid 0) = 0)
    (x : V4) (hx : componentProject pair x = 0) : E I (M I a x) = 0 := by
  have hm := (ord.middle_iff (mid 0)).mpr ⟨0,rfl⟩
  have hn := (ord.last_iff (last 0)).mpr ⟨0,rfl⟩
  have hq : componentProject pair (M I a x) = 0 := by rw [proj ord a ha, hx, map_zero]
  have y (j : Fin 4) (hj : j ≠ last 0) : M I a x j = 0 := by
    have lj : ord.level j ≠ 2 := by
      intro eq
      obtain ⟨i,rfl⟩ := (ord.last_iff j).mp eq
      fin_cases i
      exact hj rfl
    by_cases hj0 : ord.level j = 0
    · obtain ⟨i,rfl⟩ := (ord.first_iff j).mp hj0
      exact congrFun hq i
    obtain ⟨i,rfl⟩ := (ord.middle_iff j).mp (by omega)
    fin_cases i
    change ∑ k, leading I a (mid 0) k * x k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : ord.level k = 0
    · obtain ⟨v,rfl⟩ := (ord.first_iff k).mp hk
      rw [show x (pair v) = 0 from congrFun hx v, mul_zero]
    by_cases hk1 : ord.level k = 1
    · obtain ⟨v,rfl⟩ := (ord.middle_iff k).mp hk1
      rw [Subsingleton.elim v 0]
      rw [z, zero_mul]
    rw [ord.zero a ha _ _ (by omega), zero_mul]
  funext i
  apply sub_eq_zero.mpr
  change ∑ j, leading I .t i j * M I a x j = ∑ j, leading I .f i j * M I a x j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = last 0
  · subst j
    by_cases hi : ord.level i = 2
    · obtain ⟨v,rfl⟩ := (ord.last_iff i).mp hi
      rw [Subsingleton.elim v 0]
      rw [same]
    rw [ord.zero .t trivial _ _ (by omega), ord.zero .f trivial _ _ (by omega)]
  rw [y j hj, mul_zero, mul_zero]

private theorem propagate (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (dim : finrank ℝ (D I pair).ker = 1)
    (a : Sym) (ha : IsDigit a) (z : leading I a (mid 0) (mid 0) = 0)
    (x : V4) (hx : componentProject pair x ∈ (D I pair).ker)
    (ne : componentProject pair x ≠ 0) (ann : E I (M I a x) = 0) :
    ∀ y, componentProject pair y ∈ (D I pair).ker → E I (M I a y) = 0 := by
  have span : Submodule.span ℝ {componentProject pair x} = (D I pair).ker := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    rw [finrank_span_singleton ne,dim]
  intro y hy
  rw [←span] at hy
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hy
  have h := on_kernel ord same a ha z (y - c • x) (by rw [map_sub,map_smul,hc,sub_self])
  simpa only [map_sub,map_smul,ann,smul_zero,sub_zero] using h

private theorem mask_zero (ord : ThreeComponentOrder I pair mid last)
    (line : (D I pair).range = (D I pair).ker)
    (inv : ∀ a, IsDigit a → ∀ x ∈ (D I pair).ker, Q I pair a x ∈ (D I pair).ker)
    (killT : ∀ y, componentProject pair y ∈ (D I pair).ker → E I (M I .t y) = 0)
    (killB : ∀ y, componentProject pair y ∈ (D I pair).ker → E I (M I .d1 y) = 0)
    (x : V4) (l r : List Bool) (hl : 1 ≤ l.count true) (hr : 1 ≤ r.count true) :
    word (M I .f) (E I) l (M I .d1 (word (M I .f) (E I) r x)) = 0 := by
  let InLine := fun y => componentProject pair y ∈ (D I pair).ker
  have step (a : Sym) (ha : IsDigit a) (y : V4) (hy : InLine y) : InLine (M I a y) := by
    unfold InLine
    rw [proj ord a ha]
    exact inv a ha _ hy
  have enters : InLine (word (M I .f) (E I) r x) := by
    induction r with
    | nil => simp at hr
    | cons b r ih =>
      cases b
      · exact step .f trivial _ (ih (by simpa using hr))
      · change componentProject pair (E I _) ∈ (D I pair).ker
        rw [projE ord, ←line]
        exact LinearMap.mem_range_self _ _
  suffices ∀ y, InLine y → E I y = 0 → word (M I .f) (E I) l y = 0 from
    this _ (step .d1 trivial _ enters) (killB _ enters)
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l b ih =>
    intro y hy ey
    rw [word_append, Module.End.mul_apply]
    cases b
    · have eq : M I .t y = M I .f y := sub_eq_zero.mp ey
      apply ih (by simpa using hl) _ (step .f trivial _ hy)
      rw [←eq]
      exact killT y hy
    · change word (M I .f) (E I) l (E I y) = 0
      rw [ey,map_zero]

/-- At least one of the two observations is injective on the projected
line. The observing letter is independent of the input. -/
private theorem observe (ord : ThreeComponentOrder I pair mid last)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (line : (D I pair).range = (D I pair).ker)
    (dim : finrank ℝ (D I pair).ker = 1)
    (inv : ∀ a, IsDigit a → ∀ x ∈ (D I pair).ker, Q I pair a x ∈ (D I pair).ker)
    (zt : leading I .t (mid 0) (mid 0) = 0)
    (zb : leading I .d1 (mid 0) (mid 0) = 0) :
    ∃ a : Sym, (a = .t ∨ a = .d1) ∧
      ∀ x, componentProject pair x ∈ (D I pair).ker →
        (E I (M I a x) = 0 ↔ componentProject pair x = 0) := by
  have same := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  by_contra bad
  have kill (a : Sym) (ha : IsDigit a) (z : leading I a (mid 0) (mid 0) = 0)
      (choice : a = .t ∨ a = .d1) :
      ∀ y, componentProject pair y ∈ (D I pair).ker → E I (M I a y) = 0 := by
    by_contra n
    apply bad
    refine ⟨a, choice, fun x hx => ⟨fun h => ?_, on_kernel ord same a ha z x⟩⟩
    by_contra ne
    exact n (propagate ord same dim a ha z x hx ne h)
  have ht := kill .t trivial zt (Or.inl rfl)
  have hb := kill .d1 trivial zb (Or.inr rfl)
  apply no_strict_of_singleton_one_pad_model I hw h00 _ r hs
  apply singleton_affine_model_of_leading_splits I [.d1] 3 3 [(1,1)]
  intro i j hij x l u hl hu
  obtain ⟨rfl,rfl⟩ : i = 1 ∧ j = 1 := by simpa using hij
  have diff : (leading I .t - leading I .f).mulVecLin = E I :=
    LinearMap.ext fun y => Matrix.sub_mulVec _ _ y
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,diff]
  exact mask_zero ord line inv ht hb x l u hl hu

private theorem scales (ord : ThreeComponentOrder I pair mid last)
    (same : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (line : (D I pair).range = (D I pair).ker)
    (dim : finrank ℝ (D I pair).ker = 1)
    (inv : ∀ a, IsDigit a → ∀ x ∈ (D I pair).ker, Q I pair a x ∈ (D I pair).ker)
    (rad : LinearRadix (Q I pair .f) (Q I pair .t) (Q I pair .d0)
      (Q I pair .d1) (Q I pair .d2))
    (inj : Function.Injective (Q I pair .d1)) :
    ∃ c : Sym → ℝ, c .t = c .f ∧ c .d1 ≠ 0 ∧
      (c .f ≠ 0 → c .d0 = c .d1 ∧ c .d2 = c .d1) ∧
      (∀ b, IsDigit b → ∀ x ∈ (D I pair).ker, Q I pair b x = c b • x) ∧
      ∀ a, IsDigit a → leading I a (mid 0) (mid 0) = 0 →
        ∀ w : List Sym, (∀ b ∈ w, IsDigit b) →
          E I * M I a * (w.map (M I)).prod * E I = (w.map c).prod • (E I * M I a * E I) := by
  let K := (D I pair).ker
  have scalar (a : Sym) : ∃ c : ℝ, IsDigit a → ∀ x ∈ K, Q I pair a x = c • x := by
    by_cases ha : IsDigit a
    · obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dim
        ((Q I pair a).restrict (inv a ha))
      exact ⟨c,fun _ x hx => congrArg Subtype.val (LinearMap.congr_fun hc ⟨x,hx⟩)⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose c hc using scalar
  have nzero : K ≠ ⊥ := Submodule.one_le_finrank_iff.mp dim.ge
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nzero
  have eq : Q I pair .t v = Q I pair .f v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  rw [hc .t trivial v hv, hc .f trivial v hv] at eq
  have tf := smul_left_injective ℝ nv eq
  refine ⟨c, tf, ?_, ?_, hc, ?_⟩
  · intro z
    apply nv
    apply inj
    rw [hc .d1 trivial _ hv, z, zero_smul, map_zero]
  · intro cf
    have apply2 (a b : Sym) (ha : IsDigit a) (hb : IsDigit b) :
        (Q I pair a * Q I pair b) v = (c a * c b) • v := by
      rw [Module.End.mul_apply, hc b hb v hv, map_smul, hc a ha v hv, smul_smul, mul_comm]
    have f1 := LinearMap.congr_fun rad.f1 v
    have f2 := LinearMap.congr_fun rad.f2 v
    rw [apply2 .f .d1 trivial trivial, apply2 .d0 .t trivial trivial, tf] at f1
    rw [apply2 .f .d2 trivial trivial, apply2 .d1 .f trivial trivial] at f2
    exact ⟨mul_right_cancel₀ cf ((smul_left_injective ℝ nv f1).symm.trans (mul_comm _ _)),
      mul_left_cancel₀ cf ((smul_left_injective ℝ nv f2).trans (mul_comm _ _))⟩
  intro a ha za w digits
  apply LinearMap.ext
  intro x
  have mem : componentProject pair (E I x) ∈ K := by
    rw [projE ord]
    unfold K
    rw [←line]
    exact LinearMap.mem_range_self _ _
  have scale : componentProject pair ((w.map (M I)).prod (E I x)) =
      (w.map c).prod • componentProject pair (E I x) := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have db := digits b (by simp)
      rw [List.map_cons,List.prod_cons,Module.End.mul_apply,proj ord b db,
        ih (fun q ht => digits q (List.mem_cons_of_mem b ht)),
        hc b db _ (K.smul_mem _ mem),List.map_cons,List.prod_cons,mul_smul]
  have h := on_kernel ord same a ha za
    ((w.map (M I)).prod (E I x) - (w.map c).prod • E I x)
    (by rw [map_sub,map_smul,scale,sub_self])
  simp only [map_sub,map_smul,sub_eq_zero] at h
  exact h

end QPNTZero

open QPNTZero in
/-- For QPN with vanishing middle t, one of t and trit one detects
every input off the pair's difference line. The same intervening-word
scalar works for all letters whose middle diagonal vanishes. -/
theorem strict_finite_qpn_tZero_line (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (zt : leading I .t (mid 0) (mid 0) = 0) :
    let A := fun a => (leading I a).mulVecLin
    let Δ := A .t - A .f
    let d := (componentMinor I pair .t).mulVecLin - (componentMinor I pair .f).mulVecLin
    (∃ a : Sym, (a = .t ∨ a = .d1) ∧
      (Δ * A a * Δ).ker = (d.comp (componentProject pair)).ker ∧
      finrank ℝ (Δ * A a * Δ).range = 1) ∧
    ∃ c : Sym → ℝ, c .t = c .f ∧ c .d1 ≠ 0 ∧
      (c .f ≠ 0 → c .d0 = c .d1 ∧ c .d2 = c .d1) ∧
      (∀ b, IsDigit b → ∀ x ∈ d.ker, (componentMinor I pair b).mulVecLin x = c b • x) ∧
      ∀ a, IsDigit a → leading I a (mid 0) (mid 0) = 0 →
        ∀ w : List Sym, (∀ b ∈ w, IsDigit b) →
          Δ * A a * (w.map A).prod * Δ = (w.map c).prod • (Δ * A a * Δ) := by
  have unequal := strict_rightmost_pair_middle_unequal I hw h00 hs pair mid last ord o hc
  have zb := three_component_middle_unequal_zero I hw pair mid last ord unequal
  have ne : Q I pair .t ≠ Q I pair .f := fun eq =>
    no_strict_of_matching_qpn_middle_trit_zero I hw h00 pair mid last ord eq zb r hs
  obtain ⟨line,dim,inv⟩ := finite_component_difference_line I hw o pair hc ne finite
  have reg := nonmatching_finite_actual_pair_middle_invertible I hw h00 hs o pair hc ne finite
  have same := strict_three_component_last_singleton_matching I hw h00 hs pair mid last ord
  refine ⟨?_, scales ord same line dim inv (componentMinor_linearRadix I o pair hc hw)
    (twoState_minor_bijective_of_regular I o pair hc .d1 reg).1⟩
  obtain ⟨a,choice,test⟩ := observe ord hw h00 hs line dim inv zt zb
  let U := E I * M I a * E I
  let V := (D I pair).comp (componentProject pair)
  have ker : U.ker = V.ker := by
    ext x
    have h : componentProject pair (E I x) ∈ (D I pair).ker := by
      rw [projE ord,←line]
      exact LinearMap.mem_range_self _ _
    have eq := test _ h
    rw [projE ord] at eq
    exact eq
  have range : V.range = (D I pair).range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨componentProject pair v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨componentInclude pair v,by simp [V]⟩
  refine ⟨a,choice,ker,?_⟩
  have hu := U.finrank_range_add_finrank_ker
  have hv := V.finrank_range_add_finrank_ker
  rw [ker] at hu
  rw [range, line, dim] at hv
  change finrank ℝ U.range = 1
  omega

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_finite_qpn_tZero_line
