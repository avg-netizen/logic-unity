import LogicUnity.Lanes.AstraC4.SingletonPaddedExclusion
import LogicUnity.Lanes.AstraC4.SplitTernaryPlane

/-! Mixed products on a source complement with two singular binary digits. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section

/-- A regular endpoint identifies equal-rank binary images and makes the middle trit
surjective on their common image. -/
theorem regular_endpoint_images {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V}
    (rel : LinearRadix F T A B C) (ba : Function.Bijective A)
    (rank : finrank ℝ F.range = finrank ℝ T.range) :
    T.range = F.range ∧ F.range.map B = F.range := by
  have ap : F.range.map A = F.range := by
    rw [← LinearMap.range_comp, show A.comp F = F.comp A from rel.f0.symm,
      LinearMap.range_comp_of_range_eq_top F (LinearMap.range_eq_top.mpr ba.2)]
  have inc : T.range.map A ≤ F.range := by
    rw [← LinearMap.range_comp, show A.comp T = F.comp B from rel.f1.symm]
    exact LinearMap.range_comp_le_range _ _
  have same : T.range = F.range := by
    apply Submodule.eq_of_le_of_finrank_le _ rank.le
    intro x hx
    obtain ⟨y, hy, he⟩ := ap ▸ (inc (Submodule.mem_map_of_mem hx) : A x ∈ F.range)
    exact ba.1 he ▸ hy
  refine ⟨same, ?_⟩
  rw [← same, ← LinearMap.range_comp, show B.comp T = T.comp A from rel.t0.symm,
    LinearMap.range_comp_of_range_eq_top T (LinearMap.range_eq_top.mpr ba.2)]

/-- On a common binary plane filled by binary zero and ternary one, every word
with two binary differences vanishes. -/
theorem binary_plane_word_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V}
    (rel : LinearRadix F T A B C) (hd : finrank ℝ F.range = 2)
    (fp : F.range.map F = F.range) (tp : T.range = F.range) (bp : F.range.map B = F.range)
    (w : List Bool) (hw : 2 ≤ w.count true) (x : V) (hx : x ∈ F.range) :
    word F (T - F) w x = 0 := by
  let P := F.range
  have ti : P.map T ≤ P := LinearMap.map_le_range.trans tp.le
  have ai : P.map A ≤ P := by
    rw [show P = F.range from rfl, ← LinearMap.range_comp,
      show A.comp F = F.comp A from rel.f0.symm]
    exact LinearMap.range_comp_le_range _ _
  have ci : P.map C ≤ P := by
    rw [show P = F.range from rfl, ← LinearMap.range_comp,
      show C.comp F = T.comp B from rel.t1.symm]
    exact (LinearMap.range_comp_le_range _ _).trans tp.le
  have atp : (P.map T).map A = P := by
    rw [← Submodule.map_comp, show A.comp T = F.comp B from rel.f1.symm, Submodule.map_comp, bp, fp]
  have ap : P.map A = P := ai.antisymm (atp.ge.trans (Submodule.map_mono ti))
  have tt : P.map T = P := Submodule.eq_of_le_of_finrank_le ti
    ((congrArg (fun S : Submodule ℝ V => finrank ℝ S) atp).ge.trans (Submodule.finrank_map_le A (P.map T)))
  have unit {G : Module.End ℝ V} (h : P.map G = P) : IsUnit (ternaryRestrict P G h.le) :=
    ternaryRestrict_isUnit_of_disjoint P h.le (Submodule.disjoint_ker_of_finrank_le G (by rw [h]))
  have z := (rel.restrict P fp.le tt.le ap.le bp.le ci).two_differences_zero_dim_two hd
    (unit fp) (unit tt) (unit ap) w hw
  have eq := word_intertwines (ternaryRestrict P F fp.le)
    (ternaryRestrict P T tt.le - ternaryRestrict P F fp.le) F (T-F)
    P.subtype (fun _ => rfl) (fun _ => rfl) w ⟨x, hx⟩
  rw [z, LinearMap.zero_apply, map_zero] at eq
  exact eq.symm

/-- A strict source complement with singular binary zero cannot have a common
binary image plane on which ternary one acts surjectively. -/
theorem strict_source_not_full_middle_on_common_binary_image (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) :
    let D := threeStateDigit I s
    ¬ ((D .t).range = (D .f).range ∧ (D .f).range.map (D .d1) = (D .f).range) := by
  let D := threeStateDigit I s
  change ¬ ((D .t).range = (D .f).range ∧ (D .f).range.map (D .d1) = (D .f).range)
  rintro ⟨tp, bp⟩
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨_, rank, sq, _⟩ := strict_source_three_state_singular_f_split I hw h00 hs s o source hc hf
  have fp : (D .f).range.map (D .f) = (D .f).range := by
    apply Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range
    rw [← LinearMap.range_comp]
    exact (rank.trans sq.symm).le
  apply no_strict_of_source_binary_padded_bit_model I hw h00 _ r hs
  apply pad_bit_model_of_fixed_binary_zero I 6 2
  intro x w hwc
  apply source_word_zero_of_projected_word_zero I s source
    (sourceSingleton_binary_eq I s source h00 hw hs) _ 2 _ w (by omega)
  intro u hu
  rw [source_componentProject_digit I s source .f trivial]
  exact binary_plane_word_zero rel rank fp tp bp u hu _ (LinearMap.mem_range_self _ _)

/-- If binary zero is singular on the three-state complement of a strict
source singleton, then both ternary endpoint minors are singular there. -/
theorem strict_source_singular_f_ternary_endpoints_singular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) :
    (localDigit I o .d0).det = 0 ∧ (localDigit I o .d2).det = 0 := by
  let D := threeStateDigit I s
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have ht := strict_source_three_state_t_singular I hw h00 hs s o source hc
  have rf : finrank ℝ (D .f).range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .f trivial hf
  have rt : finrank ℝ (D .t).range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have forbid := strict_source_not_full_middle_on_common_binary_image I hw h00 hs s o source hc hf
  constructor
  · by_contra ha
    exact forbid (regular_endpoint_images rel (threeStateDigit_bijective I s o hc .d0 ha)
      (rf.trans rt.symm))
  · by_contra hC
    obtain ⟨eq, bp⟩ := regular_endpoint_images rel.reverse_digits
      (threeStateDigit_bijective I s o hc .d2 hC) (rt.trans rf.symm)
    exact forbid ⟨eq.symm, eq.symm ▸ bp⟩

private abbrev PlaneAmbient := Fin 3 → ℝ

private def paddedCoordinates : (PlaneAmbient × ℝ) ≃ₗ[ℝ] V4 :=
  LinearEquiv.ofFinrankEq _ _ (by simp [V4, finrank_prod])

private def padDigit (G : Module.End ℝ PlaneAmbient) : Block :=
  LinearMap.toMatrix' (paddedCoordinates.conj (G.prodMap LinearMap.id))

private theorem padDigit_mul (G H : Module.End ℝ PlaneAmbient) :
    padDigit G * padDigit H = padDigit (G * H) := by
  unfold padDigit
  rw [← LinearMap.toMatrix'_comp, ← LinearEquiv.conj_comp]
  rfl

private theorem padDigit_range (G : Module.End ℝ PlaneAmbient) :
    (padDigit G).mulVecLin.range = (G.range.prod ⊤).map paddedCoordinates.toLinearMap := by
  change (Matrix.toLin' (LinearMap.toMatrix' _)).range = _
  rw [Matrix.toLin'_toMatrix', LinearEquiv.conj_apply,
    LinearMap.range_comp_of_range_eq_top _ paddedCoordinates.symm.range,
    LinearMap.range_comp, LinearMap.range_prodMap, LinearMap.range_id]

private theorem padDigit_rank (G : Module.End ℝ PlaneAmbient) :
    (padDigit G).rank = finrank ℝ G.range + 1 := by
  have e : (G.range.prod (⊤ : Submodule ℝ ℝ)) ≃ₗ[ℝ] (G.range × ℝ) :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, x.val.2)
      invFun := fun x => ⟨(x.1, x.2), x.1.property, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [Matrix.rank, padDigit_range, LinearEquiv.finrank_map_eq, e.finrank_eq, finrank_prod,
    Module.finrank_self]

private theorem range_eq_of_padDigit_range_eq {G H : Module.End ℝ PlaneAmbient}
    (eq : (padDigit G).mulVecLin.range = (padDigit H).mulVecLin.range) : G.range = H.range := by
  rw [padDigit_range, padDigit_range] at eq
  have p := (Submodule.map_injective_of_injective paddedCoordinates.injective) eq
  ext x
  simpa using SetLike.ext_iff.mp p (x, (0 : ℝ))

private theorem full_mixed_images {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V}
    (rel : LinearRadix F T A B C) (rf : finrank ℝ F.range = 2)
    (rt : finrank ℝ T.range = 2) (rb : finrank ℝ B.range = 2)
    (fc : finrank ℝ (F * C).range = 2) (ta : finrank ℝ (T * A).range = 2) :
    T.range = F.range ∧ F.range.map B = F.range := by
  have left (G H : Module.End ℝ V) (rG : finrank ℝ G.range = 2)
      (rGH : finrank ℝ (G * H).range = 2) : (G * H).range = G.range :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) (rG.trans rGH.symm).le
  have bf : (B * F).range = F.range := rel.f2 ▸ left F C rf fc
  have br : B.range = F.range := (left B F rb (rel.f2 ▸ fc)).symm.trans bf
  have bt : (B * T).range = T.range := rel.t0 ▸ left T A rt ta
  have tr := bt.symm.trans ((left B T rb (rel.t0 ▸ ta)).trans br)
  exact ⟨tr, (LinearMap.range_comp F B).symm.trans bf⟩

/-- Rank balance on five singular three-state digits determines the four mixed ranks
when the binary-zero square has full image and the middle trit cannot fill a common plane. -/
theorem singular_component_mixed_ranks (D : Sym → Module.End ℝ (Fin 3 → ℝ))
    (rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2))
    (rf : finrank ℝ (D .f).range = 2) (rt : finrank ℝ (D .t).range = 2)
    (ra : finrank ℝ (D .d0).range = 2) (rb : finrank ℝ (D .d1).range = 2)
    (rc : finrank ℝ (D .d2).range = 2) (ff : finrank ℝ (D .f * D .f).range = 2)
    (forbid : ¬ ((D .t).range = (D .f).range ∧ (D .f).range.map (D .d1) = (D .f).range)) :
    (D .t).range = (D .f).range ∧ finrank ℝ (D .t * D .t).range = 2 ∧
      finrank ℝ (D .f * D .d1).range = 1 ∧ finrank ℝ (D .f * D .d2).range = 1 ∧
      finrank ℝ (D .t * D .d0).range = 1 ∧ finrank ℝ (D .t * D .d1).range = 1 := by
  let G := fun a => padDigit (D a)
  have padded : RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2) := by
    constructor <;> dsimp only [G] <;> rw [padDigit_mul, padDigit_mul] <;>
      first | rw [rel.f0] | rw [rel.f1] | rw [rel.f2] | rw [rel.t0] | rw [rel.t1] | rw [rel.t2]
  have rankG (a : Sym) (h : finrank ℝ (D a).range = 2) : (G a).rank = 3 := by
    rw [show G a = padDigit (D a) from rfl, padDigit_rank, h]
  have prod (a b : Sym) : (G a * G b).rank = finrank ℝ (D a * D b).range + 1 := by
    rw [show G a * G b = padDigit (D a * D b) from padDigit_mul .., padDigit_rank]
  have ff' : (G .f * G .f).rank = 3 := by rw [prod, ff]
  have eq := mixed_rank_balance padded (rankG _ rf) (rankG _ rt) (rankG _ ra) (rankG _ rb) (rankG _ rc) ff'
  have lo := AstraC3.product_rank_two (rankG _ rf) (rankG _ rc)
  have hi := Matrix.rank_mul_le_left (G .f) (G .d2)
  have drop : (G .f * G .d2).rank = 2 := by
    by_contra h
    rw [rankG _ rf] at hi
    have full : (G .f * G .d2).rank = 3 := by omega
    have other := eq.symm.trans full
    rw [prod] at full other
    exact forbid (full_mixed_images rel rf rt rb (Nat.succ.inj full) (Nat.succ.inj other))
  have drop' := eq.symm.trans drop
  obtain ⟨same, _, _, _, _, _, fb, tb, tt⟩ := radix_common_binary_image padded
    (rankG _ rf) (rankG _ rt) (rankG _ ra) (rankG _ rb) (rankG _ rc) ff' drop drop'
  rw [prod] at drop drop' fb tb tt
  exact ⟨range_eq_of_padDigit_range_eq same, Nat.succ.inj tt, Nat.succ.inj fb, Nat.succ.inj drop,
    Nat.succ.inj drop', Nat.succ.inj tb⟩

/-- On the three-state complement with singular binary zero, strictness forces
a common binary image plane, stable rank for binary one, and rank one for all
four mixed products. -/
theorem strict_source_singular_f_common_plane_and_mixed_ranks (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) :
    let D := threeStateDigit I s
    (D .t).range = (D .f).range ∧ finrank ℝ (D .t * D .t).range = 2 ∧
      finrank ℝ (D .f * D .d1).range = 1 ∧ finrank ℝ (D .f * D .d2).range = 1 ∧
      finrank ℝ (D .t * D .d0).range = 1 ∧ finrank ℝ (D .t * D .d1).range = 1 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨ha, hC⟩ := strict_source_singular_f_ternary_endpoints_singular I hw h00 hs s o source hc hf
  have ht := strict_source_three_state_t_singular I hw h00 hs s o source hc
  have rank (a : Sym) (hd : IsDigit a) (sing : (localDigit I o a).det = 0) :
      finrank ℝ (D a).range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc a hd sing
  obtain ⟨_, rf, ff, _⟩ := strict_source_three_state_singular_f_split I hw h00 hs s o source hc hf
  have rt := rank .t trivial ht
  have ra := rank .d0 trivial ha
  have rc := rank .d2 trivial hC
  have rb : finrank ℝ (D .d1).range = 2 :=
    strict_source_component_middle_rank_two I hw h00 hs s o source hc
  exact singular_component_mixed_ranks D rel rf rt ra rb rc ff
    (strict_source_not_full_middle_on_common_binary_image I hw h00 hs s o source hc hf)

private theorem rank_one_image_word_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V} (rel : LinearRadix F T A B C)
    (dim : finrank ℝ V = 2) (bf : Function.Bijective F) (bt : Function.Bijective T)
    (ra : finrank ℝ A.range = 1) (w : List Bool) (hw : 1 ≤ w.count true)
    (x : V) (hx : x ∈ A.range) : word F (T-F) w x = 0 := by
  have agree : ∀ x ∈ A.range, T x = F x := by
    by_cases eq : A.ker = A.range
    · exact (incident_plane_binary_descent rel bf bt ra eq).2
    · exact (split_rank_one_ternary_plane dim rel bf bt ra eq).2.1
  obtain ⟨_, _, fw, _⟩ := rel.common_image bf bt
  let f := ternaryRestrict A.range F fw.le
  have zero : word f 0 w = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨true,
    List.count_pos_iff.mp hw, rfl⟩)
  have eq := word_intertwines f 0 F (T-F) A.range.subtype (fun _ => rfl)
    (fun v => by change (0 : V) = T v - F v; rw [agree v v.property, sub_self]) w ⟨x, hx⟩
  rw [zero, LinearMap.zero_apply, map_zero] at eq
  exact eq.symm

/-- In the common binary plane, a trit on either side of a word containing
a difference annihilates it. -/
theorem common_binary_plane_trit_bounds (D : Sym → Module.End ℝ (Fin 3 → ℝ))
    (rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2))
    (dim : finrank ℝ (D .f).range = 2) (ff : finrank ℝ (D .f * D .f).range = 2)
    (same : (D .t).range = (D .f).range) (tt : finrank ℝ (D .t * D .t).range = 2)
    (fb : finrank ℝ (D .f * D .d1).range = 1)
    (c : Fin 3) (x : Fin 3 → ℝ) (hx : x ∈ (D .f).range)
    (w : List Bool) (hwc : 1 ≤ w.count true) :
    word (D .f) (D .t - D .f) w (D (tritSym c) x) = 0 ∧
      D (tritSym c) (word (D .f) (D .t - D .f) w x) = 0 := by
  let P := (D .f).range
  have fp : P.map (D .f) = P := by
    apply Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range
    rw [show P = (D .f).range from rfl, ← LinearMap.range_comp]
    exact (dim.trans ff.symm).le
  have tp : P.map (D .t) = P := by
    apply Submodule.eq_of_le_of_finrank_le (LinearMap.map_le_range.trans same.le)
    change finrank ℝ P ≤ finrank ℝ ((D .f).range.map (D .t))
    rw [← same, ← LinearMap.range_comp]
    exact (dim.trans tt.symm).le
  have ap : P.map (D .d0) ≤ P := by
    rw [show P = (D .f).range from rfl, ← LinearMap.range_comp,
      show (D .d0).comp (D .f) = (D .f).comp (D .d0) from rel.f0.symm]
    exact LinearMap.range_comp_le_range _ _
  have bp : P.map (D .d1) ≤ P := by
    rw [show P = (D .f).range from rfl, ← LinearMap.range_comp,
      show (D .d1).comp (D .f) = (D .f).comp (D .d2) from rel.f2.symm]
    exact LinearMap.range_comp_le_range _ _
  have cp : P.map (D .d2) ≤ P := by
    rw [show P = (D .f).range from rfl, ← LinearMap.range_comp,
      show (D .d2).comp (D .f) = (D .t).comp (D .d1) from rel.t1.symm]
    exact (LinearMap.range_comp_le_range _ _).trans same.le
  let f := ternaryRestrict P (D .f) fp.le
  let t := ternaryRestrict P (D .t) tp.le
  let a := ternaryRestrict P (D .d0) ap
  let b := ternaryRestrict P (D .d1) bp
  let d := ternaryRestrict P (D .d2) cp
  have plane : LinearRadix f t a b d := rel.restrict P fp.le tp.le ap bp cp
  have bij {G : Module.End ℝ PlaneAmbient} (h : P.map G = P) :
      Function.Bijective (ternaryRestrict P G h.le) := (Module.End.isUnit_iff _).mp
    (ternaryRestrict_isUnit_of_disjoint P h.le (Submodule.disjoint_ker_of_finrank_le G (by rw [h])))
  have ra : finrank ℝ a.range = 1 := by
    have e := (P.equivSubtypeMap a.range).finrank_eq
    rw [show a.range.map P.subtype = P.map (D .d0) from ternaryRestrict_range ..] at e
    change finrank ℝ a.range = finrank ℝ ((D .f).range.map (D .d0)) at e
    rw [← same, ← LinearMap.range_comp, show (D .d0).comp (D .t) = (D .f) * (D .d1) from rel.f1.symm] at e
    exact e.trans fb
  constructor
  · obtain ⟨br, cr, _, _⟩ := plane.common_image (bij fp) (bij tp)
    have kill (z : P) (hz : z ∈ a.range) : word (D .f) (D .t - D .f) w (z : PlaneAmbient) = 0 := by
      have zero := rank_one_image_word_zero plane dim (bij fp) (bij tp) ra w hwc z hz
      have eq := word_intertwines f (t-f) (D .f) (D .t-D .f) P.subtype
        (fun _ => rfl) (fun _ => rfl) w z
      rw [zero, map_zero] at eq
      exact eq.symm
    fin_cases c
    · exact kill (a ⟨x, hx⟩) (LinearMap.mem_range_self _ _)
    · exact kill (b ⟨x, hx⟩) (br ▸ LinearMap.mem_range_self _ _)
    · exact kill (d ⟨x, hx⟩) (cr ▸ LinearMap.mem_range_self _ _)
  · obtain ⟨_, kb, kc, kF, _, _⟩ := rank_one_ternary_plane_geometry dim plane (bij fp) (bij tp) ra
    have diff (v : P) : t v - f v ∈ a.ker := by
      by_cases eq : a.ker = a.range
      · rw [eq]
        exact (incident_plane_binary_descent plane (bij fp) (bij tp) ra eq).1 v
      · exact (split_rank_one_ternary_plane dim plane (bij fp) (bij tp) ra eq).2.2.2.2 v
    have inKer (v : P) : word f (t-f) w v ∈ a.ker := by
      induction w with
      | nil => simp at hwc
      | cons b u ih =>
        cases b
        · exact kF.le (Submodule.mem_map_of_mem (ih (by simpa using hwc)))
        · exact diff _
    have eq := word_intertwines f (t-f) (D .f) (D .t - D .f) P.subtype
      (fun _ => rfl) (fun _ => rfl) w ⟨x,hx⟩
    change P.subtype _ = word (D .f) (D .t - D .f) w x at eq
    rw [← eq]
    have k := inKer ⟨x,hx⟩
    have kb' : word f (t-f) w ⟨x,hx⟩ ∈ b.ker := kb.symm ▸ k
    have kc' : word f (t-f) w ⟨x,hx⟩ ∈ d.ker := kc.symm ▸ k
    fin_cases c
    · exact congrArg P.subtype (LinearMap.mem_ker.mp k)
    · exact congrArg P.subtype (LinearMap.mem_ker.mp kb')
    · exact congrArg P.subtype (LinearMap.mem_ker.mp kc')

private theorem singular_source_trit_on_binary_plane (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0)
    (c : Fin 3) (x : PlaneAmbient) (hx : x ∈ (threeStateDigit I s .f).range)
    (w : List Bool) (hwc : 1 ≤ w.count true) :
    let D := threeStateDigit I s
    word (D .f) (D .t - D .f) w (D (tritSym c) x) = 0 := by
  let D := threeStateDigit I s
  let P := (D .f).range
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨same, tt, fb, _, _, _⟩ := strict_source_singular_f_common_plane_and_mixed_ranks
    I hw h00 hs s o source hc hf
  obtain ⟨_, dim, ff, _⟩ := strict_source_three_state_singular_f_split I hw h00 hs s o source hc hf
  exact (common_binary_plane_trit_bounds D rel dim ff same tt fb c x hx w hwc).1

/-- A fixed trit followed by either binary digit gives a two-difference bound
on leading columns of the four-state source. -/
theorem strict_source_singular_f_trit_binary_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (b : Bool) (c : Fin 3)
    (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (tritSym c)).mulVecLin ((leading I (if b then .t else .f)).mulVecLin x)) = 0 := by
  apply source_word_zero_of_projected_word_zero I s source (sourceSingleton_binary_eq I s source h00 hw hs)
    _ 1 _ w hwc
  intro u hu
  rw [source_componentProject_digit I s source (tritSym c) (by fin_cases c <;> trivial),
    source_componentProject_digit I s source _ (by cases b <;> trivial)]
  apply singular_source_trit_on_binary_plane I hw h00 hs s o source hc hf c _ _ u hu
  cases b
  · exact LinearMap.mem_range_self _ _
  · exact (strict_source_singular_f_common_plane_and_mixed_ranks I hw h00 hs s o source hc hf).1 ▸
      LinearMap.mem_range_self _ _

/-- A fixed binary digit followed by any trit gives the same two-difference
bound. The radix exchange is used only on the projected component. -/
theorem strict_source_singular_f_binary_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (b : Bool) (c : Fin 3)
    (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (if b then .t else .f)).mulVecLin ((leading I (tritSym c)).mulVecLin x)) = 0 := by
  apply source_word_zero_of_projected_word_zero I s source (sourceSingleton_binary_eq I s source h00 hw hs)
    _ 1 _ w hwc
  intro u hu
  rw [source_componentProject_digit I s source _ (by cases b <;> trivial),
    source_componentProject_digit I s source _ (by fin_cases c <;> trivial)]
  let D := threeStateDigit I s
  let y := componentProject (threeStateEmbedding s) x
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have same := (strict_source_singular_f_common_plane_and_mixed_ranks I hw h00 hs s o source hc hf).1
  have hfY : D .f y ∈ (D .f).range := LinearMap.mem_range_self _ _
  have htY : D .t y ∈ (D .f).range := same ▸ LinearMap.mem_range_self _ _
  have onPad := singular_source_trit_on_binary_plane I hw h00 hs s o source hc hf
  change word (D .f) (D .t - D .f) u (D (if b then .t else .f) (D (tritSym c) y)) = 0
  cases b <;> fin_cases c
  · exact (congrArg (word (D .f) (D .t - D .f) u) (LinearMap.congr_fun rel.f0 y)).trans
      (onPad 0 _ hfY u hu)
  · exact (congrArg (word (D .f) (D .t - D .f) u) (LinearMap.congr_fun rel.f1 y)).trans
      (onPad 0 _ htY u hu)
  · exact (congrArg (word (D .f) (D .t - D .f) u) (LinearMap.congr_fun rel.f2 y)).trans
      (onPad 1 _ hfY u hu)
  · exact (congrArg (word (D .f) (D .t - D .f) u) (LinearMap.congr_fun rel.t0 y)).trans
      (onPad 1 _ htY u hu)
  · exact (congrArg (word (D .f) (D .t - D .f) u) (LinearMap.congr_fun rel.t1 y)).trans
      (onPad 2 _ hfY u hu)
  · exact (congrArg (word (D .f) (D .t - D .f) u) (LinearMap.congr_fun rel.t2 y)).trans
      (onPad 2 _ htY u hu)

end
end LogicUnity.Lanes.AstraC4
