import LogicUnity.Lanes.AstraC4.ThreeStateComponentGeometry
import LogicUnity.Lanes.AstraC4.TernaryPlaneAction

/-! The binary-zero image and kernel on a three-state source complement. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

noncomputable section

private theorem rank_under_projection (s : Fin 4) (g : Module.End ℝ (Fin 4 → ℝ))
    (f : Module.End ℝ (Fin 3 → ℝ)) (h : ∀ x,
      componentProject (threeStateEmbedding s) (g x) = f (componentProject (threeStateEmbedding s) x)) :
    Module.finrank ℝ g.range ≤ Module.finrank ℝ f.range + 1 := by
  let J := componentProject (threeStateEmbedding s)
  have onto : Function.Surjective J := fun y =>
    ⟨_, componentProject_include (threeStateEmbedding s) y⟩
  have dim := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at dim
  let U := g.range
  let q := J.domRestrict U
  have kerDim := (U.equivSubtypeMap q.ker).finrank_eq
  have kerMap : q.ker.map U.subtype = U ⊓ J.ker := by
    rw [show q.ker = J.ker.comap U.subtype from LinearMap.ker_domRestrict ..,
      Submodule.map_comap_subtype]
  rw [kerMap] at kerDim
  have kerLe := Submodule.finrank_mono (inf_le_right : U ⊓ J.ker ≤ J.ker)
  have rangeLe : q.range ≤ f.range := by
    rintro _ ⟨⟨y, x, rfl⟩, rfl⟩
    exact ⟨_, (h x).symm⟩
  have rangeDim := Submodule.finrank_mono rangeLe
  have total := q.finrank_range_add_finrank_ker
  change Module.finrank ℝ U ≤ _
  omega

/-- A singular binary zero on the source complement has rank two and its square
has the same rank. Its kernel line is complementary to its image plane. -/
theorem strict_source_three_state_singular_f_split (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) :
    let F := threeStateDigit I s .f
    0 < leading I .f s s ∧ Module.finrank ℝ F.range = 2 ∧
      Module.finrank ℝ (F * F).range = 2 ∧ IsCompl F.range F.ker := by
  let F := threeStateDigit I s .f
  let G := (leading I .f).mulVecLin
  have positive : 0 < leading I .f s s := lt_of_le_of_ne (I.nonneg .f s.castSucc s.castSucc)
    (fun h => source_local_f_det_ne_zero_of_zero I s o source hc h00 hw hs h.symm hf)
  have square := strict_square_f_rank I hw h00 hs
  rw [pow_two, Matrix.rank, Matrix.mulVecLin_mul] at square
  have project := source_componentProject_digit I s source .f trivial
  have bound := rank_under_projection s (G * G) (F * F) (fun x => by
    change componentProject _ (G (G x)) = F (F (componentProject _ x))
    rw [show componentProject _ (G (G x)) = F (componentProject _ (G x)) from project (G x),
      show componentProject _ (G x) = F (componentProject _ x) from project x])
  change 3 ≤ Module.finrank ℝ (G * G).range at square
  have le : (F * F).range ≤ F.range := LinearMap.range_comp_le_range _ _
  have mono := Submodule.finrank_mono le
  have singular := (local_det_minor I s o hc .f).symm.trans hf
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  have nonzero : F.ker ≠ ⊥ := by
    intro he
    have hmem : v ∈ F.ker := hz
    exact hv ((Submodule.mem_bot ℝ).mp (he ▸ hmem))
  have dimKer := Submodule.one_le_finrank_iff.mpr nonzero
  have total := F.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at total
  have rank : Module.finrank ℝ F.range = 2 := by omega
  have sq : Module.finrank ℝ (F * F).range = 2 := by omega
  refine ⟨positive, rank, sq, (Submodule.isCompl_iff_disjoint _ _
    F.finrank_range_add_finrank_ker.symm.le).mpr ?_⟩
  apply Submodule.disjoint_ker_of_finrank_le
  rw [← LinearMap.range_comp]
  exact rank.le.trans sq.ge

/-- With regular binary one, the first two ternary digits have the same image
and kernel as binary zero. Binary one preserves both summands bijectively.
Ternary two maps the plane onto itself and preserves the line. -/
theorem strict_source_three_state_singular_f_regular_t (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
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
  obtain ⟨_, rf, _, split⟩ := strict_source_three_state_singular_f_split I hw h00 hs s o source hc hf
  change Module.finrank ℝ F.range = 2 at rf
  change IsCompl F.range F.ker at split
  have rb : Module.finrank ℝ B.range = 2 :=
    strict_source_component_middle_rank_two I hw h00 hs s o source hc
  have ta : A.range.map T = B.range := by
    rw [← LinearMap.range_comp, show T.comp A = B.comp T from rel.t0,
      LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr bt.2)]
  have ra := (Submodule.equivMapOfInjective T bt.1 A.range).finrank_eq
  rw [ta, rb] at ra
  have ar : A.range = F.range := by
    apply Submodule.eq_of_le_of_finrank_le _ (rf.trans ra.symm).le
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := bt.2 x
    exact ⟨B y, LinearMap.congr_fun rel.f1 y⟩
  have ak : F.ker ≤ A.ker := by
    intro x hx
    apply Submodule.disjoint_def.mp split.disjoint (A x) (ar ▸ LinearMap.mem_range_self A x)
    change F (A x) = 0
    rw [show F (A x) = A (F x) from LinearMap.congr_fun rel.f0 x,
      show F x = 0 from hx, map_zero]
  have bk : F.ker ≤ B.ker := by
    intro x hx
    apply bt.1
    change T (B x) = T 0
    rw [show T (B x) = C (F x) from LinearMap.congr_fun rel.t1 x,
      show F x = 0 from hx, map_zero, map_zero]
  have br : B.range = F.range := by
    apply Submodule.eq_of_le_of_finrank_le _ (rf.trans rb.symm).le
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, ⟨y, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ F.range ⊔ F.ker by rw [split.sup_eq_top]; trivial)
    rw [map_add, show B k = 0 from bk hk, add_zero]
    exact ⟨C y, LinearMap.congr_fun rel.f2 y⟩
  have kernel {M : Module.End ℝ (Fin 3 → ℝ)} (inc : F.ker ≤ M.ker)
      (same : M.range = F.range) : M.ker = F.ker := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le inc
    have a := M.finrank_range_add_finrank_ker
    rw [same] at a
    have b := F.finrank_range_add_finrank_ker
    omega
  have tp : F.range.map T = F.range := by simpa only [ar, br] using ta
  have tk : F.ker.map T = F.ker := by
    apply Submodule.eq_of_le_of_finrank_le _ (Submodule.equivMapOfInjective T bt.1 F.ker).finrank_eq.le
    rintro _ ⟨x, hx, rfl⟩
    rw [← kernel ak ar]
    change A (T x) = 0
    rw [← show F (B x) = A (T x) from LinearMap.congr_fun rel.f1 x,
      show B x = 0 from bk hx, map_zero]
  refine ⟨ar, br, kernel ak ar, kernel bk br, tp, tk, ?_, ?_⟩
  · change F.range.map C = F.range
    rw [← LinearMap.range_comp, show C.comp F = T.comp B from rel.t1.symm,
      LinearMap.range_comp, br, tp]
  · rintro _ ⟨x, hx, rfl⟩
    change F (C x) = 0
    rw [show F (C x) = B (F x) from LinearMap.congr_fun rel.f2 x,
      show F x = 0 from hx, map_zero]

/-- On the singular-zero, regular-one component, two differences together with
any occurrence of binary zero annihilate the entire three-state action. -/
theorem strict_source_three_state_mixed_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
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
  obtain ⟨_, rank, _, split⟩ := strict_source_three_state_singular_f_split I hw h00 hs s o source hc hf
  obtain ⟨ar, br, ak, _, tp, tk, cp, _⟩ :=
    strict_source_three_state_singular_f_regular_t I hw h00 hs s o source hc hf ht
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

end
end LogicUnity.Lanes.AstraC4
