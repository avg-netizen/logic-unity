import LogicUnity.CrossRepo.ReflectionLimitTailShift

/-! Source barriers for arbitrary caps at or beyond the first infinite-scale
cutoff. These do not assume any classification above that cutoff. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitSource

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales AllFiniteScales
abbrev O := Ordinal.{0}

theorem exists_scale_transfer {e c : O} {high : Bool} (g : Map Fact e c high) (k : ℕ) :
    (∃ z < c, AtScale k z) ↔ ∃ z < e, AtScale k z := by
  let φ : language.Sentence := (scaleTest k).ex
  have realize {b : O} :
      @Sentence.Realize language (Point b) (structureOf (view Fact b high)) φ ↔
      ∃ z < b, AtScale k z := by
    letI := structureOf (view Fact b high)
    unfold φ Sentence.Realize Formula.Realize
    rw [BoundedFormula.realize_ex]
    have elt (z : Point b) :
        (scaleTest k).Realize default (Fin.snoc default z) ↔
          Holds (scaleTest k) Empty.elim z := by
      unfold Holds
      have eqv : (default : Empty → Point b) = Empty.elim := by
        funext x; exact x.elim
      rw [eqv]
      have eqi : Fin.snoc (Fin.elim0 : Fin 0 → Point b) z = fun _ => z := by
        funext i; fin_cases i; rfl
      have eq0 : (default : Fin 0 → Point b) = Fin.elim0 := by
        funext i; exact Fin.elim0 i
      rw [eq0,eqi]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z.val,(scale_view z.prop high k).mp ((elt z).mp hz)⟩
    · rintro ⟨z,zb,hz⟩
      exact ⟨⟨z,zb.le⟩,(elt ⟨z,zb.le⟩).mpr ((scale_view zb.le high k).mpr ⟨zb,hz⟩)⟩
  exact realize.symm.trans ((@ElementaryEmbedding.map_sentence language (Point e) (Point c)
    (structureOf (view Fact e high)) (structureOf (view Fact c high)) g φ).symm.trans realize)

/-- No elementary cap map from strictly before the first infinite-scale cutoff
can reach it or pass it, on either mask. Only one finite test is needed
against any specified short source. -/
theorem source_at_least_limit {e c : O} {high : Bool} (lc : limit ≤ c)
    (g : Map Fact e c high) : limit ≤ e := by
  by_contra! el
  rcases eq_or_ne e 0 with rfl|en
  · obtain ⟨z,_,zl,hz⟩ := all_cofinal_at_limit 0 0 (opow_pos _ WaveGeometry.rho_pos)
    obtain ⟨y,y0,_⟩ := (exists_scale_transfer g 0).mp ⟨z,zl.trans_le lc,hz⟩
    exact not_lt_zero y0
  · obtain ⟨k,gap⟩ := earlier_misses_scale e (pos_iff_ne_zero.mpr en) el
    obtain ⟨z,_,zl,hz⟩ := all_cofinal_at_limit k 0 (opow_pos _ WaveGeometry.rho_pos)
    obtain ⟨y,ye,hy⟩ := (exists_scale_transfer g k).mp ⟨z,zl.trans_le lc,hz⟩
    exact gap y ye hy

/-- If one finite roof derivative is not cofinal at the target cap,
then even the first infinite-scale cutoff itself cannot be the source. -/
theorem source_strictly_beyond_limit {e c : O} {high : Bool} (lc : limit ≤ c)
    (g : Map Fact e c high) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    {k : ℕ} (gap : ¬ cofinal (AtScale k) c) : limit < e := by
  refine lt_of_le_of_ne (source_at_least_limit lc g) ?_
  intro eq
  subst e
  exact gap ((scale_cofinality_at_caps g cap k).mpr (all_cofinal_at_limit k))


/-- Increasing maps between ordinal initial segments never move a point left. -/
theorem point_le_image {e c : O} {high : Bool} (g : Map Fact e c high) (x : Point e) :
    x.val ≤ (g.fn x).val := by
  have extens (z : O) : ∀ hz : z ≤ e, z ≤ (g.fn ⟨z,hz⟩).val := by
    induction z using (wellFounded_lt (α:=O)).induction with
    | h z ih =>
      intro ze
      by_contra! bad
      let y := (g.fn ⟨z,ze⟩).val
      have ye : y ≤ e := bad.le.trans ze
      have lt := (Clipping.map_lt g ⟨y,ye⟩ ⟨z,ze⟩).2 bad
      exact (not_lt_of_ge (ih y bad ye)) lt
  exact extens x.val x.prop

/-- If one finite derivative has no new marker between the cutoff and the
target cap, the visible cofinality of that derivative pins the cutoff.
This applies to both masks and to maps not known to be terminal. -/
theorem fixes_limit_of_gap {e c : O} {high : Bool} (lc : limit ≤ c)
    (g : Map Fact e c high) {k : ℕ}
    (gap : ∀ z < c, limit ≤ z → ¬ AtScale k z) :
    (g.fn ⟨limit,source_at_least_limit lc g⟩).val=limit := by
  let x : Point e := ⟨limit,source_at_least_limit lc g⟩
  have ec := map_test g
    (cofinalBelow Symbol.lt (scaleTest k)) x
  have fc : cofinal (AtScale k) (g.fn x).val := (cofinal_scale_view (g.fn x).prop high k).mp
    (ec.mpr ((cofinal_scale_view x.prop high k).mpr (all_cofinal_at_limit k)))
  apply le_antisymm _ (point_le_image g x)
  by_contra! bigger
  obtain ⟨z,zl,zc,zs⟩ := fc limit bigger
  exact gap z (zc.trans_le (g.fn x).prop) zl.le zs

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitSource

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitSource.source_at_least_limit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitSource.source_strictly_beyond_limit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitSource.fixes_limit_of_gap
