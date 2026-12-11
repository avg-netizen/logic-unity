import LogicUnity.Lanes.AstraA6.BOMinimalMixedEmptyChart

/-! Apply whole-tape ranking to the actual first positive width
branch, before any of its earlier mixed or stem exits. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

private theorem exits_nonempty (w : ℕ) (c : WindowChoices w) :
    activeExitWidths w c≠[] := by
  intro h
  cases w with
  | zero=>
    have L := congrArg List.length h
    simp only [activeExitWidths,List.length_replicate,List.length_nil] at L
    have H : 2≤(2:ℕ)^(c+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^c := by positivity
      omega
    omega
  | succ w=>
    have L := congrArg List.length h
    simp only [activeExitWidths,List.length_append,List.length_replicate,List.length_nil] at L
    have H : 2≤(2:ℕ)^(c.1+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^c.1 := by positivity
      omega
    omega

private theorem WidthStep.empty_chart {d n : ℕ} {X Y : WidthState d n}
    (p : WidthStep X Y) (empty : Y.2=[]) :
    ∃ C : WidthAnchorRun d n, C.tail=[] ∧ Y.1=C.anchorSite := by
  cases p with
  | zero s u m=>
    change u=[] at empty
    subst u
    have H : 2≤(2:ℕ)^(m+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^m := by positivity
      omega
    obtain ⟨z,e⟩ := s.after_succ_final_five [] (2^(m+1)-2)
    rw [show 2^(m+1)-2+1=2^(m+1)-1 by omega] at e
    exact ⟨WidthAnchorRun.emptyChart z,rfl,e.trans (WidthAnchorRun.emptyChart_anchorSite z).symm⟩
  | six s u w m c=>
    change u++activeExitWidths w c=[] at empty
    exact False.elim (exits_nonempty w c (List.append_eq_nil_iff.mp empty).2)

private theorem WidthPath.empty_chart {d n : ℕ} {X Y : WidthState d n}
    (p : WidthPath X Y) (empty : Y.2=[])
    (init : X.2=[]→∃ C : WidthAnchorRun d n, C.tail=[] ∧ X.1=C.anchorSite) :
    ∃ C : WidthAnchorRun d n, C.tail=[] ∧ Y.1=C.anchorSite := by
  cases p with
  | refl=>exact init empty
  | tail _ e=>exact e.empty_chart empty

theorem firstLimitNormalizedEscapeChild_minimal_whole_archive
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        ∃ C : WidthAnchorRun d n, C.tail=[] ∧ Y.1=C.anchorSite ∧
          ∀ r, (∃ a, HasRankRaw (Y.1.pairLinkCut r) a) ↔
            ∀ w k, (Y.1.walkPairWord w).olderStemCut k∈Y.1.pairLinkReturns r →
              ∀ Z, (MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩).Reach Z → Z.Empty →
                ∀ p : ℕ, ∃ a, HasRankRaw ((Z.base.after (2^(p+1))).site.pattern []) a := by
  obtain ⟨d,X,e,H⟩ := firstLimitNormalizedEscapeChild_width_site_with_provenance n m c (j+1)
  obtain ⟨B,u,shape⟩ := H (by omega)
  refine ⟨d,X,e,B,fun Y path empty=>?_⟩
  have init (h : X.2=[]) : ∃ C : WidthAnchorRun d n, C.tail=[] ∧ X.1=C.anchorSite := by
    refine ⟨WidthAnchorRun.emptyChart u,rfl,?_⟩
    rw [h] at shape
    exact shape.trans (WidthAnchorRun.emptyChart_anchorSite u).symm
  obtain ⟨C,ce,h⟩ := path.empty_chart empty init
  refine ⟨C,ce,h,fun r=>?_⟩
  rw [h]
  exact C.emptyChart_pairLink_rank_iff ce r

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_whole_archive
