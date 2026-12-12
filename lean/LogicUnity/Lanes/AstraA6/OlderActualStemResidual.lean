import LogicUnity.Lanes.AstraA6.OlderActualStemArchive
import LogicUnity.Lanes.AstraA6.OlderStemArchiveReach

/-! On the minimal BO branch there is an exact finite-word
description of the entire final pure-stem phase. It reduces its
rank problem to the earlier unstacked mixed bases and does not
assert that those base cuts already have ranks. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem StemArchiveState.empty_pattern {d n : ℕ} (X : StemArchiveState d n)
    (h : X.Empty) : X.pattern=X.base.anchorSite.olderStemCut 0 := by
  obtain ⟨w,k⟩ := h
  have eq : X.base.appendStemArchive []=X.base := by
    apply WidthAnchorRun.same_site_tail (A:=X.base.appendStemArchive []) (B:=X.base) rfl
    simp [WidthAnchorRun.appendStemArchive,stemArchiveRows]
  rw [StemArchiveState.pattern,w,k,eq]

theorem StemArchiveState.ranked_iff_base_cuts {d n : ℕ} (X : StemArchiveState d n)
    (pos : X.Positive) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty →
      ∃ a, HasRankRaw (Y.base.anchorSite.olderStemCut 0) a := by
  rw [X.ranked_iff_reachable_empty pos]
  constructor <;> intro H Y reach empty
  · simpa only [StemArchiveState.Ranked,Y.empty_pattern empty] using H Y reach empty
  · simpa only [StemArchiveState.Ranked,Y.empty_pattern empty] using H Y reach empty

def EscapeSite.EarlierBareStemResiduals {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Prop :=
  ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
    ∀ y∈(s.walkPairWord w).olderStemLeaves k,
      ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
        ∀ z, MixedBareReach v w z →
          ∃ X : StemArchiveState d n, X.index.stored≠[] ∧ X.Positive ∧
            z.olderStemCut 0=X.pattern ∧
            ((∃ a, HasRankRaw (z.olderStemCut 0) a) ↔
              ∀ Y, X.Reach Y → Y.Empty → ∃ a, HasRankRaw (Y.base.anchorSite.olderStemCut 0) a)

theorem EscapeSite.earlierBare_stem_residuals {d n : ℕ} (s : EscapeSite d n)
    (r : ℕ) (H : s.EarlierBareStemArchives r) : s.EarlierBareStemResiduals r := by
  intro w k mem y hy v bv eq z reach
  obtain ⟨C,ws,ne,pos,e⟩ := H w k mem y hy v bv eq z reach
  let X : StemArchiveState d n := ⟨C,⟨ws,0⟩⟩
  have pat : z.olderStemCut 0=X.pattern := by rw [e]; rfl
  refine ⟨X,ne,pos,pat,?_⟩
  rw [pat]
  exact X.ranked_iff_base_cuts pos

theorem firstLimitNormalizedEscapeChild_minimal_stem_residuals
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧ ∀ r, Y.1.EarlierBareStemResiduals r := by
  obtain ⟨d,X,eq,b,H⟩ := firstLimitNormalizedEscapeChild_minimal_stem_archives n m c j
  refine ⟨d,X,eq,b,fun Y path empty=>?_⟩
  obtain ⟨same,all⟩ := H Y path empty
  exact ⟨same,fun r=>Y.1.earlierBare_stem_residuals r (all r)⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_stem_residuals
