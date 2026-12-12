import LogicUnity.Lanes.AstraA6.OlderStemArchiveRank

/-! The exact pure-stem return graph. The empty-word residuals here
are the actual reachable ones, not every rebase in the larger
invariant used to justify the roll. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

structure StemArchiveState (d n : ℕ) where
  base : WidthAnchorRun d n
  index : StemArchiveIndex

namespace StemArchiveState
variable {d n : ℕ}

def pattern (X : StemArchiveState d n) : Pat :=
  (X.base.appendStemArchive X.index.stored).anchorSite.olderStemCut X.index.live

def Positive (X : StemArchiveState d n) : Prop :=
  ∀ r∈X.index.stored, 0<r

def Empty (X : StemArchiveState d n) : Prop :=
  X.index.stored=[] ∧ X.index.live=0

def Ranked (X : StemArchiveState d n) : Prop :=
  ∃ a, HasRankRaw X.pattern a

/-- A return follows one positive raw copy and its exact finite
normalization. The measure witness also keeps track of the label,
rather than trying to recover it from the row count. -/
structure Edge (X : StemArchiveState d n) (m : ℕ) (Y : StemArchiveState d n) : Prop where
  below : Y.index.Below X.index
  orbit : X.base.StemBaseOrbit Y.base
  positive : Y.Positive
  exactMove : ∃ fuel, (E X.pattern (m+1)).bind (moves fuel)=some Y.pattern

abbrev Reach (X Y : StemArchiveState d n) : Prop :=
  Relation.ReflTransGen (fun P Q => ∃ m, Edge P m Q) X Y

theorem pattern_case (X : StemArchiveState d n) : Raw.case X.pattern=.limit :=
  (X.base.appendStemArchive X.index.stored).anchorSite.olderStemCut_case X.index.live

theorem Edge.ranked {X Y : StemArchiveState d n} {m : ℕ} (h : Edge X m Y) (r : X.Ranked) :
    Y.Ranked := by
  obtain ⟨a,rank⟩ := r
  obtain ⟨fuel,e⟩ := h.exactMove
  obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b,_,pb⟩ := below_E m X.pattern_case cp rank
  exact ⟨b,(moves_rank_iff mv).mp pb⟩

theorem edge_exists {X : StemArchiveState d n} (pos : X.Positive) (live : ¬X.Empty) (m : ℕ) :
    ∃ Y, Edge X m Y := by
  rcases X with ⟨B,⟨w,k⟩⟩
  cases k with
  | zero=>
    obtain ⟨u,r,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left (fun h=>live ⟨h,rfl⟩)
    have rp := pos r (by simp)
    obtain ⟨j,rfl⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
    obtain ⟨D,orbit,mv⟩ := B.stemArchive_pop_normalizes u j m
    exact ⟨⟨D,⟨u,j⟩⟩,.mk (.pop u j) orbit
      (fun i hi=>pos i (List.mem_append_left _ hi)) ⟨2^(m+1)+n,mv⟩⟩
  | succ k=>
    let q := (2:ℕ)^(m+1)-1
    let z := w++List.replicate q (k+1)
    have pp : ∀ r∈z,0<r := by
      intro r h
      rcases List.mem_append.mp h with old|new
      · exact pos r old
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp new
        exact Nat.succ_pos k
    have mv := (B.appendStemArchive w).stemArchive_push_normalizes k m
    change (E ((B.appendStemArchive w).anchorSite.olderStemCut (k+1)) (m+1)).bind (moves n)=
      some (((B.appendStemArchive w).appendStemArchive (List.replicate q (k+1))).anchorSite.olderStemCut k) at mv
    rw [B.appendStemArchive_append] at mv
    exact ⟨⟨B,⟨z,k⟩⟩,.mk (.push w k q) .refl pp ⟨n,mv⟩⟩

theorem ranked_of_edges {X : StemArchiveState d n}
    (h : ∀ m, ∃ Y, Edge X m Y ∧ Y.Ranked) : X.Ranked := by
  classical
  have H (m : ℕ) : ∃ e a, E X.pattern (m+1)=some e ∧ HasRankRaw e a := by
    obtain ⟨Y,edge,a,rank⟩ := h m
    obtain ⟨fuel,e⟩ := edge.exactMove
    obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨p,a,cp,(moves_rank_iff mv).mpr rank⟩
  choose e a K using H
  exact ⟨_,HasRankRaw.lim a e X.pattern_case (fun m=>(K m).1) (fun m=>(K m).2)⟩

/-- The remaining rank obligation is precisely the collection of
unstacked base cuts reachable from the given chart. -/
theorem ranked_iff_reachable_empty (X : StemArchiveState d n) (pos : X.Positive) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty → Y.Ranked := by
  constructor
  · intro rank Y h
    suffices H : Y.Ranked from fun _=>H
    induction h with
    | refl=>exact rank
    | tail _ step ih=>
      obtain ⟨_,edge⟩ := step
      exact edge.ranked ih
  · have proof (a : StemArchiveIndex) : ∀ X : StemArchiveState d n, X.index=a →
        X.Positive → (∀ Y, X.Reach Y → Y.Empty → Y.Ranked) → X.Ranked := by
      induction a using StemArchiveIndex.below_wf.induction with
      | h a ih=>
        intro X ax pos H
        by_cases empty : X.Empty
        · exact H X .refl empty
        · apply ranked_of_edges
          intro m
          obtain ⟨Y,e⟩ := edge_exists pos empty m
          refine ⟨Y,e,ih Y.index (ax ▸ e.below) Y rfl e.positive ?_⟩
          intro Z yz hz
          exact H Z ((Relation.ReflTransGen.single ⟨m,e⟩).trans yz) hz
    exact proof X.index X rfl pos

end StemArchiveState
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.StemArchiveState.ranked_iff_reachable_empty
