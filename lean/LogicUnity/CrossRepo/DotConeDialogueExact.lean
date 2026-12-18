import LogicUnity.CrossRepo.DotConeDialoguePort

/-! The height-bearing two-class dialogues, now relating scoped terms and
replaying scoped moves (not merely identifying the rank of one tape). -/
namespace LogicUnity.CrossRepo.DotConeDialogue
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open O10Gain2
open DotConeForest (Term Items Roots Cap Forest Body)

inductive Presents : Items → S → Prop
  | nil : Presents .nil .z
  | leaf {i x} : Presents i x → Presents (.node i .nil) (.s x)
  | move {i j x} : Term.Move [] none i j → Presents j x → Presents i x
  | lim {i f} {v : ℕ → S} : Term.Lim i f → (∀ n, Presents (f n) (v n)) → Presents i (.lim v)

theorem presents {i x} (h : O10Gain2.Presents i x) : Presents (embed i) x := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | move m _ ih => exact .move (embed_move m) ih
  | lim m _ ih => exact .lim (embed_lim m) ih

abbrev scopedFrame (i : Items) : List Cap := [⟨none,i⟩]

/-- An owned evaluation in the embedded fragment. The requests implement actual
scoped moves, and the input is an entire presented first-class tree. The first
argument's selected scope is the current old-grammar image, not all forests. -/
inductive Own : Items → D → Prop
  | nil : Own .nil .z
  | leaf {k v} : Own k v → Own (.node k .nil) (.s v)
  | lim {k f} {v : ℕ → D} : Term.Lim k f → (∀ n, Own (f n) (v n)) → Own k (.lim v)
  | ask {k} {f : S → D} {j : DeepRequests.Items → Items} :
      (∀ i, Term.Move (scopedFrame (embed i)) (some 0) k (j i)) →
      (∀ {i x}, O10Gain2.Presents i x → Own (j i) (f x)) → Own k (.ask f)
  | mv {k j v} : (∀ i : DeepRequests.Items, Term.Move (scopedFrame (embed i)) (some 0) k j) →
      Own j v → Own k v

theorem own {k v} (h : O10Gain2.Own k v) : Own (embed k) v := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim m _ ih => exact .lim (embed_lim m) ih
  | @ask k f j m _ ih =>
    exact .ask (j := embed ∘ j) (fun i => embed_move (m i)) ih
  | mv m _ ih => exact .mv (fun i => embed_move (m i)) ih

theorem inner_own : Own (embed DeepRequests.Checks.K') O15Gain2.inner :=
  own O15Gain2.innerOwn

abbrev wrap (i : Items) : Roots := .node .nil (.node .nil i)

def block : Roots := wrap
  (.unit .nil (.mark .kf (.copy .nil (.unit .nil (.mark .nil (.copy .nil (.node .nil .nil)))))))

theorem block_opening : moves 7 (DotConeForest.compactRoot 2).rows=some block.rows := by
  rw [DotConeForest.compactRoot_rows]
  change moves 7 (BOGainLimit.compact 2)=some (embed DeepRequests.Block.blockRoot).rows
  rw [embed_rows,DeepRequests.Block.blockRoot_rows]
  exact ParamChildBlock.opening

theorem block_scoped : block.Ok DotConeForest.Top 0 := by
  change (embed DeepRequests.Block.blockRoot).Ok DotConeForest.Top 0
  exact (embed_ok _ _ _).2 DeepRequests.Block.blockRoot_ok

theorem block_exact : HasRankRaw block.rows
    (O9Gain2.mass (ht (O12Gain2.run O15Gain2.inner .z))) := by
  rw [← O15Gain2.blockExact]
  change HasRankRaw (embed DeepRequests.Block.blockRoot).rows (BOCutSeries.gain 2)
  rw [embed_rows]
  exact DeepRequests.Block.blockRoot_rank

theorem block_all_limits (m : ℕ) :
    E block.rows m=some (embed (DeepRequests.Block.child m)).rows := by
  have bl := embed_lim DeepRequests.Block.block_lim
  change Term.Lim block (fun n => embed (DeepRequests.Block.child n)) at bl
  exact ((DotConeForest.positive_or_zero_limit bl block_scoped).2 m).1

#print axioms presents
#print axioms own
#print axioms inner_own
#print axioms block_opening
#print axioms block_exact
#print axioms block_all_limits

/-- Every ranked represented slot has an exact first-class scoped dialogue,
not just a lower valuation or the single compact landmark. -/
theorem exact_slot {a : DeepRequests.Items}
    (g : Gain2KPrimeProduct.Good (Gain2KPrimePath.rootI a)) :
    ∃ x : S, Presents (embed a) x ∧
      HasRankRaw (embed (Gain2KPrimePath.rootI a)).rows (O9Gain2.mass (ht x)) := by
  obtain ⟨v,h⟩ := O9Gain2.exactSlot g
  obtain ⟨x,p,hx⟩ := O10Gain2.present h
  refine ⟨x,presents p,?_⟩
  rw [embed_rows,hx,←O9Gain2.rootRank g h]
  exact RawNumericLeaves.value_rank g.ranked

#print axioms exact_slot

end LogicUnity.CrossRepo.DotConeDialogue
