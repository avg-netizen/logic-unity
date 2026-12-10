import LogicUnity.TrackA.BridgeSemantic
import LogicUnity.TrackA.RawBLP

/-!
# LogicUnity.TrackA.RawBridge

The level-one bridge with Qi's rank taken on the literal rows (notes A-R26): in
`bridge_level1_semantic` the first clause `HasRank (ofUp G) γ` — a recursion on forests —
is replaced by `Raw.HasRankRaw (Raw.pat (ofUp G)) γ`, Qi's Definition 4.10 over his raw
operations on the integer rows of the pattern.

* `raw_rank_ofUp` — the pattern of an upstream ordered forest has raw rank exactly its
  weight.
* `bridge_level1_raw` — the bridge, from literal rows on one side to Σ₁-elementarity on
  the other.
-/

namespace LogicUnity.TrackA

open Ordinal R1Calculator R1Calculator.OrderedForest R1Calculator.PureR1

/-- Qi's rank of the pattern of an ordered forest, computed on the literal rows, is the
weight of the forest. -/
theorem raw_rank_ofUp (G : Forest) (α : Ordinal.{0}) :
    Raw.HasRankRaw (Raw.pat (ofUp G)) α ↔ α = G.weight.repr := by
  have e : (ofUp G).o = G.weight.repr := (rank_ofUp G _).1 (theorem_O (ofUp G))
  rw [Raw.raw_rank_forest, e]

/-- **Bridge B5 at level one, from the literal rows.** -/
theorem bridge_level1_raw (G : Forest) {σ : ONote} (hσ : ONote.NF σ) :
    Raw.HasRankRaw (Raw.pat (ofUp G)) G.weight.repr ∧
    RealizesR1 G (fun i => (G.label σ i).repr) ∧
    (∀ (b : NONote) (f : Fin G.size → Ordinal.{0}), RealizesR1 G f →
      (∀ i, σ.repr < f i) → (∀ i, f i < b.repr) →
      σ.repr + (principalSum G.weight).repr ≤ Forest.extent G σ.repr f) ∧
    Forest.extent G σ.repr (fun i => (G.label σ i).repr) =
      σ.repr + (principalSum G.weight).repr := by
  obtain ⟨_, h2, h3, h4⟩ := bridge_level1_semantic G hσ
  exact ⟨(raw_rank_ofUp G _).2 rfl, h2, h3, h4⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.bridge_level1_raw
