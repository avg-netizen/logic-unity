-- Origin: logic-unity, module LogicUnity.TrackA.BridgeLevel1; 32 of 106 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.TrackA.ForestRank
import R1Calculator.ForestCapacity

/-! # BridgeLevel1

6 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`ofUp`, `bridge_level1`.
-/

namespace LogicUnity.TrackA

open Ordinal R1Calculator R1Calculator.OrderedForest

/-- Put a tree with children `k` in front of a forest. -/
def F.prepend (k : F) : F → F
  | .nil => .snoc .nil k
  | .snoc i k' => .snoc (F.prepend k i) k'

theorem F.o_prepend (k : F) : ∀ x : F, (F.prepend k x).o = ω ^ k.o + x.o
  | .nil => by simp [F.prepend, F.o]
  | .snoc i k' => by
    show (F.prepend k i).o + ω ^ k'.o = ω ^ k.o + (i.o + ω ^ k'.o)
    rw [F.o_prepend k i, add_assoc]

/-- An upstream ordered forest as a forest of `ForestRank.lean`. -/
def ofUp : Forest → F
  | .nil => .nil
  | .cons c r => F.prepend (ofUp c) (ofUp r)

theorem o_ofUp : ∀ G : Forest, (ofUp G).o = G.weight.repr
  | .nil => by simp [ofUp, F.o]
  | .cons c r => by
    rw [ofUp, F.o_prepend, o_ofUp c, o_ofUp r, Forest.weight_cons_repr]

/-- The pattern of an ordered forest has rank its weight, and no other. -/
theorem rank_ofUp (G : Forest) (α : Ordinal.{0}) : HasRank (ofUp G) α ↔ α = G.weight.repr := by
  rw [hasRank_iff, o_ofUp]

/-- **Bridge B5 at level one.** For every ordered forest and every normal cut:
rank `γ` on the application side, least extent `σ + P(γ)` on the reflection side. -/
theorem bridge_level1 (G : Forest) {σ : ONote} (hσ : ONote.NF σ) :
    HasRank (ofUp G) G.weight.repr ∧
    Forest.Realizes G (fun i => (G.label σ i).repr) ∧
    (∀ f : Fin G.size → Ordinal.{0}, Forest.Realizes G f → (∀ i, σ.repr < f i) →
      σ.repr + (principalSum G.weight).repr ≤ Forest.extent G σ.repr f) ∧
    Forest.extent G σ.repr (fun i => (G.label σ i).repr) =
      σ.repr + (principalSum G.weight).repr :=
  ⟨(rank_ofUp G _).2 rfl, Forest.greedy_realizes G hσ,
    fun f hf hcut => Forest.minimum_extent G f σ.repr hf hcut,
    Forest.greedy_extent_eq G hσ⟩

end LogicUnity.TrackA
