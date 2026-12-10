import LogicUnity.TrackA.ForestRank
import R1Calculator.ForestCapacity
import R1Calculator.Carlson

/-!
# LogicUnity.TrackA.BridgeLevel1

Bridge B5 at level one ("reflection is application, below ε₀"; Theorem D of A-R03 with
Theorem O of A-R08) as one Lean statement joining

* the application side: Qi's rank recursion on ordered forests (`ForestRank.lean`), and
* the reflection side: the verified theory of pure `R₁` in the upstream package
  `R1Calculator` — ordered forests `G`, their realizations in `R₁` (`Forest.Realizes`),
  the greedy realization and its minimality (`Forest.minimum_extent`,
  `Forest.greedy_extent_eq`), with `principalSum` = Carlson's `P`.

`ofUp` reads an upstream forest (first tree first) as a forest of `ForestRank.lean` (last
tree last); both carry the same ordinal, `G.weight`.

* `rank_ofUp` : the pattern of `G` has rank `G.weight`, uniquely.
* `bridge_level1` : for every ordered forest `G`, in any listing order, and every normal
  cut `σ`: (application) the pattern has rank `γ = G.weight`; (reflection) the greedy
  labels realize `G` in `R₁` above `σ`, every realization above `σ` reaches at least
  `σ + P(γ)`, and the greedy one reaches exactly that.
* `bridge_canonical` : the same for the canonical forest of a normal notation `γ` — the
  forest of Qi's pattern sequence `ps γ` — with rank `γ` and extent `σ + P(γ)`.

The upstream `Realizes` is stated for the arithmetic relation `ArithmeticR1`; upstream
`arithmeticR1_iff_R1_below` identifies it with the semantic `R₁` below every notation.
Not formalized: that Qi's operations on basic Laver patterns act on forest patterns by the
recursion of `ForestRank.lean` (Lemma M).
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

/-- **Theorem D** for the canonical forest of a normal notation `γ` (the forest of Qi's
pattern sequence `ps γ`): rank `γ`, least extent above `σ` equal to `σ + P(γ)`. -/
theorem bridge_canonical {γ σ : ONote} (hγ : ONote.NF γ) (hσ : ONote.NF σ) :
    HasRank (ofUp (canonicalForest γ)) γ.repr ∧
    (∀ f : Fin (canonicalForest γ).size → Ordinal.{0},
      Forest.Realizes (canonicalForest γ) f → (∀ i, σ.repr < f i) →
      σ.repr + (principalSum γ).repr ≤ Forest.extent (canonicalForest γ) σ.repr f) ∧
    Forest.extent (canonicalForest γ) σ.repr (fun i => ((canonicalForest γ).label σ i).repr) =
      σ.repr + (principalSum γ).repr := by
  have hw : (canonicalForest γ).weight = γ := canonicalForest_weight hγ
  obtain ⟨h1, _, h3, h4⟩ := bridge_level1 (canonicalForest γ) hσ
  rw [hw] at h1 h3 h4
  exact ⟨h1, h3, h4⟩

/-- Read from the application side: a forest pattern of rank `γ` has least `R₁`-extent
`σ + P(γ)` above `σ`. -/
theorem extent_of_rank (G : Forest) {γ σ : ONote} (hγ : ONote.NF γ) (hσ : ONote.NF σ)
    (h : HasRank (ofUp G) γ.repr) :
    Forest.extent G σ.repr (fun i => (G.label σ i).repr) = σ.repr + (principalSum γ).repr := by
  have hw : G.weight = γ := by
    haveI := Forest.weight_nf G
    haveI := hγ
    exact ONote.repr_inj.mp ((rank_ofUp G _).1 h).symm
  rw [← hw]
  exact Forest.greedy_extent_eq G hσ

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.bridge_level1
#print axioms LogicUnity.TrackA.bridge_canonical
#print axioms LogicUnity.TrackA.extent_of_rank
