import LogicUnity.CrossRepo.RoadFiniteProofReduce

/-!
# FINITE PROOF, upper bound: the covering of recognized tapes is a pullback of the tree embedding

`Parse.covers` is defined through the deterministic parse, so on recognized tapes it is the
pullback of `Four.Emb` along `tree U = (Parse.source (epsStep 5) U).shape`. Hence a good pair
of the image sequence of trees is a good pair of the tapes. No comparator, no rank, and no
property of the parse (legality, tape equation) is used.

Set existence is the hypothesis `closed`: the image sequence lies in the class of sequences
for which the tree principle is assumed. Nothing here is a derivation in the theory RCA₀.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Up

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce

/-- The tree of a tape: the shape of its deterministic parse (the seed's shape if the tape is
not recognized). -/
def tree (U : Pat) : Four := (Parse.source (epsStep 5) U).shape

/-- The covering is the pullback of the tree embedding, restricted to recognized tapes. -/
theorem covers_iff_emb (U V : Pat) :
    Covers U V ↔ Recognized U ∧ Recognized V ∧ Four.Emb (tree U) (tree V) :=
  Parse.covers_iff

/-- (U1) WQO of trees ⇒ WQO of sources under `Mixed.Cover`, legal or not. The map is `shape`. -/
theorem source_wqo_of_tree_wqo (G : Set (ℕ → Mixed)) (H : Set (ℕ → Four))
    (closed : ∀ g ∈ G, (fun n => (g n).shape) ∈ H)
    (w : ∀ h ∈ H, ∃ i j, i < j ∧ Four.Emb (h i) (h j)) :
    ∀ g ∈ G, ∃ i j, i < j ∧ Mixed.Cover (g i) (g j) :=
  fun g m => w _ (closed g m)

/-- (U2 after U1) WQO of trees ⇒ WQO of recognized tapes under `Parse.covers`. The map is
`tree`; a good pair of the image sequence is a good pair of the tapes. -/
theorem tape_wqo_of_tree_wqo (S : Set (ℕ → Pat)) (H : Set (ℕ → Four))
    (closed : ∀ f ∈ S, (fun n => tree (f n)) ∈ H)
    (w : ∀ h ∈ H, ∃ i j, i < j ∧ Four.Emb (h i) (h j)) :
    ∀ f ∈ S, (∀ n, Recognized (f n)) → ∃ i j, i < j ∧ Covers (f i) (f j) := by
  intro f m r
  obtain ⟨i, j, l, c⟩ := w _ (closed f m)
  exact ⟨i, j, l, (covers_iff_emb _ _).mpr ⟨r i, r j, c⟩⟩

/-- The whole chain as maps of sequences: WQO of trees ⇒ no descending sequence of canonical
codes. The last step is `wo_of_tape_wqo`, which rests on L1 and L2 (there proved through
ranks). -/
theorem wo_of_tree_wqo (S : Set (ℕ → Pat)) (H : Set (ℕ → Four))
    (closed : ∀ f ∈ S, (fun n => tree (f n)) ∈ H)
    (w : ∀ h ∈ H, ∃ i j, i < j ∧ Four.Emb (h i) (h j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n+1)) (a n) :=
  wo_of_tape_wqo S (tape_wqo_of_tree_wqo S H closed w)

#print axioms covers_iff_emb
#print axioms source_wqo_of_tree_wqo
#print axioms tape_wqo_of_tree_wqo
#print axioms wo_of_tree_wqo

end LogicUnity.CrossRepo.RoadFiniteProof.Up
