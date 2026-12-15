import LogicUnity.CrossRepo.G35SpliceOpen
import LogicUnity.CrossRepo.ReflectionAllFiniteScales

/-!
# G35: no coherent limit splice below the finite-scale limit

`G35SpliceOpen.open_balanced_clip` is region-free: every open-elementary moving map
plants the nonterminal row `[a, a+1, b, b+1]/2` at its first image `b`. Combined with
`AllFiniteScales.no_nonterminal_through_limit` (no nonterminal row has roof at or below
`limit + cutoff + cutoff`, with `limit = ρ^ω = ω^(ω²)`), the first image of any such map,
hence the new cap of any coherent limit splice, lies at or above that point.
This pushes A-R1069's no-go from the two-scale edge to the finite-scale limit.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceFiniteScales

open G35SpliceOpen (OpenMap OPoint open_balanced_clip)
open AllFiniteScales (limit no_nonterminal_through_limit)
open TransfiniteWaveInduction (cutoff)

theorem open_moving_first_image_above_limit {e c a : Ordinal.{0}} (f : OpenMap Fact e c) (a1 : a+1<e)
    (fixed : ∀ x : OPoint e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,(lt_add_one a).trans a1⟩).val) :
    limit+cutoff+cutoff ≤ (f.fn ⟨a,(lt_add_one a).trans a1⟩).val := by
  obtain ⟨b, hb, -, F⟩ := open_balanced_clip f a1 fixed move
  have h := no_nonterminal_through_limit F (c := b+1) (by simp) (by simp)
  rw [← hb]
  exact Order.lt_add_one_iff.mp h

theorem open_splice_cap_above_limit {e c a : Ordinal.{0}} (f : OpenMap Fact e c) (a1 : a+1<e)
    (fixed : ∀ x : OPoint e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,(lt_add_one a).trans a1⟩).val)
    (cap : (f.fn ⟨a,(lt_add_one a).trans a1⟩).val=e) :
    limit+cutoff+cutoff ≤ e :=
  cap ▸ open_moving_first_image_above_limit f a1 fixed move

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceFiniteScales

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceFiniteScales.open_moving_first_image_above_limit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceFiniteScales.open_splice_cap_above_limit
