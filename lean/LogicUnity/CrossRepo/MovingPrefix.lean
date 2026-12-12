import LogicUnity.CrossRepo.GapCap
import LogicUnity.CrossRepo.TowerShift

/-! A prescribed map on a prefix of the epsilon atoms. Cap tails
may themselves involve earlier atoms in the same prefix. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

def atomMap (H : O → O) (i : EpsilonAtom) : O := H i.val

structure MovingPrefix (p x r : O) (H : O → O) : Prop where
  le : p ≤ r
  re : (ω : O)^r = r
  low : ∀ i, i < p → H i = i
  atp : H p = x
  mono : StrictMono (atomMap H)
  eps : ∀ i, (ω : O)^(atomMap H i) = atomMap H i
  pairs : ∀ i, (ω : O)^i = i → p < i → i ≤ r →
    (∃ l < i, ShortAtom l i ∧ ShortAtom (liftEps (atomMap H) l) (H i)) ∨
      (IsolatedZeta i ∧ IsolatedZeta (H i))


theorem MovingPrefix.exact_caps {p x r : O} {H : O → O} {R : Rows}
    (D : MovingPrefix p x r H) (hR : presents (· ≤ 1) true R)
    {i : O} (ie : (ω:O)^i=i) (pi : p < i) (ir : i ≤ r) :
    ∃ l ≤ i, RowOneExactCap R i (i+i+l) ∧
      RowOneExactCap R (H i) (H i+H i+liftEps (atomMap H) l) := by
  have atom : liftEps (atomMap H) i = H i := liftEps_atom _ ⟨i,ie⟩
  rcases D.pairs i ie pi ir with ⟨l,li,src,dst⟩|⟨src,dst⟩
  · exact ⟨l,li.le,src.exact hR li,
      dst.exact hR (((liftEps_mono D.mono D.eps) li).trans_eq atom)⟩
  exact ⟨i,le_rfl,src.exact hR,by rw [atom]; exact dst.exact hR⟩

end LogicUnity.CrossRepo
