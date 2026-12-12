import LogicUnity.CrossRepo.OrdinarySpectrum

/-! A short cap retains its final summand when every atom below a cut is fixed. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Classical Ordinal

private abbrev O := Ordinal.{0}

/-- Moving the leading epsilon transports its two copies, while the final
summand depends only on atoms below the fixed cut. -/
theorem short_cap_transport {ι : Type*} [LinearOrder ι] {f g : ι → O}
    {p l : O} {t : EpsTerm ι} {i : ι}
    (fm : StrictMono f) (gm : StrictMono g)
    (fe : ∀ j, (ω : O)^f j = f j) (ge : ∀ j, (ω : O)^g j = g j)
    (tv : t.Valid f) (low : ∀ j, f j < p → g j = f j)
    (pi : p < f i) (lp : l < p) (e : t.val f = f i + f i + l) :
    t.val g = g i + g i + l := by
  have pos : 0 < t.val f := by
    rw [e]
    exact (epsilon_pos (fe i)).trans_le (le_self_add.trans le_self_add)
  have nonzero : t ≠ .zero := fun h => pos.ne' (by rw [h]; rfl)
  have source := EpsTerm.view fe tv nonzero
  have destination := EpsTerm.view ge (EpsTerm.transfer_valid fm gm fe ge t tv) nonzero
  have twice (x : O) : x * ((2 : ℕ) : O) = x + x := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, mul_add, mul_one]
  have sourceForm : t.val f = (ω : O)^f i * ((2 : ℕ) : O) + l := by
    rwa [fe i, twice]
  obtain ⟨head, coeff, tail⟩ := (eq_omega_terms source.coeff_pos
    (by decide : 0 < (2 : ℕ)) source.tail_lt ((fe i).symm ▸ lp.trans pi)).mp
    (source.shape.symm.trans sourceForm)
  have headTerm : t.head = .eps i :=
    (EpsTerm.compare_valid fm fe t.head (.eps i) source.head_ok trivial).2.mp head
  have tailFixed : t.tail.val g = l := by
    refine (EpsTerm.val_congr_support t.tail ?_).trans tail
    intro j hj
    exact low j ((EpsTerm.atom_le_val _ source.tail_ok hj).trans_lt (tail.symm ▸ lp))
  rw [destination.shape, headTerm, EpsTerm.val, ge i, coeff, twice, tailFixed]

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.short_cap_transport
