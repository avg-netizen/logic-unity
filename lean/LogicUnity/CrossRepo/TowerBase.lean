import LogicUnity.CrossRepo.ShortCaps
import LogicUnity.CrossRepo.AtomSubstitution

/-! Iterating the epsilon enumeration on hereditary ordinal terms. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

noncomputable def liftEps (H : EpsilonAtom → O) (i : O) := (EpsTerm.code i).val H

theorem liftEps_mono {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i,(ω:O)^H i=H i) : StrictMono (liftEps H) := by
  have m : StrictMono (Subtype.val : EpsilonAtom → O) := fun _ _ h => h
  have e (i : EpsilonAtom) : (ω:O)^i.val = i.val := i.property
  intro i j ij
  exact (EpsTerm.lt_transport m hm e he (EpsTerm.code_valid i) (EpsTerm.code_valid j)
    (EpsTerm.transfer_valid m hm e he _ (EpsTerm.code_valid i))
    (EpsTerm.transfer_valid m hm e he _ (EpsTerm.code_valid j))).mp
    (by simpa only [EpsTerm.val_code] using ij)

noncomputable def epsStage (p : O) : ℕ → O
  | 0 => p
  | n+1 => ε_ (epsStage p n + 1)

theorem epsStage_lt (p : O) (n : ℕ) : epsStage p n < epsStage p (n+1) :=
  (lt_add_one _).trans_le (right_le_veblen 1 _)

theorem epsStage_ge (p : O) (n : ℕ) : p ≤ epsStage p n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (epsStage_lt _ _).le

end LogicUnity.CrossRepo
