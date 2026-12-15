import LogicUnity.CrossRepo.ReflectionLimitSource

/-! The first actual ordinary wave after the first infinite-scale cutoff. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitFirstBand

open Ordinal Order WaveBoundary IteratedRoofScales AllFiniteScales
open TransfiniteWaveInduction (rho cutoff)
abbrev O := Ordinal.{0}

/-- The first infinite-scale cutoff restarts the ordinary bands, despite
not itself supporting any row. There are no rows in the open first
two-gap band, and there are literal native terminal rows at its endpoint. -/
theorem exact_first_band (c : O) (lo : limit < c) (hi : c ≤ limit+rho+rho)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      c=limit+rho+rho ∧ xs.head?=some (limit+rho) := by
  induction c using (wellFounded_lt (α:=O)).induction generalizing xs l with
  | h c ih =>
    have closed : ClosedRoof limit := Or.inr (all_cofinal_at_limit 0)
    apply PostLongBand.band_of_protected_roofs_terminal lo closed hi _ _ last
    · intro ys k hl f
      have minLen := (fact_shape f).1.2.2
      by_contra! different
      have wide : k+1 < ys.length := lt_of_le_of_ne (by omega) (Ne.symm different)
      have h := no_nonterminal_through_limit f hl wide
      have bound := PostLongBand.rho_pair_le_cutoff
      have small : limit+rho+rho ≤ limit+cutoff+cutoff := by
        rw [add_assoc,add_assoc]
        exact (isNormal_add_right _).strictMono.monotone (bound.trans le_self_add)
      exact (not_lt_of_ge (hi.trans small)) h
    · intro ys k z f hl zc
      by_contra! lz
      have zh := (ih z zc lz (zc.le.trans hi) hl).mp f
      exact (not_lt_of_ge (zh.2.2.2.1.symm ▸ hi)) zc

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitFirstBand

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitFirstBand.exact_first_band
