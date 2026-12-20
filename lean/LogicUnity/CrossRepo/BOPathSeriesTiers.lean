import LogicUnity.CrossRepo.BOPathArityFirstLimit
import LogicUnity.CrossRepo.BOPathSeriesBands

/-!
# A chain and cut bounds at a limit of arities
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}
open Above.Product RawTransientClosure
open Alexander313.Carlson (coreBound)
open Ordinal
variable {U V : Pat} {T : ℕ → Pat} {F : O → O}
open CarlsonRankedBetaCalculus

def raising (U : Pat) (T : ℕ → Pat) :=
  repeatTape (U++grow 0 T (slot U)) (arityRows T (slot U))

theorem tier_chain (s : Jumps T F) (h : Block U x) (e : (ω:O)^x=x) (l : 0<U.length) :
    Chain (raising U T) (tierRanks F x) :=
  repeat_chain (show 0<2 by decide) (s.tier h e l)

theorem tier_stages (v : Order.IsNormal F) (e : EpsilonRange F) (x : O) :
    ClosedStages (tierRanks F x) := by
  intro n a b p q
  have s := tier_strict v e x
  let c := tierRanks F x (n+1)
  have r : a<c := p.trans_lt (s (Nat.lt_succ_self _))
  have w : tierRanks F x (n+2) ∈ Set.range (veblen c) := by
    apply dominates v e c
    exact ⟨_,across v e (show 0<n+2 by omega) (next_spec (tier_normal v e (n+2)) x).1.2
      (s (Nat.lt_succ_self (n+1)))⟩
  exact ((isNormal_veblen a).monotone q).trans_eq
    ((mem_range_veblen ((show 0≤a from zero_le).trans_lt r).ne').mp w a r)

theorem tier_bound (s : Jumps T F) (h : Block U x) (e : (ω:O)^x=x) (l : 0<U.length) :
    Ordinal.type (precedes (raising U T)) (wo:=(tier_chain s h e l).well) =
      nextOf (atOmega F) x := by
  letI := (tier_chain s h e l).well
  exact (tier_chain s h e l).exact_type.trans (omega_sup s.normal s.eps _)

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.tier_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.tier_stages
#print axioms LogicUnity.CrossRepo.BOPath.Series.tier_bound
