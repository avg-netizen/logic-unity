import LogicUnity.CrossRepo.BOPathSeriesRepeat
import LogicUnity.CrossRepo.BOPathSeriesReserve

/-!
# Every diagonal construction gives a primitive recursive order closed under cut reduction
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

def rolling (U : Pat) (T : ℕ → Pat) := repeatTape U (moving T (slot U))

theorem orbit_chain (s : Advances T F) (e : EpsilonRange F)
    (h : Block U x) (m : x ∈ Set.range F) (l : 0<U.length) :
    Chain (rolling U T) (orbit F x) :=
  repeat_chain (s.toSegment.moving.pos (slot_gt l)) (s.orbit_rank e h m l)

theorem orbit_sup (v : Order.IsNormal F) (e : EpsilonRange F) (a : O) :
    (⨆ n,orbit F (deriv (line F) a) n)=deriv (line F) (a+1) :=
  (dyadic_subseq (orbit_strict v e _).monotone).symm.trans (orbit_deriv v e a)

theorem dominates (v : Order.IsNormal F) (e : EpsilonRange F) (b : O) :
    Set.range (veblenWith F b) ⊆ Set.range (veblen b) := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    by_cases l : b=0
    · rw [l,veblenWith_zero,veblen_zero]
      rintro _ ⟨y,rfl⟩
      exact ⟨_,e y⟩
    intro y r
    rw [mem_range_veblen l]
    intro i p
    have h := compare_ranges (isNormal_veblen i) (isNormal_veblenWith v i) (ih i p)
    exact le_antisymm ((h y).trans_eq ((mem_range_veblenWith v l).mp r i p)) (right_le_veblen _ _)

theorem orbit_room (v : Order.IsNormal F) (e : EpsilonRange F) (x : O)
    (p : a ≤ orbit F x n) (q : b ≤ orbit F x (n+2)) : veblen a b ≤ orbit F x (n+2) := by
  let z := orbit F x (n+1)
  have strict : a<z := p.trans_lt (orbit_strict v e x (Nat.lt_succ_self _))
  have w : orbit F x (n+2) ∈ Set.range (veblen z) := by
    apply dominates v e z
    rw [orbit_next,diagonalStep]
    split <;>exact ⟨_,rfl⟩
  exact ((isNormal_veblen a).monotone q).trans_eq
    ((mem_range_veblen ((show 0≤a from zero_le).trans_lt strict).ne').mp w a strict)


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.orbit_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.orbit_sup
#print axioms LogicUnity.CrossRepo.BOPath.Series.dominates
#print axioms LogicUnity.CrossRepo.BOPath.Series.orbit_room
