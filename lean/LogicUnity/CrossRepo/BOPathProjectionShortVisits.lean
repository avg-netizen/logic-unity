import LogicUnity.CrossRepo.BOPathProjectionFaultOrder
import LogicUnity.CrossRepo.RawNoCycles
import Mathlib.Data.Set.Card

/-!
# Within one length bound the supply of distinct visits is finite

Acyclicity applies independently of rank existence. A return from
above the length bound therefore consumes a genuinely new state.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}

open RawInfiniteDichotomy (Short short_finite)
open RawNoCycles (no_valid_cycle)

def visits (n : ℕ) (P : Pat) : Set (Short n) := {Q | Reaches P Q.val}

noncomputable def room (n : ℕ) (P : Pat) := (visits n P).ncard

theorem room_le (n : ℕ) (t : StepR rawStep Q P) : room n Q ≤ room n P := by
  letI := short_finite n
  exact Set.ncard_le_ncard (show visits n Q ⊆ visits n P from
    fun _ h=>Reaches.trans (.call t) h)

theorem room_lt (v : Valid P) (t : StepR rawStep Q P) (b : P.length≤n) :
    room n Q < room n P := by
  letI := short_finite n
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun _ h=>Reaches.trans (.call t) h,?_⟩
  intro sub
  have u : Reaches Q P := sub (show (⟨P,v,b⟩ : Short n) ∈ visits n P from Reaches.refl P)
  exact no_valid_cycle v (.tail' u t)

noncomputable def interval (n : ℕ) (P : Pat) : O := ε₀*(room n P:O)+pointerRank P

theorem interval_lt (v : Valid P) (n : ℕ) : interval n P < ε₀*ω := by
  have h : (room n P:O)+1<ω := by rw [←Nat.cast_succ];exact natCast_lt_omega0 _
  unfold interval
  have g := (isNormal_mul_right (show (0:O)<ε₀ from cap_lt 0)).strictMono h
  rw [mul_add_one] at g
  exact ((isNormal_add_right _).strictMono (pointer_bound v)).trans g

theorem interval_drop (v : Valid P) (e : rawStep P i=some Q) (h : Failed P → P.length≤n) :
    interval n Q < interval n P := by
  unfold interval
  have k := room_le n (show StepR rawStep Q P from ⟨_,e⟩)
  rcases k.eq_or_lt with w|w
  · rw [w]
    exact (isNormal_add_right _).strictMono (pointer_drop v e (fun t=>
      w.not_lt (room_lt v ⟨_,e⟩ (h t))))
  apply lt_of_lt_of_le ((isNormal_add_right _).strictMono (pointer_bound (raw_call_valid v e)))
  rw [←mul_add_one]
  exact (mul_le_mul_right (Order.add_one_le_of_lt (by exact_mod_cast w)) _).trans le_self_add

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.room_lt
#print axioms LogicUnity.CrossRepo.BOPath.Projection.room_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.interval_lt
#print axioms LogicUnity.CrossRepo.BOPath.Projection.interval_drop
