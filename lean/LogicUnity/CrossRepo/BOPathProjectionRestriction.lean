import LogicUnity.CrossRepo.BOPathProjectionBetween

/-!
# Quantitative descent on a restricted set of literal addresses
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
open Literal
open Primrec
open Notation (pathOf number path_number number_path)
open RankLowerBounds (LitLT litLT_isWellOrder)
variable {l : Row → Bool}
variable {f : Nodes l → O} {μ : Row → Pat → O}

theorem Between.controls (z : Between P l x μ) (d : Descending f)
    (w : walk rawStep P xs=some Q) (h : x*remaining f xs+μ xs Q≤a) :
    Acc (StepR rawStep) Q ∧ calls Q ≤ a := by
  induction a using WellFoundedLT.induction generalizing Q xs with
  | ind a ih =>
    have k (R : Pat) (e : StepR rawStep R Q) : Acc (StepR rawStep) R ∧ calls R < a := by
      obtain ⟨i,g⟩ := e
      have u : walk rawStep P (xs++[i])=some R := by rw [walk_append,w];simp [walk,g]
      have b := (z.step d w g).trans_le h
      obtain ⟨t,v⟩ := ih _ b u le_rfl
      exact ⟨t,v.trans_lt b⟩
    have t : Acc (StepR rawStep) Q := .intro _ fun R e=>(k R e).1
    exact ⟨t,calls_le t fun R e=>(k R e).2⟩

theorem Between.well (z : Between P l x μ) (w : WellFounded (Branch l)) :
    Acc (StepR rawStep) P := by
  let f : Nodes l → O := fun u=>(w.apply u).rank
  have h : Descending f := fun _ v t=>(w.apply v).rank_lt_of_rel t
  exact (z.controls h (xs:=[]) (Q:=P) rfl le_rfl).1

theorem Between.lower (z : Between P l x μ) [IsWellOrder _ (Branch l)] :
    calls P ≤ x * Ordinal.type (Branch l) + μ [] P := by
  have h : Descending (Ordinal.typein (Branch l)) := fun _ _ e=>(Ordinal.typein_lt_typein _).mpr e
  exact (z.controls h (xs:=[]) (Q:=P) rfl
    (add_le_add (mul_le_mul_right (remaining_le (Ordinal.typein_lt_type _)) _) le_rfl)).2

theorem Between.recovers (z : Between P l x μ) (r : HasRankRaw P a) (e : x*a=a)
    [IsWellOrder _ (Branch l)] : a ≤ Ordinal.type (Branch l) := by
  have h := (rank_le_calls r).trans z.lower
  by_contra! k
  have u := h.trans_lt ((isNormal_add_right _).strictMono (z.small (xs:=[]) (Q:=P) rfl))
  rw [←mul_add_one] at u
  exact u.not_ge ((mul_le_mul_right (Order.add_one_le_of_lt k) x).trans_eq e)

theorem walk_valid (v : Valid P) (w : walk rawStep P xs=some Q) : Valid Q := by
  induction xs generalizing P with
  | nil => exact Option.some.inj w ▸ v
  | cons i xs ih =>
    obtain ⟨R,e,t⟩ := Option.bind_eq_some_iff.mp w
    exact ih (raw_call_valid v e) t

theorem failure_between (v : Valid P) : Between P (faults P) ε₀ (fun _ => pointerRank) where
  small := fun _ _ w=>pointer_bound (walk_valid v w)
  falls := by
    intro xs Q i R w e h
    refine pointer_drop (walk_valid v w) e ?_
    intro t
    exact Bool.eq_false_iff.mp h (faults_iff.mpr ⟨Q,w,t⟩)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.controls
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.well
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.lower
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.recovers
#print axioms LogicUnity.CrossRepo.BOPath.Projection.walk_valid
#print axioms LogicUnity.CrossRepo.BOPath.Projection.failure_between
