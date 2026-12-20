import LogicUnity.CrossRepo.BOPathProjectionUpper
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Retain only the steps that materialize a row

The accessible inputs agree with those of the literal recursion on
valid tapes. Each edge can hide any finite pre-M run.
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
open Relation

def Hit (Q P : Pat) : Prop := FirstMExit P Q

theorem Hit.strict (e : Hit Q P) : TransGen (StepR rawStep) Q P := by
  obtain ⟨R,t,c,g⟩ := e
  exact TransGen.head' ⟨0,by simp [rawStep,c,g]⟩
    (show Reaches P R from t.mono fun _ _ h=>h.1)

theorem hit_accessible (r : HasRankRaw P a) : Acc Hit P :=
  Subrelation.accessible (fun h=>Hit.strict h) (raw_calls_accessible r).transGen

theorem ranked_hits (v : Valid P) : Ranked P ↔ Acc Hit P := by
  constructor
  · rintro ⟨a,r⟩
    exact hit_accessible r
  · intro t
    induction t with
    | intro Q _ ih =>
      exact (ranked_iff_early_and_exits v).mpr
        ⟨beforeM_accessible Q v,fun R e=>ih R e (valid_path v (literal_exit e))⟩

noncomputable def ticks (P : Pat) : O := by
  classical
  exact if h : Acc Hit P then h.rank else 0

theorem ticks_eq (t : Acc Hit P) : ticks P=t.rank := by
  classical
  unfold ticks
  rw [dif_pos t]

theorem ticks_step (t : Acc Hit P) (e : Hit Q P) : ticks Q<ticks P := by
  rw [ticks_eq t,ticks_eq (t.inv e)]
  exact t.rank_lt_of_rel e

theorem ticks_le (t : Acc Hit P) (k : ∀ Q, Hit Q P → ticks Q<x) : ticks P≤x := by
  rw [ticks_eq t,t.rank_eq]
  apply Ordinal.iSup_le
  intro Q
  apply Order.succ_le_of_lt
  simpa only [ticks_eq (t.inv Q.property)] using k Q Q.property

theorem ticks_cost (v : Valid P) (r : HasRankRaw P a) :
    a≤ε₀*ticks P+shadow P ∧ a<ε₀*(ticks P+1) := by
  have h := hit_accessible r
  induction h generalizing a with
  | intro P f ih =>
    have b : a≤ε₀*ticks P+shadow P := by
      apply shadow_add v r
      intro Q e y u
      exact (ih Q e (valid_path v (literal_exit e)) u).2.le.trans
        (mul_le_mul_right (Order.add_one_le_of_lt (ticks_step (.intro _ f) e)) _)
    rw [mul_add_one]
    exact ⟨b,b.trans_lt ((isNormal_add_right _).strictMono (shadow_lt v))⟩

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.Hit.strict
#print axioms LogicUnity.CrossRepo.BOPath.Projection.hit_accessible
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ranked_hits
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ticks_eq
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ticks_step
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ticks_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ticks_cost
