import LogicUnity.CrossRepo.BOPathProjectionInsert

/-!
# Depth of old and new addresses during a sweep

Old addresses keep their entire chain length under the standard
increasing shift. Insertions use the length bound from the part
of the tape that has not yet been processed.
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
open RawAncestrySignatures RawOrderedCopy RawCompletionCost RawStableSweep
open RawCompletionLocality RawPersistentPrefix RawStablePrefixAccess
open RawStableCopy Relation
variable {d h u z p q : ℕ} {r r' : Row × ℕ}

theorem depth_shift (v : Valid P) (w : Valid Q) (sz : Q.length=P.length+u)
    (e : ∀ p,0<p→p≤P.length→predecessor Q (sh (i+2) u p)=sh (i+2) u (predecessor P p))
    (k : p≤P.length) : depth Q (sh (i+2) u p)=depth P p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases a : p=0
    · simp [a,sh]
    have pos := Nat.pos_of_ne_zero a
    have t := predecessor_lt v pos k
    have b : 0<sh (i+2) u p := by unfold sh;split <;> omega
    have c : sh (i+2) u p≤Q.length := by unfold sh;split <;> omega
    rw [depth_pred v pos k,depth_pred w b c,e p pos k,ih _ t (t.le.trans k)]

theorem residual (v : Valid P) (g : ∀ p,p ≤ i → depth P p≤d) (k : p≤P.length) :
    depth P p≤d+(p-i) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases a : p ≤ i
    · exact (g _ a).trans (Nat.le_add_right ..)
    have pos : 0<p := by omega
    have t := predecessor_lt v pos k
    have b := ih _ t (t.le.trans k)
    rw [depth_pred v pos k]
    omega

theorem after_shift (v : Valid P) (w : Valid Q) (k : i<P.length) (sz : Q.length=P.length+u)
    (e : ∀ p,0<p→p≤P.length→predecessor Q (sh (i+2) u p)=sh (i+2) u (predecessor P p))
    (g : Profile P (d+d) n) (h : ∀ p,p ≤ i+1 → depth P p≤d) (b : u≤d) :
    ∀ p,p≤Q.length → depth Q p≤d+d := by
  have old (p : ℕ) (t : p ≤ i+1) : depth Q p≤d := by
    have r := depth_shift v w sz e (p:=p) (by omega)
    rw [show sh (i+2) u p=p by simp [sh,show p < i+2 by omega]] at r
    exact r.trans_le (h p t)
  intro p t
  by_cases a : p ≤ i+1+u
  · exact (residual w old t).trans (by omega)
  have z : sh (i+2) u (p-u)=p := by unfold sh;split <;> omega
  have y : p-u≤P.length := by omega
  have r := depth_shift v w sz e y
  rw [z] at r
  exact r.trans_le (g.chain _ y)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.depth_shift
#print axioms LogicUnity.CrossRepo.BOPath.Projection.residual
#print axioms LogicUnity.CrossRepo.BOPath.Projection.after_shift
