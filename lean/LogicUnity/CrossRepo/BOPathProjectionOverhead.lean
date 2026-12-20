import LogicUnity.CrossRepo.BOPathProjectionCalls

/-!
# Literal call height at a deletion-free stable root

There is less than an omega of overhead. At a limit case the call
height equals the rank on the nose.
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
theorem only_call (h : Acc (StepR rawStep) P) (e : rawStep P 0=some Q)
    (k : ∀ i R, rawStep P i=some R → R=Q) : calls P=calls Q+1 := by
  refine le_antisymm (calls_le h ?_) (Order.add_one_le_of_lt (calls_step h ⟨0,e⟩))
  rintro R ⟨i,w⟩
  rw [k i R w]
  exact lt_add_one _

theorem calls_at_limit (p : Root P) {v : ℕ → O} {q : ℕ → Pat}
    (c : Raw.case P=.limit) (e : ∀ i,E P (i+1)=some (q i)) (u : ∀ i,HasRankRaw (q i) (v i))
    (t : ∀ i, calls (q i)<v i+ω) : calls P=⨆ i,v i := by
  have r := HasRankRaw.lim v q c e u
  refine le_antisymm (calls_le (raw_calls_accessible r) ?_) (rank_le_calls r)
  rintro R ⟨i,w⟩
  have d : R=q i := Option.some.inj (w.symm.trans (by simpa [rawStep,c] using e i))
  rw [d]
  exact (t i).trans_le (limit_gap p.valid p.stable p.free r (u i) c (e i))

theorem calls_bound (p : Root P) (r : HasRankRaw P a) : calls P<a+ω := by
  have h := raw_calls_accessible r
  induction r with
  | zero c =>
    refine (calls_le (x:=0) h ?_).trans_lt (lt_add_of_pos_right _ omega0_pos)
    rintro R ⟨i,w⟩
    simp [rawStep,c] at w
  | del c _ _ => exact (p.free.here c).elim
  | @succ P a c u ih =>
    have e : rawStep P 0=some P.dropLast := by simp [rawStep,c]
    rw [only_call h e (fun i R w=>(show i=0 ∧ P.dropLast=R by simpa [rawStep,c] using w).2.symm)]
    exact ((isSuccLimit_add _ isSuccLimit_omega0).add_one_lt
      (ih (p.child e) (raw_calls_accessible u))).trans_le (add_le_add (lt_add_one _).le le_rfl)
  | @trans P Q a c g u ih =>
    have e : rawStep P 0=some Q := by simp [rawStep,c,g]
    rw [only_call h e (fun i R w=>(show i=0 ∧ Q=R by simpa [rawStep,c,g] using w).2.symm)]
    exact (isSuccLimit_add _ isSuccLimit_omega0).add_one_lt (ih (p.child e) (raw_calls_accessible u))
  | @lim P v q c e u ih =>
    rw [calls_at_limit p c e u (fun i=>ih i (p.child (i:=i) (by simpa [rawStep,c] using e i))
      (raw_calls_accessible (u i)))]
    exact lt_add_of_pos_right _ omega0_pos

theorem calls_exact (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit) :
    calls P=a := by
  cases r with
  | zero c | del c _ | succ c _ | trans c _ _ => simp [c] at l
  | lim v q c e u => exact calls_at_limit p c e u (fun i=>calls_bound
      (p.child (i:=i) (by simpa [rawStep,c] using e i)) (u i))

theorem ticks_exact (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    (k : ε₀*a=a) : ticks P=a := by
  refine le_antisymm ((ticks_le_calls r).trans_eq (calls_exact p r l)) ?_
  by_contra! t
  exact (ticks_cost p.valid r).2.not_ge
    ((mul_le_mul_right (Order.add_one_le_of_lt t) _).trans_eq k)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.only_call
#print axioms LogicUnity.CrossRepo.BOPath.Projection.calls_at_limit
#print axioms LogicUnity.CrossRepo.BOPath.Projection.calls_bound
#print axioms LogicUnity.CrossRepo.BOPath.Projection.calls_exact
#print axioms LogicUnity.CrossRepo.BOPath.Projection.ticks_exact
