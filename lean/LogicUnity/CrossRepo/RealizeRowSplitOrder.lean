import LogicUnity.CrossRepo.RealizeRowSolverOrder
import LogicUnity.CrossRepo.RealizeLimitJumps
import LogicUnity.CrossRepo.RoadWitnessRigid

/-!
# The order of the two transports in A-R2391

At the successor of the new roof, the transport moving the request
is strictly earlier than every transport first moving the old roof
to the new one.  This comparison concerns words, so it does not
rule out an unrelated earlier word with the same smaller reply.
-/

namespace LogicUnity.CrossRepo.RealizeRowSolver

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeLaverLimit RoadWitnessRigid

variable {N c b x r q p : ℕ} {f g h w v : LTerm}

/-- At the level of an attained image, the period exponent is its source.
It grows by one just there. -/
theorem width_at_image (a : actN N f x = r) (b : r < N) :
    width (word f) r = x ∧ width (word f) (r+1) = x+1 := by
  have l : width (word f) r ≤ x :=
    (image_at _ x r).mp ((sigN_zero (.dot f (dyadic x)) b.le).mpr a.ge)
  have u : ¬ width (word f) (r+1) ≤ x := by
    intro m
    have e := (sigN_zero (.dot f (dyadic x)) b).mp ((image_at _ x _).mpr m)
    change r+1 ≤ actN N f x at e
    omega
  have := width_succ (word f) r
  omega

theorem at_of_sigN (e : sigN N f = c) (a : c < N) : At (word f) c := by
  intro n
  by_cases t : n ≤ N
  · rw [←e]
    exact sigN_zero f t
  refine iff_of_false (fun k => ?_) (by omega)
  have b : (word f).val N = 2^N := earlier (word f) top (by omega : N ≤ n) k
  exact a.not_ge (((sigN_zero f le_rfl).mp b).trans_eq e)

/-- Raising the critical point to b fixes the entire residue at b+1. -/
theorem residue_at_jump (e : sigN N f = c) (a : actN N f c = b)
    (l : c < b) (u : b < N) : evalL (b+1) f + 2^c = 2^b := by
  have j := ((at_of_sigN e (l.trans u)).last l).mp (width_at_image a u).1
  have s := bit_clear u a l
  change (word f).val (b+1) < _ at s
  change (word f).val (b+1) + _ = _
  have := lifts (word f) b
  omega

/-- The deficit at any larger height retains every earlier clear bit. -/
theorem clear_deficit (a : actN N f x = r) (l : x < r) (u : r < N)
    (m : r < q) : evalL q f + 2^r < 2^q := by
  have e := bit_clear u a l
  change (word f).val (r+1) < _ at e
  change (word f).val q + _ < _
  induction q, m using Nat.le_induction with
  | base =>
    change (word f).val (r+1) + _ < _
    rw [pow_succ];omega
  | succ q _ ih =>
    have := lifts (word f) q
    rw [pow_succ]
    omega

/-- If h starts at a moved image of f and sends it to the old roof,
then h·f precedes h·h in the new table. -/
theorem split_early (rx : actN N f x = r) (bq : actN N f b = q)
    (hr : sigN N h = r) (hq : actN N h r = q) (hp : actN N h q = p)
    (lx : x < r) (lb : b < q) (rq : r < q) (u : p < N) :
    evalL (p+1) (.dot h f) < evalL (p+1) (.dot h h) := by
  have qlt : q < N := hq.symm.trans_lt ((actN_mono N h rq.le).trans_lt (hp.trans_lt u))
  apply strict_at (word h) (word f) (word h) (p+1)
  rw [(width_at_image hp u).2]
  have d := clear_deficit rx lx (rq.trans qlt) rq
  have e := bit_clear qlt bq lb
  have g : evalL (q+1) f = evalL q f := by
    have z := lifts (word f) q
    change evalL (q+1) f = evalL q f ∨ evalL (q+1) f = evalL q f + 2^q at z
    omega
  have j := residue_at_jump hr hq rq qlt
  change evalL (q+1) f < evalL (q+1) h
  omega

/-- The gap between the two classes of lifts is located exactly. -/
theorem split_order (rx : actN N f x = r) (bq : actN N f b = q)
    (hr : sigN N h = r) (hq : actN N h r = q) (hp : actN N h q = p)
    (lx : x < r) (lb : b < q) (rq : r < q) (u : p < N) :
    evalL (p+1) (.dot h f) + 2^q < 2^p ∧
    ∀ g v, sigN N g = q → actN N g q = p →
      2^p < evalL (p+1) (.dot g v) + 2^q := by
  have qp : q < p :=
    hq.symm.trans_lt ((actN_strict_active rq
      ((actN_mono N h rq.le).trans_lt (hp.trans_lt u))).trans_eq hp)
  have c : sigN N (.dot h h) = q := by rw [sigN_app,hr,hq]
  have d : actN N (.dot h h) q = p := by
    have j := actN_app N h h r
    rwa [hq,hp] at j
  have j := residue_at_jump c d qp u
  have k := split_early rx bq hr hq hp lx lb rq u
  refine ⟨by omega,fun g v gc gp => ?_⟩
  have e := residue_at_jump gc gp qp u
  have z : evalL (p+1) g ≠ 2^(p+1) := 
    (lt_of_le_of_lt ((Nat.le_add_right _ _).trans_eq e)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p))).ne
  have l := active_application_depth (b:=v) z
  have := (evalL_range (p+1) (.dot g v)).2
  omega

end LogicUnity.CrossRepo.RealizeRowSolver

#print axioms LogicUnity.CrossRepo.RealizeRowSolver.width_at_image
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.residue_at_jump
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.split_order
