import LogicUnity.CrossRepo.CodexForwardBlocks
import LogicUnity.CrossRepo.DotWitnessForkRecordBoundary

/-!
# A single cut and the last full block

Below the relative column cap a full raised layout passes exactly when
the last predecessor stays below the cut. Through 8d a crossing cannot
start inside the last block. For d = 16 this leaves two possible images
of the midpoint, with the entire status decided there.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (Triple pow_lt pow_le jump_pow Returns Scale)
open DotWitnessForkRecord (cut_exact_at_or_below_eight)
open DyadicRows (Picks)

variable {q n d i j t : ℕ} {H : Leveled} {f : (initial H).A} {L : List ℕ}

theorem Range.every_iff_tight (r : Range q d n) (H : Leveled) (wide : 3 ≤ d) :
    Every H q d n ↔ Tight H q d (winner H q d n) := by
  constructor
  · intro e i l
    have p := singleton (i:=d-1) (d:=d) (by omega) (by omega)
    exact r.down ((r.head H p).mp (e _ p (by simp))) (Nat.le_sub_one_of_lt l)
  exact fun w _ p ne => (r.all_hits H p ne).mpr fun i h => w i (p.2 i h).2

theorem Holds.tight_iff_precut (w : Holds H q d n f) (r : Frame q d)
    (wide : 8 ≤ d) (small : n < d+(d-8)+2^2059) :
    Tight H q d f ↔ (initial H).act f (2^(q+d)-1) < 2^(q+d+d) := by
  let a := d-8
  have dv : 8 ∣ a := Nat.dvd_sub (r.eight_dvd wide) (dvd_refl 8)
  have b := r.eight_dvd wide
  have src := eight_return (dvd_add (b.trans r.divides) dv)
  have dst := dvd_add (dvd_add (b.trans r.divides) b) dv
  have le : (initial H).act f (2^(q+a+1)) ≤ (initial H).act f (2^(q+d)-1) :=
    ((initial H).act_strictMono f).monotone (Nat.le_sub_one_of_lt (pow_lt (by dsimp [a];omega)))
  constructor
  · intro tight
    by_contra! high
    have eq : (initial H).act f (2^(q+a+1)) = 2^(q+d+a+1) :=
      tight (a+1) (by dsimp [a];omega)
    rw [show q+a+8=q+d by dsimp [a];omega] at src
    have cr := cross_from src (eq.trans_lt (pow_lt
      (show q+d+a+1 < q+d+d by dsimp [a];omega))) high
    rw [w.endpt,eq,show q+d+d = q+d+a+8 by dsimp [a];omega] at cr
    exact (pow_lt (show q+n < q+d+a+2^2059 by simp only [Nat.add_assoc,a];exact Nat.add_lt_add_left (by rwa [Nat.add_assoc] at small) _)).not_ge (eight_cross dst cr)
  intro h i hi
  exact w.eight_block r dv (by dsimp [a];omega) small
    ((le.trans_lt h).trans_eq (by congr 1;dsimp [a];omega)) (by dsimp [a];omega)

theorem Range.every_precut (r : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (small : n < d+(d-8)+2^2059) :
    Every H q d n ↔ (initial H).act (winner H q d n) (2^(q+d)-1) < 2^(q+d+d) :=
  (r.every_iff_tight H (by omega)).trans ((r.winner_ok H).tight_iff_precut r.toFrame wide small)

theorem Holds.tight_iff_before_last_block (w : Holds H q d n f) (r : Frame q d)
    (wide : 8 ≤ d) (small : n < d+(d-8)+2^2059) (n8 : n ≤ 8*d) (q4 : 4*d ≤ q) :
    Tight H q d f ↔ (initial H).act f (2^(q+(d-8))) < 2^(q+d+d) := by
  let a := d-8
  have dv : 8 ∣ a := Nat.dvd_sub (r.eight_dvd wide) (dvd_refl 8)
  constructor
  · intro tight
    exact (tight _ (by omega)).trans_lt (pow_lt (by omega))
  intro low i hi
  refine w.eight_block r dv (by dsimp [a];omega) small ?_ (by dsimp [a];omega)
  have b := r.eight_dvd wide
  have u : 2^3 ∣ q+a := dvd_add (b.trans r.divides) dv
  have tr := carry_triple (Scale.divides u).jump f
  change Triple _ ((initial H).act f (2^(q+a+4))) ((initial H).act f (2^(q+a+8))) at tr
  rw [show q+a+8=q+d by dsimp [a];omega,w.endpt] at tr
  have p := (initial H).act_strictMono f (pow_lt (show q+a+1 < q+a+4 by omega))
  have zy := ((initial H).act_strictMono f
    (pow_lt (show q+a+4 < q+d by dsimp [a];omega))).trans_eq w.endpt
  rw [show q+d+a+8=q+(d+d) by dsimp [a];omega]
  by_contra! large
  exact (large.trans_lt p).ne
    (cut_exact_at_or_below_eight r q4 ((pow_le (Nat.le_add_right ..)).trans (w.lower a))
      (by simpa only [a,Nat.add_assoc] using low) (large.trans p.le) zy
      (pow_le (Nat.add_le_add_left n8 q)) tr).symm

theorem Range.every_eighth_from_last (r : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (small : n < d+(d-8)+2^2059) (n8 : n ≤ 8*d) (q4 : 4*d ≤ q) :
    Every H q d n ↔ Check q d n (d-8) := by
  have eq := (r.winner_ok H).tight_iff_before_last_block r.toFrame wide small n8 q4
  rw [r.every_iff_tight H (by omega),r.check H (by omega)]
  exact ⟨fun t => t _ (by omega),fun hit => eq.mpr (hit.trans_lt (pow_lt (by omega)))⟩

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.every_precut
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.every_eighth_from_last
