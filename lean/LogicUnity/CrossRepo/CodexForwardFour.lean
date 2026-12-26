import LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059

/-!
# A relative column bound for raised gap four

Retain the first gap in the last application of the column bound.
The resulting estimate depends only on the difference in exponents.
It still applies when q is larger than the old absolute bound. The
proof uses the full crossing from the original holds lemma.
-/

namespace LogicUnity.CrossRepo.RoadMixedMinima

open RealizeTapePointwise

theorem Chain.relative_column {c e a u n z : ℕ} (h : Chain a u n z)
    (t : Triple c e a) (w : Quad c e a u)
    (ce : c < e) (ea : e < a) (au : a < u) :
    c + tower (C2 (2^n)) * (e-c) ≤ z :=
  (double_chain t ce ea ((quad_chain w ce ea au h).column t ce ea)).count

end LogicUnity.CrossRepo.RoadMixedMinima

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (Triple pow_lt pow_le exp_lt exp_le tower)
open RoadMixedMinima (Chain C2)
open GeminiWitnessForwardD4Tower2059 (quad_zero_pow triple_q1_q2_q8)
open GeminiWitnessForwardFiveD (fork_d2_of_dvd)

variable {q n y z c : ℕ} {H : Leveled} {f : (initial H).A}

theorem four_column (dv : 8 ∣ q) (hy : 2^(q+8) ≤ y)
    (yz : y < z) (tr : Triple (2^(q+1)) y z) :
    2^(q+2^2059) ≤ z := by
  have dv' := (show 4 ∣ 8 by decide).trans dv
  have p := pow_lt (show q+1 < q+2 by omega)
  have r := pow_lt (show q+2 < q+8 by omega)
  have h : Chain (2^(q+1)) (2^(q+2)) 2 z :=
    .snoc (.snoc (.nil p) (r.trans_le hy) ((triple_q1_q2_q8 dv).raise p r hy)) yz tr
  have b := h.relative_column (RealizeTapePointwise.jump_pow q) (quad_zero_pow dv')
    (Nat.two_pow_pos q) (pow_lt (Nat.lt_succ_self _)) p
  rw [Nat.zero_add,Nat.sub_zero,show C2 (2^2) = 2059 by decide,tower,Nat.mul_comm,←pow_add] at b
  exact b

theorem four_cross (dv : 8 ∣ q) (h : Cross (2^(q+4)) (2^(q+8)) z) :
    2^(q+2^2059) ≤ z := by
  obtain ⟨c,l,u,y,hy,yz,t⟩ := h
  have lo : 2^c.log2 ≤ c := Nat.log2_self_le ((Nat.two_pow_pos _).trans_le l).ne'
  have hi : c < 2^(c.log2+1) := Nat.lt_log2_self
  have upper := exp_lt (lo.trans_lt u)
  have lower := exp_lt (l.trans_lt hi)
  have t' := t.back_interval (dvd_refl _) lo (by rw [←Nat.mul_two,←pow_succ];exact hi)
    (by rw [←Nat.mul_two,←pow_succ];exact (pow_le upper).trans hy) yz
  have d : 2^2 ∣ q+4 := dvd_add ((by decide : 2^2 ∣ 8).trans dv) (dvd_refl _)
  have t4 := t'.back_exp d (by omega) (by omega) hy yz
  have t2 : Triple (2^(q+2)) (2^(q+4)) (2^(q+8)) := fork_d2_of_dvd dv
  have t2' := t4.back yz t2 (pow_lt (by omega)) (pow_lt (by omega)) hy
  exact four_column dv hy yz (t2'.back yz (triple_q1_q2_q8 dv)
    (pow_lt (by omega)) (pow_lt (by omega)) hy)

/-- No upper bound on q is needed. -/
theorem four_tight (r : Range q 4 n) (w : Holds H q 4 n f) (small : n < 2^2059) :
    Tight H q 4 f := by
  by_contra bad
  exact (pow_lt (Nat.add_lt_add_left small q)).not_ge
    (four_cross r.toFrame.aligned (w.cross r.toFrame bad))

theorem four_every (r : Range q 4 n) (H : Leveled) (small : n < 2^2059) :
    Every H q 4 n := by
  have tight := four_tight r (r.winner_ok H) small
  exact fun L pr ne => (r.all_hits H pr ne).mpr fun i m => tight i (pr.2 i m).2

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.four_cross
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.four_every
