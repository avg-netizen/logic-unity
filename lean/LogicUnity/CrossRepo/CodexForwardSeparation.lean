import LogicUnity.CrossRepo.CodexForwardRun
import LogicUnity.CrossRepo.GeminiWitnessForwardWindow

/-!
# A good numeral lies in the seed class modulo the entire cut

Write a good numeral as x+v, where v is the seed and x is divisible
by the known modulus at the last requested index. If x does not vanish
modulo the full cut, its critical point lies in the seven-level band.
Its action sends the cut to the cap. The consecutive-run lemma then
sends the last source to the cap in row x+v as well, contradicting the
literal last cell required of a solution.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Returns pow_le pow_lt exp_le numeral_at)
open GeminiWitnessForwardWindow (good_slice_above_floor_ge)
open GeminiWitnessForwardBand (slice_residue_eq_seed_iff)

variable {a q d i z y x : ℕ}

theorem Frame.cut_aligned (r : Frame q d) (wide : 4 ≤ d) : 8 ∣ q+d+d := by
  have dv : 8 ∣ d+d := by
    obtain ⟨k,e⟩ := r.gap
    rw [e,←Nat.mul_two,←pow_succ]
    rw [e] at wide
    exact pow_dvd_pow 2 (Nat.succ_le_succ (exp_le (i:=2) wide))
  rw [Nat.add_assoc]
  exact dvd_add (dv.trans r.aligned) dv

theorem seed_blocked (r : Frame q d) (eq : q+d+d = a+8) (dv : 8 ∣ a)
    (floor : 2^(q+d+d) ≤ z) (cap : z < 2^(a+2^2059))
    (inside : a+1 ≤ q+d+i) (ih : i < d) (small : 2^(2^(q+d+i)+1) ∣ x) (big : ¬ 2^(2^(q+d+d)) ∣ x)
    (size : x + seed q d < 2^z) :
    RealizeTapePointwise.Width.Hit (z+1) (x + seed q d) (2^(q+d)) := by
  let N := z+1
  let B := 2^(q+d)
  let R := 2^(q+d+d)
  let v := seed q d
  let h := shiftWord (x-1)
  have AB : 2^q < B := pow_lt (by have := r.room;omega)
  have BR : B < R := pow_lt (by have := r.room;omega)
  have bn : B ≤ N := BR.le.trans (floor.trans (Nat.le_succ _))
  have rn : R < N := Nat.lt_succ_of_le floor
  have xp : 0 < x := Nat.pos_of_ne_zero (by rintro rfl;exact big (dvd_zero _))
  have xn := size.trans (pow_lt (Nat.lt_succ_self z))
  have ev : evalL N h = x := numeral_at xp ((Nat.le_add_right ..).trans xn.le)
  have up : sigN N h < R := by
    apply lt_of_not_ge
    rwa [sigN_at_table _ rn.le,ev]
  have ca : 2^(q+d+i) < R := pow_lt (by omega)
  have lo : 2^(q+d+i) < sigN N h :=
    (sigN_at_table h (ca.trans rn)).mpr (by rw [ev];exact small)
  have hr : actN N h R = N := by
    dsimp [R] at up rn ⊢
    rw [eq] at up rn ⊢
    exact upper_cut_dead dv rn cap ((pow_le inside).trans_lt lo) up
  have bx : B ≤ 2^(q+d+i) := pow_le (Nat.le_add_right ..)
  have fixB : actN N h B = B := actN_fix (bx.trans_lt lo)
  have dvB : 2^B ∣ x := by rw [←ev]; exact (sigN_at_table h bn).mp (bx.trans lo.le)
  have vp : 0 < v := Nat.sub_pos_of_lt (pow_lt AB)
  have vs : v+1 < 2^B := by
    have t : 1 < 2^(2^q) := Nat.one_lt_two_pow (Nat.two_pow_pos _).ne'
    have l := pow_lt AB
    unfold v seed
    change _ < 2^(2^(q+d))
    dsimp [B] at l
    omega
  exact (block_run bn ev fixB hr
    (fun _ kp ks => band_before r.source rn.le kp ks) dvB vp vs xn).2

theorem Slice.full_residue (s : Slice q d z y) (r : Frame q d) (wide : 4 ≤ d)
    (floor : 2^(q+d+d) ≤ z) (cap : z < 2^(q+d+d-8+2^2059))
    (last : d ≤ i+7) (ih : i < d) (good : Base q d i y) :
    2^(2^(q+d+d)) ∣ y - seed q d := by
  let a := q+d+d-8
  have eq : q+d+d=a+8 := by dsimp [a];omega
  have dv : 8 ∣ a := Nat.dvd_sub (r.cut_aligned wide) (dvd_refl _)
  let M := 2^(2^(q+d+i)+1)
  have res : PositiveResidue M y = seed q d :=
    (slice_residue_eq_seed_iff (by omega)).mpr good
  have split : y = M*((y-1)/M) + seed q d := by
    rw [←res]
    have e := Nat.div_add_mod (y-1) M
    have := s.1
    unfold PositiveResidue
    omega
  have sub : y - seed q d = M*((y-1)/M) := by omega
  by_contra big
  have hit := seed_blocked r eq dv floor cap (i:=i) (by omega) ih
    (by rw [sub];exact dvd_mul_right ..) big
    (by rw [sub,←split];exact s.2.1)
  rw [sub,←split] at hit
  have c := s.2.2.2
  exact (pow_lt (Nat.lt_succ_self z)).ne (c.symm.trans hit)

theorem Slice.good_above_cut (s : Slice q d z y) (r : Range q d x) (H : Leveled)
    (wide : 4 ≤ d) (floor : 2^(q+d+d) < z) (cap : z < 2^(q+d+d-8+2^2059))
    (last : d ≤ i+7) (ih : i < d) (good : Base q d i y) :
    2^(2^(q+d+d)) + seed q d ≤ y := by
  have dvd := s.full_residue r.toFrame wide floor.le cap last ih good
  have major := good_slice_above_floor_ge r H
    (by rwa [←Nat.add_assoc] : 2^(q+(d+d)) < z) s good
  exact (Nat.add_le_add_right
    (Nat.le_of_dvd (by have := Nat.two_pow_pos (2^(q+d+i)+1);omega) dvd) (seed q d)).trans_eq
    (Nat.sub_add_cancel ((Nat.le_add_right ..).trans major))

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Slice.full_residue
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Slice.good_above_cut
