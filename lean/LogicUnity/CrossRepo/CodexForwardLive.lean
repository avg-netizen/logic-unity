import LogicUnity.CrossRepo.CodexForwardDecision

/-!
# Subtracting the seed from a small candidate

Every bad candidate at the first endpoint has a unique positive
offset from the seed. Its first discrepant test bounds the critical
point of that offset. The consecutive run ensures that the offset
has a live image of the cut. The band price pins this image exactly.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Returns Scale pow_le pow_lt exp_le numeral_at)
open RealizeTapePointwise.Width (In red red_eq)
open GeminiWitnessForwardBand (slice_residue_eq_seed_iff)
open DotWitnessForkRecord (slice_bad_bound)

variable {q d i j x y z : ℕ}

theorem Frame.full_return (r : Frame q d) : Returns (2^(q+(d+d))) (2^q) := by
  obtain ⟨k,e⟩ := r.gap
  have s : 2^(k+1) = d+d := by rw [pow_succ,e,Nat.mul_two]
  have dv : 2^(k+1) ∣ q := by rw [s];exact r.aligned
  simpa only [s] using (Scale.divides dv).returns

theorem Frame.seed_size (r : Frame q d) :
    0 < seed q d ∧ seed q d + 1 < 2^(2^(q+d)) := by
  have u := pow_lt (pow_lt (show q < q+d by have := r.room;omega))
  have b : 1 < 2^(2^q) := Nat.one_lt_two_pow (Nat.two_pow_pos _).ne'
  unfold seed
  omega

theorem Frame.offset_dvd (r : Frame q d) (s : Slice q d z x)
    (good : Base q d i x) {k : ℕ} (ndvd : ¬ 2^k ∣ x-seed q d)
    (room : 2^(q+d+d) ≤ z) (jv : k ≤ 2^(q+d+d)) :
    let h := shiftWord (x - seed q d - 1)
    2^(q+d+i) < sigN (z+1) h ∧ sigN (z+1) h < k ∧
      actN (z+1) h (2^(q+d+d)) < z+1 := by
  intro h
  let B := 2^(q+d)
  let R := 2^(q+d+d)
  let M := 2^(2^(q+d+i)+1)
  have b : B < R := pow_lt (by have := r.room;omega)
  have rn : R < z+1 := Nat.lt_succ_of_le room
  have bn := (b.trans rn).le
  have sr := r.seed_size
  have eq : PositiveResidue M x = seed q d :=
    (slice_residue_eq_seed_iff r.room).mpr good
  have split : x = M*((x-1)/M)+seed q d := by
    rw [←eq]
    have t := Nat.div_add_mod (x-1) M
    have := s.1
    unfold PositiveResidue
    omega
  have sx : seed q d ≤ x := by omega
  have dvd : M ∣ x-seed q d := by
    rw [show x-seed q d = M*((x-1)/M) by omega]
    exact dvd_mul_right ..
  have pos : 0 < x-seed q d := Nat.pos_of_ne_zero (by
    intro e
    apply ndvd
    rw [e];exact dvd_zero _)
  have xn := s.2.1.trans (pow_lt (Nat.lt_succ_self _))
  have ev : evalL (z+1) h = x-seed q d := numeral_at pos ((Nat.sub_le ..).trans xn.le)
  have upper : sigN (z+1) h < k := by
    apply lt_of_not_ge
    rw [sigN_at_table h (jv.trans rn.le),ev]
    exact ndvd
  have leij : 2^(q+d+i) < k := by
    by_contra! gt
    exact ndvd ((pow_dvd_pow 2 (gt.trans (Nat.le_succ _))).trans dvd)
  have lower : 2^(q+d+i) < sigN (z+1) h := by
    apply (sigN_at_table h ((leij.trans_le jv).trans rn)).mpr
    rwa [ev]
  refine ⟨lower,upper,lt_of_le_of_ne (sigN_le _ _) ?_⟩
  intro dead
  have hB : B < sigN (z+1) h := (pow_le (Nat.le_add_right ..)).trans_lt lower
  have dd : 2^B ∣ x-seed q d := by rw [←ev];exact (sigN_at_table h bn).mp hB.le
  have hit := (block_run bn ev (actN_fix hB) dead
    (fun _ kp ks => band_before r.source rn.le kp ks) dd sr.1 sr.2
    (by rwa [Nat.sub_add_cancel sx])).2
  rw [Nat.sub_add_cancel sx] at hit
  exact (pow_lt (Nat.lt_succ_self z)).ne (s.2.2.2.symm.trans hit)

theorem Frame.offset (r : Frame q d) (s : Slice q d z x)
    (good : Base q d i x) (bad : ¬ Base q d j x)
    (room : 2^(q+d+d) ≤ z) (jv : j < d) :
    let h := shiftWord (x - seed q d - 1)
    2^(q+d+i) < sigN (z+1) h ∧ sigN (z+1) h ≤ 2^(q+d+j) ∧
      actN (z+1) h (2^(q+d+d)) < z+1 := by
  have sr := r.seed_size
  have sx : seed q d ≤ x := by
    rw [←(slice_residue_eq_seed_iff r.room).mpr good]
    unfold PositiveResidue
    exact Nat.succ_le_of_lt ((Nat.mod_le _ _).trans_lt (Nat.pred_lt s.1.ne'))
  have ndvd : ¬ 2^(2^(q+d+j)+1) ∣ x-seed q d := by
    intro div
    have m : x ≡ seed q d [MOD 2^(2^(q+d+j)+1)] := by
      have u := (Nat.modEq_zero_iff_dvd.mpr div).add_right (seed q d)
      rwa [Nat.sub_add_cancel sx,Nat.zero_add] at u
    have le : seed q d ≤ 2^(2^(q+d+j)+1) :=
      (Nat.le_of_lt sr.2).trans' (Nat.le_succ _)
        |>.trans (pow_le ((pow_le (Nat.le_add_right ..)).trans (Nat.le_succ _)))
    exact bad ((slice_residue_eq_seed_iff r.room).mp
      ((red_eq s.1 sr.1 m).trans (positiveResidue_identity sr.1 le)))
  obtain ⟨lo,hi,e⟩ := r.offset_dvd s good ndvd room (pow_lt (by omega))
  exact ⟨lo,Nat.le_of_lt_succ hi,e⟩

theorem Range.offset_live (r : Range q d (4*d)) (s : Fits q d (4*d) x)
    (good : Base q d i x) (bad : ¬ Base q d j x) (jv : j < d) :
    let Z := 2^(q+4*d)
    ∃ h, 2^(q+d+i) < sigN (Z+1) h ∧ sigN (Z+1) h ≤ 2^(q+d+j) ∧
      actN (Z+1) h (2^(q+d+d)) = Z := by
  intro Z
  let h := shiftWord (x-seed q d-1)
  obtain ⟨l,u,endpt⟩ := r.toFrame.offset (z:=Z) s good bad
    (pow_le (by omega)) jv
  refine ⟨h,l,u,le_antisymm (Nat.le_of_lt_succ endpt) ?_⟩
  have up := u.trans_lt (pow_lt (show q+d+j < q+d+d by omega))
  rw [Nat.add_assoc q d d] at up endpt
  have g := r.toFrame.full_return.band h (actN_fix ((Nat.two_pow_pos _).trans l)) up endpt
  rw [show q+(d+d)+(d+d)=q+4*d by omega,←Nat.add_assoc q d d] at g
  exact g

open AppFiniteSourceSupply AppRibbonCopy RealizeAbstractTables RealizeFiniteOrbits
open RealizeQiUniversality

/-- A live offset acts on every ideal reply by ordinary application.
The lower bound on its critical point protects the prescribed pins. -/
theorem Range.affordable_action {n : ℕ} (r : Range q d n) (H : Leveled) {h : LTerm}
    (low : 2^(q+d+1) < sigN (2^(q+n)+1) h)
    (endpt : actN (2^(q+n)+1) h (2^(q+d+d)) = 2^(q+n)) :
    let N := 2^(q+n)+1
    ∃ w, Holds H q d n (term (initial H) (root H) w) ∧
      ∀ i < d, actN N w (2^(q+i)) = actN N h (2^(q+d+i)) := by
  intro N
  have floor := r.bottom
  let v := selected q d (d+d)
  have seedAction := r.floor.winner_ok H
  have seedTight := seedAction.twice r.toFrame (by omega)
  have b := r.room
  have live (i) (l : i ≤ d) : 2^(q+d+i) < N := Nat.lt_succ_of_le (pow_le (by omega))
  have image (i) (l : i ≤ d) : actN N v (2^(q+i)) = 2^(q+d+i) := by
    apply (finite_image H ((pow_le (by omega : q+i ≤ q+d+i)).trans (live i l).le)
      (live i l)).mpr
    rcases l.eq_or_lt with rfl|u
    · rw [Nat.add_assoc];exact seedAction.endpt
    exact seedTight i u
  have map (i) (l : i ≤ d) :
      actN N (.dot h v) (2^(q+i)) = actN N h (2^(q+d+i)) := by
    have e := actN_app N h v (2^(q+i))
    rwa [actN_fix ((pow_lt (show q+i<q+d+1 by omega)).trans low),image _ l] at e
  exact ⟨.dot h v,(r.word H).mpr
    ⟨dot_base low (seedAction.residue r.toFrame (seedTight 1 r.room)),
      (map d le_rfl).trans endpt⟩,fun i l => map i l.le⟩

theorem Range.offset_action (r : Range q d (4*d)) (H : Leveled) {h : LTerm}
    (low : 2^(q+d+1) < sigN (2^(q+4*d)+1) h)
    (endpt : actN (2^(q+4*d)+1) h (2^(q+d+d)) = 2^(q+4*d)) :
    let N := 2^(q+4*d)+1
    ∃ w, Holds H q d (4*d) (term (initial H) (root H) w) ∧
      ∀ i < d, actN N w (2^(q+i)) = actN N h (2^(q+d+i)) :=
  r.affordable_action H low endpt

theorem Range.offset_iff (r : Range q d (4*d)) (H : Leveled)
    (jv : j < d) :
    (∃ x, Fits q d (4*d) x ∧ ¬ Base q d j x) ↔
      ∃ h, 2^(q+d+1) < sigN (2^(q+4*d)+1) h ∧
        sigN (2^(q+4*d)+1) h ≤ 2^(q+d+j) ∧
        actN (2^(q+4*d)+1) h (2^(q+d+d)) = 2^(q+4*d) := by
  constructor
  · rintro ⟨x,s,bad⟩
    exact r.offset_live s s.2.2.1 bad jv
  rintro ⟨h,lo,hi,u⟩
  obtain ⟨w,a,e⟩ := r.offset_action H lo u
  refine ⟨_,(r.fits H).mp a,?_⟩
  have l : 2^(q+d+j) < 2^(q+4*d)+1 := Nat.lt_succ_of_le (pow_le (by omega))
  rw [r.image_iff H jv l ((r.word H).mp a).1,e j jv]
  exact (AppFiniteSourceSupply.moves_active hi l).ne'

theorem Range.four_iff_offset (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (small : q+4*d < q+d+d-8+2^2059) :
    ¬ Every H q d (4*d) ↔
      ∃ h, 2^(q+d+1) < sigN (2^(q+4*d)+1) h ∧
        sigN (2^(q+4*d)+1) h ≤ 2^(q+d+(d-1)) ∧
        actN (2^(q+4*d)+1) h (2^(q+d+d)) = 2^(q+4*d) := by
  rw [r.every_four_iff_all H wide small,←r.offset_iff H (by omega)]
  push Not
  rfl

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.offset_live
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.offset_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.four_iff_offset
