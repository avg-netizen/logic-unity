import LogicUnity.CrossRepo.CodexForwardEndpoint

/-!
# Across the whole raised band through eight widths

A non-tight answer at any endpoint through 8d is equivalent to
a single shifted triple. At every matching numeral the last eight
possible requests all agree, and a pass is equivalent to having
the seed residue modulo the entire cut.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Scale pow_le pow_lt exp_le Triple triple_iff)
open RealizeTapePointwise.Width (red_eq)
open DotWitnessForkRecord (cut_exact_at_or_below_eight)
open GeminiWitnessForwardBand (slice_residue_eq_seed_iff)
open GeminiWitnessForwardFiveD (fork_d2_of_dvd)

variable {p q n d i x z R W N : ℕ} {h : LTerm}

theorem ExactCut.extract {L : ℕ} (ex : ExactCut (2^(p+d)) W L)
    (lp : L < 2^p) (gap : ∃ k : ℕ, d = 2^k) (dv : d ∣ p) (room : 2 ≤ d)
    (rw' : 2^(p+d) < W) (wn : W < N) (low : 2^p < sigN N h)
    (upper : sigN N h < 2^(p+d)) (live : actN N h (2^(p+d)) = W) :
    Triple (2^(p+d/2)) (2^(p+d)) W := by
  obtain ⟨k,e⟩ := gap
  cases k with
  | zero => rw [e,pow_zero] at room;omega
  | succ k =>
    have half : d/2 = 2^k := by rw [e,pow_succ];omega
    rw [half]
    rw [e] at ex rw' dv upper live ⊢
    obtain ⟨c,bc,cr,t⟩ := ex.inner lp dv rw' wn low upper live
    exact ex.mid lp dv rw' bc cr t

theorem Frame.band_live (r : Frame q d)
    (low : 2^(q+d) < sigN N h) (upper : sigN N h < 2^(q+d+d))
    (live : actN N h (2^(q+d+d)) < N) :
    2^(q+4*d) ≤ actN N h (2^(q+d+d)) := by
  rw [Nat.add_assoc q d d] at upper live ⊢
  rw [show q+4*d=q+(d+d)+(d+d) by omega]
  exact r.full_return.band h (actN_fix ((Nat.two_pow_pos _).trans low)) upper live

theorem Frame.exact_eight (r : Frame q d) (q4 : 4*d ≤ q)
    (bound : W ≤ 2^(q+8*d)) : ExactCut (2^(q+d+d)) W (2^(q+d)-1) := by
  intro c y cp cr ry yw t
  rw [Nat.add_assoc q d d] at cr ry ⊢
  exact cut_exact_at_or_below_eight r q4 (by omega) cr ry yw bound t

/-- The left hand side quantifies over all matching numerals.
The right hand side is a single triple with specified vertices. -/
theorem Range.bad_window_iff (r : Range q d n) (H : Leveled)
    (wide : 4 ≤ d) (n8 : n ≤ 8*d) :
    (∃ i < d, ∃ x, Fits q d n x ∧ ¬ Base q d i x) ↔
      Triple (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+n)) := by
  have floor := r.bottom
  have roof := r.top
  constructor
  · rintro ⟨i,l,x,s,bad⟩
    let h := shiftWord (x-seed q d-1)
    let W := actN (2^(q+n)+1) h (2^(q+d+d))
    obtain ⟨lo,hi,live⟩ := r.toFrame.offset (z:=2^(q+n)) s s.2.2.1 bad
      (pow_le (by omega)) l
    have low : 2^(q+d) < sigN (2^(q+n)+1) h := (pow_lt (by omega)).trans lo
    have up : sigN (2^(q+n)+1) h < 2^(q+d+d) := hi.trans_lt (pow_lt (by omega))
    have wz : W ≤ 2^(q+n) := Nat.le_of_lt_succ live
    have cost : 2^(q+4*d) ≤ W := r.toFrame.band_live low up live
    have rW := (pow_lt (show q+d+d < q+4*d by omega)).trans_le cost
    have q4 : 4*d ≤ q := by have := exp_le (cost.trans wz);omega
    have ex : ExactCut (2^(q+d+d)) W (2^(q+d)-1) :=
      r.toFrame.exact_eight q4 (wz.trans (pow_le (by omega)))
    have tr := ex.extract (Nat.pred_lt (Nat.two_pow_pos _).ne') r.gap
      (dvd_add r.toFrame.divides (dvd_refl _)) r.room rW live low up rfl
    exact tr.raise (pow_lt (by omega)) rW wz
  intro t
  have high : 2^(q+d+d) < 2^(q+n) := by
    rcases (show q+d+d ≤ q+n by omega).eq_or_lt with e|g
    · rw [←e] at t
      have u := RealizeTapeGaps.triple (pow_lt (show q+d+d/2 < q+d+d by omega)) t
      have := pow_lt (show q+d+d/2 < q+d+d by omega)
      omega
    exact pow_lt g
  rw [Nat.add_assoc q d d] at high t
  obtain ⟨x,s,_,br,_⟩ := r.split H le_rfl high (by omega) (by omega) t
  exact ⟨_,by omega,x,s,br.2⟩

theorem Range.every_window (r : Range q d n) (H : Leveled)
    (wide : 4 ≤ d) (n8 : n ≤ 8*d)
    (no : ¬Triple (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+n))) :
    Every H q d n := by
  apply (r.arithmetic_all H (by omega)).mpr
  intro x s
  exact ⟨x,le_rfl,s,Classical.byContradiction fun b =>
    no ((r.bad_window_iff H wide n8).mp ⟨_,by omega,x,s,b⟩)⟩

theorem Range.window_residue (r : Range q d n) (wide : 8 ≤ d) (n8 : n ≤ 8*d)
    (last : d ≤ i+8) (ih : i < d) (s : Fits q d n x) :
    Base q d i x ↔ 2^(2^(q+d+d)) ∣ x-seed q d := by
  have floor := r.bottom
  have roof := r.top
  constructor
  · intro good
    by_contra ndvd
    let h := shiftWord (x-seed q d-1)
    let W := actN (2^(q+n)+1) h (2^(q+d+d))
    obtain ⟨lo,hi,live⟩ := r.toFrame.offset_dvd (z:=2^(q+n)) s good ndvd
      (pow_le (by omega)) le_rfl
    have low : 2^(q+d) < sigN (2^(q+n)+1) h := (pow_le (by omega)).trans_lt lo
    have wz : W ≤ 2^(q+n) := Nat.le_of_lt_succ live
    have cost : 2^(q+4*d) ≤ W := r.toFrame.band_live low hi live
    have rW := (pow_lt (show q+d+d < q+4*d by omega)).trans_le cost
    have q4 : 4*d ≤ q := by have := exp_le (cost.trans wz);omega
    have ex : ExactCut (2^(q+d+d)) W (2^(q+d)-1) :=
      r.toFrame.exact_eight q4 (wz.trans (pow_le (by omega)))
    let a := q+d+d-8
    have dv : 8 ∣ a := Nat.dvd_sub (r.toFrame.cut_aligned (by omega)) (dvd_refl _)
    have eq : q+d+d = a+8 := by dsimp [a];omega
    have e : actN (2^(q+n)+1) h (2^(q+d+d)) = W := rfl
    have second : Triple (2^(a+2)) (2^(a+4)) (2^(a+8)) := fork_d2_of_dvd dv
    have bp : 2^(q+d)-1 < 2^a :=
      (Nat.pred_lt (Nat.two_pow_pos _).ne').trans_le (pow_le (by omega))
    rw [eq] at ex rW hi e
    exact ex.no_inner (k:=2) bp dv rW live (pow_lt (by omega)) (pow_lt (by omega))
      second ((pow_le (by omega)).trans_lt lo) hi e
  intro dvd
  have sr := r.toFrame.seed_size
  have sx : seed q d ≤ x := by
    rw [←(slice_residue_eq_seed_iff r.room).mpr s.2.2.1]
    unfold PositiveResidue
    exact Nat.succ_le_of_lt ((Nat.mod_le _ _).trans_lt (Nat.pred_lt s.1.ne'))
  have div := (pow_dvd_pow 2 (show 2^(q+d+i)+1 ≤ 2^(q+d+d) from
    pow_lt (by omega))).trans dvd
  have m := (Nat.modEq_zero_iff_dvd.mpr div).add_right (seed q d)
  rw [Nat.sub_add_cancel sx,Nat.zero_add] at m
  have le : seed q d ≤ 2^(2^(q+d+i)+1) :=
    (Nat.le_of_lt sr.2).trans' (Nat.le_succ _)
      |>.trans (pow_le ((pow_le (Nat.le_add_right ..)).trans (Nat.le_succ _)))
  exact (slice_residue_eq_seed_iff r.room).mp
    ((red_eq s.1 sr.1 m).trans (positiveResidue_identity sr.1 le))

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.bad_window_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.every_window
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.window_residue
