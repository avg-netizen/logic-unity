import LogicUnity.CrossRepo.CodexForwardDescent
import LogicUnity.CrossRepo.DotWitnessForkRecordMidpoint

/-!
# The first raised endpoint is one triple

The same criterion decides existence of a bad candidate and actual
failure of the original least-numeral solver. It requires no auxiliary
lower source, and the width has no upper bound.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Scale pow_le pow_lt Triple triple_iff)
open GeminiWitnessForwardWindow (good_slice_above_floor_ge)
open DotWitnessForkRecord (slice_bad_bound)
open GeminiWitnessForwardFiveD (fork_d2_of_dvd)
open DotWitnessForkRecord (BadAtFour)

variable {q d N : ℕ} {h : LTerm}

def Shifted (q d : ℕ) : Prop :=
  Triple (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+4*d))

theorem Frame.exact_full (r : Frame q d) : ExactCut (2^(q+d+d)) (2^(q+4*d)) := by
  rw [Nat.add_assoc q d d,show q+4*d = q+(d+d)+(d+d) by omega]
  exact exact_square r.full_return

theorem Frame.extract_shifted (r : Frame q d)
    (wn : 2^(q+4*d) < N)
    (low : 2^(q+d) < sigN N h) (upper : sigN N h < 2^(q+d+d))
    (live : actN N h (2^(q+d+d)) = 2^(q+4*d)) : Shifted q d := by
  have room := r.room
  have rw' : 2^(q+d+d) < 2^(q+4*d) := pow_lt (by omega)
  have dv := dvd_add r.divides (dvd_refl d)
  have ex : ExactCut (2^(q+d+d)) (2^(q+4*d)) := r.exact_full
  obtain ⟨k,e⟩ := r.gap
  cases k with
  | zero => rw [e,pow_zero] at room;omega
  | succ k =>
    have half : d/2 = 2^k := by rw [e,pow_succ];omega
    unfold Shifted
    rw [half]
    generalize q+d = p at ex rw' dv low upper live ⊢
    rw [e] at ex rw' dv upper live wn ⊢
    obtain ⟨c,bc,cr,t⟩ := ex.inner (Nat.two_pow_pos _) dv rw' wn low upper live
    exact ex.mid (Nat.two_pow_pos _) dv rw' bc cr t

theorem Range.candidate_iff_shifted (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) :
    (∃ x, Fits q d (4*d) x ∧ ¬ Base q d (d-1) x) ↔ Shifted q d := by
  rw [r.offset_iff H (by omega)]
  have mr : 2^(q+d+d/2) < 2^(q+d+d) := pow_lt (by omega)
  have rn := (pow_lt (show q+d+d < q+4*d by omega)).trans (Nat.lt_succ_self _)
  constructor
  · rintro ⟨h,lo,hi,e⟩
    exact r.toFrame.extract_shifted (Nat.lt_succ_self _) ((pow_lt (by omega)).trans lo)
      (hi.trans_lt (pow_lt (by omega))) e
  intro t
  obtain ⟨h,c,_,e⟩ := (triple_iff (mr.trans rn) rn (Nat.lt_succ_self _)).mp t
  exact ⟨h,(pow_lt (by omega)).trans_eq c.symm,c.trans_le (pow_le (by omega)),e⟩

theorem Range.bad_iff_shifted (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) :
    BadAtFour q d ↔ Shifted q d := by
  constructor
  · rintro ⟨i,l,x,s,bad⟩
    obtain ⟨h,lo,hi,e⟩ := (r.offset_iff H l).mp ⟨x,s,bad⟩
    exact r.toFrame.extract_shifted (Nat.lt_succ_self _) ((pow_lt (by omega)).trans lo)
      (hi.trans_lt (pow_lt (by omega))) e
  exact fun t => ⟨d-1,by omega,(r.candidate_iff_shifted H wide).mpr t⟩

theorem Range.every_of_no_shifted (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (no : ¬Shifted q d) : Every H q d (4*d) := by
  apply (r.arithmetic_all H (by omega)).mpr
  exact fun x s => ⟨x,le_rfl,s,Classical.byContradiction fun b =>
    no ((r.candidate_iff_shifted H wide).mp ⟨x,s,b⟩)⟩

/-- A second source below the midpoint excludes *all* interior
offsets under exactness, including offsets that are not triples. -/
theorem ExactCut.no_inner {p k c W L : ℕ}
    (ex : ExactCut (2^(p+2^(k+1))) W L)
    (lp : L < 2^p) (dv : 2^(k+1) ∣ p) (rw' : 2^(p+2^(k+1)) < W) (wn : W < N)
    (bc : 2^p < c) (cm : c < 2^(p+2^k))
    (second : Triple c (2^(p+2^k)) (2^(p+2^(k+1))))
    (low : 2^p < sigN N h) (upper : sigN N h < 2^(p+2^(k+1)))
    (live : actN N h (2^(p+2^(k+1))) = W) : False := by
  obtain ⟨a,ba,ar,t⟩ := ex.inner lp dv rw' wn low upper live
  have tr := ex.mid lp dv rw' ba ar t
  have mr : 2^(p+2^k) < 2^(p+2^(k+1)) :=
    pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self _)) _)
  have v := tr.back rw' second cm mr le_rfl
  exact cm.not_ge (ex.mid_le rw' lp (bc.trans cm) mr
    (Scale.divides dv).jump bc (cm.trans mr) v)

theorem Frame.upper_eight {a : ℕ} (r : Frame q d)
    (dv : 8 ∣ a) (e : q+d+d = a+8) (wn : 2^(q+4*d) < N)
    (low : 2^a < sigN N h) (upper : sigN N h < 2^(q+d+d))
    (live : actN N h (2^(q+d+d)) = 2^(q+4*d)) : False := by
  have ex : ExactCut (2^(q+d+d)) (2^(q+4*d)) := r.exact_full
  have rw' : 2^(q+d+d) < 2^(q+4*d) := pow_lt (by have := r.room;omega)
  rw [e] at ex rw' upper live
  have second : Triple (2^(a+2)) (2^(a+4)) (2^(a+8)) := fork_d2_of_dvd dv
  exact ex.no_inner (k:=2) (Nat.two_pow_pos _) dv rw' wn (pow_lt (by omega)) (pow_lt (by omega))
    second low upper live

variable {x y i : ℕ}

theorem Frame.four_residue (r : Frame q d) (wide : 4 ≤ d)
    (last : d ≤ i+8) (s : Fits q d (4*d) y) (good : Base q d i y) :
    2^(2^(q+d+d)) ∣ y - seed q d := by
  by_contra ndvd
  let h := shiftWord (y - seed q d - 1)
  obtain ⟨lo,hi,endpt⟩ := r.offset_dvd (z:=2^(q+4*d)) s good ndvd
    (pow_le (by omega)) le_rfl
  have live : actN (2^(q+4*d)+1) h (2^(q+d+d)) = 2^(q+4*d) := by
    apply le_antisymm (Nat.le_of_lt_succ endpt)
    rw [Nat.add_assoc q d d] at hi endpt
    have g := r.full_return.band h (actN_fix ((Nat.two_pow_pos _).trans lo)) hi endpt
    rw [show q+(d+d)+(d+d)=q+4*d by omega,←Nat.add_assoc q d d] at g
    exact g
  have dv : 8 ∣ q+d+d-8 := Nat.dvd_sub (r.cut_aligned wide) (dvd_refl _)
  exact r.upper_eight dv (by omega) (Nat.lt_succ_self _)
    ((pow_le (by omega)).trans_lt lo) hi live

theorem Range.four_compare (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (last : d ≤ i+8) (ih : i < d)
    (sx : Fits q d (4*d) x) (bad : ¬ Base q d i x)
    (sy : Fits q d (4*d) y) (good : Base q d i y) :
    x < 2^(2^(q+d+d)) ∧ 2^(2^(q+d+d)) + seed q d ≤ y ∧ x < y := by
  have b := slice_bad_bound H r ih sx bad
  rw [←Nat.add_assoc q d d] at b
  have lo : x < 2^(2^(q+d+d)) := b.trans_le (Nat.sub_le ..)
  have dvd := r.toFrame.four_residue wide last sy good
  have major := good_slice_above_floor_ge r H
    (pow_lt (show q+(d+d)<q+4*d by omega)) sy good
  have hi := (Nat.le_of_dvd (by have := Nat.two_pow_pos (2^(q+d+i)+1);omega) dvd)
  exact ⟨lo,by omega,by omega⟩

theorem Range.four_iff_shifted (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) :
    ¬ Every H q d (4*d) ↔ Shifted q d := by
  constructor
  · exact fun h => Classical.byContradiction fun no => h (r.every_of_no_shifted H wide no)
  intro t every
  obtain ⟨x,s,b⟩ := (r.candidate_iff_shifted H wide).mpr t
  obtain ⟨y,l,sy,good⟩ := (r.arithmetic_all H (by omega)).mp every x s
  exact (r.four_compare H wide (by omega) (by omega) s b sy good).2.2.not_ge l

theorem Range.shifted_failure (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (t : Shifted q d) :
    ¬ DyadicTests.Universal H := by
  intro all
  exact (r.four_iff_shifted H wide).mpr t fun L p ne =>
    all _ _ (r.step H p ne) _ (r.front H L)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.bad_iff_shifted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.every_of_no_shifted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.four_iff_shifted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.shifted_failure
