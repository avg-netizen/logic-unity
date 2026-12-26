import LogicUnity.CrossRepo.CodexForwardLive
import LogicUnity.CrossRepo.CodexForwardPattern

/-!
# The width-sixteen decision is a single shifted triple

For q in the raised range, every layout passes at (16,64) exactly
when there is no word with critical point 2^(q+24) taking it to
2^(q+32) and then to 2^(q+64). There is no solver or minimality
condition in the test. It is also a canonical numeral test.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open AppFiniteCriticalAction RealizeFiniteOrbits AppFiniteSourceSupply AppRibbonCopy RealizeAbstractTables
open RealizeTapePointwise (pow_lt pow_le Triple triple_iff)

variable {q : ℕ}

theorem Range.sixteen_only_offset (r : Range q 16 64) (H : Leveled) {h : LTerm}
    (lo : 2^(q+17) < sigN (2^(q+64)+1) h)
    (hi : sigN (2^(q+64)+1) h ≤ 2^(q+16+(16-1)))
    (endpt : actN (2^(q+64)+1) h (2^(q+32)) = 2^(q+64)) :
    sigN (2^(q+64)+1) h = 2^(q+24) ∧
      actN (2^(q+64)+1) h (2^(q+24)) = 2^(q+32) := by
  obtain ⟨v,w,atV⟩ := r.offset_action H lo endpt
  have lt (j) (u : j ≤ q+64) : 2^j < 2^(q+64)+1 := Nat.lt_succ_of_le (pow_le u)
  have rise := AppFiniteSourceSupply.moves_active hi (lt _ (by omega))
  have bad : ¬Tight H q 16 (term (initial H) (root H) v) := by
    intro tight
    have e := (finite_image H (w:=v) (lt (q+(16-1)) (by omega)).le (lt (q+16+(16-1)) (by omega))).mpr
      (tight (16-1) (by decide))
    rw [atV (16-1) (by decide)] at e
    exact rise.ne' e
  have q4 : 64 ≤ q := by have := r.top;omega
  have m := (w.bad_sixteen r.toFrame (by decide) q4).mp bad
  have m' := (finite_image H (w:=v) (lt _ (by omega)).le (lt _ (by omega))).mpr m
  rw [atV 8 (by decide)] at m'
  have v7 := w.first_eight r.toFrame (by decide)
    ((by decide : 64 < 16+2^7).trans_le (Nat.add_le_add_left (pow_le (by decide)) _))
    (by decide : 7 < 8)
  have fix := (finite_image H (w:=v) (lt _ (by omega)).le (lt _ (by omega))).mpr v7
  rw [atV 7 (by decide)] at fix
  have above : 2^(q+16+7) < sigN (2^(q+64)+1) h := by
    by_contra! l
    exact (AppFiniteSourceSupply.moves_active l (lt _ (by omega))).ne' fix
  have below : sigN (2^(q+64)+1) h ≤ 2^(q+24) := by
    by_contra! g
    exact (pow_lt (show q+24 < q+32 by omega)).ne ((actN_fix g).symm.trans m')
  refine ⟨below.eq_or_lt.resolve_right ?_,m'⟩
  intro below'
  have dv : 8 ∣ q+16 :=
    dvd_add ((by decide : 8 ∣ 16).trans r.toFrame.divides) (by decide)
  have cap : 2^(q+64)+1 ≤ 2^(q+16+2^2059) := by
    have g : 64 < 2^2059 := (by decide : 64 < 2^7).trans_le (pow_le (by decide))
    exact pow_lt (by omega)
  have dead := upper_cut_dead dv (lt _ (by omega)) cap
    ((pow_lt (show q+16+1 < q+16+7 by omega)).trans above) below'
  exact (lt (q+32) (by omega)).ne (m'.symm.trans dead)

theorem Range.sixteen_iff_shifted (r : Range q 16 64) (H : Leveled) :
    ¬ Every H q 16 64 ↔ Triple (2^(q+24)) (2^(q+32)) (2^(q+64)) := by
  have lt (j) (u : j ≤ q+64) : 2^j < 2^(q+64)+1 := Nat.lt_succ_of_le (pow_le u)
  rw [r.four_iff_offset H (by decide) (sixteen_small q),
    triple_iff (lt _ (by omega)) (lt _ (by omega)) (Nat.lt_succ_self _)]
  constructor
  · rintro ⟨h,lo,hi,e⟩
    obtain ⟨c,m⟩ := r.sixteen_only_offset H lo hi e
    exact ⟨h,c,m,e⟩
  rintro ⟨h,c,m,e⟩
  exact ⟨h,(pow_lt (by omega)).trans_eq c.symm,c.trans_le (pow_le (by omega)),e⟩

theorem Range.shifted_refutes (r : Range q 16 64) (H : Leveled)
    (shifted : Triple (2^(q+24)) (2^(q+32)) (2^(q+64))) :
    ¬ DyadicTests.Universal H := by
  intro all
  exact (r.sixteen_iff_shifted H).mpr shifted fun L p ne =>
    all _ _ (r.step H p ne) _ (r.front H L)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.sixteen_iff_shifted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.shifted_refutes
