import LogicUnity.CrossRepo.CodexForwardDecision
import LogicUnity.CrossRepo.CodexForwardSixteen

/-!
# Width sixteen at n = 64: a three-image obstruction

The extra pin at twice the critical index follows from the midpoint
image. The remaining test is the existence of just three images in a
single finite action. No comparison of the codes of two words remains.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open AppFiniteCriticalAction RealizeFiniteOrbits AppFiniteSourceSupply AppRibbonCopy RealizeAbstractTables
open RealizeTapePointwise (pow_lt pow_le exp_le)
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast

variable {q : ℕ} {H : Leveled} {w : LTerm}

def ThreeImages (q : ℕ) : Prop :=
  let N := 2^(q+64)+1
  ∃ w, sigN N w = 2^q ∧ actN N w (2^q) = 2^(q+16) ∧
    actN N w (2^(q+8)) = 2^(q+32) ∧ actN N w (2^(q+16)) = 2^(q+64)

theorem recover_second_pin (r : Frame q 16) {f : (initial H).A}
    (c : (initial H).crit f = 2^q)
    (e : (initial H).act f (2^q) = 2^(q+16))
    (m : (initial H).act f (2^(q+8)) = 2^(q+32))
    (p : (initial H).act f (2^(q+16)) = 2^(q+64)) : Holds H q 16 64 f := by
  have dq := (by decide : 8 ∣ 16).trans r.divides
  have z := (initial H).crit_fix f _ ((Nat.two_pow_pos _).trans_eq c.symm)
  have low : (initial H).act f (2^(q+1)) < 2^(q+16+8) := by
    by_contra! high
    have u := aligned_ratio (k:=0) ((by decide : 2 ∣ 8).trans dq) e high
    have v := ((initial H).act_strictMono f (pow_lt (show q+2 < q+8 by omega))).trans_eq m
    exact v.not_ge u
  have b : 32 < 2^2059 := (by decide : 32 < 2^6).trans_le (pow_le (by decide))
  have up := m.trans_lt (pow_lt (show q+32 < q+16+2^2059 by omega))
  have second := aligned_eight z dq (dvd_add dq (by decide : 8 ∣ 16)) e up low (by decide : 1 < 8)
  refine ⟨⟨by simp [pins],c⟩,?_⟩
  intro j l
  change j+2 < 5 at l
  have : j ≤ 2 := by omega
  interval_cases j
  · exact e
  · exact second
  · exact p

theorem sixteen_small (q : ℕ) :
    q+4*16 < q+16+16-8+2^2059 := by
  have b : 64 < 2^2059 := (by decide : 64 < 2^7).trans_le (pow_le (by decide))
  omega

theorem Range.three_forces_failure (r : Range q 16 64) (H : Leveled)
    (e : ThreeImages q) : ¬Every H q 16 64 := by
  obtain ⟨w,c,u,m,p⟩ := e
  let f := term (initial H) (root H) w
  have lt (j) (v : j ≤ q+64) : 2^j < 2^(q+64)+1 := Nat.lt_succ_of_le (pow_le v)
  have c' : (initial H).crit f = 2^q := (finite_critical H (lt _ (by omega))).mp c
  have u' : (initial H).act f (2^q) = 2^(q+16) :=
    (finite_image H (lt _ (by omega)).le (lt _ (by omega))).mp u
  have m' : (initial H).act f (2^(q+8)) = 2^(q+32) :=
    (finite_image H (lt _ (by omega)).le (lt _ (by omega))).mp m
  have p' : (initial H).act f (2^(q+16)) = 2^(q+64) :=
    (finite_image H (lt _ (by omega)).le (Nat.lt_succ_self _)).mp p
  have a := recover_second_pin r.toFrame c' u' m' p'
  have sx := (r.fits H (w:=w)).mp a
  intro every
  have base := (r.every_four_iff_all H (by decide) (sixteen_small q)).mp every _ sx
  have hit := (r.image_iff H (by decide : 16-1 < 16) (lt _ (by omega))
    (a.residue r.toFrame (i:=1) (a.2 1 (by simp [pins])))).mp base
  have ok : (initial H).act f (2^(q+(16-1))) = 2^(q+16+(16-1)) :=
    (finite_image H (lt _ (by omega)).le (lt _ (by omega))).mp hit
  have lower := fill a.zero a.first ok (by decide : 8 ≤ 16-1)
  exact (pow_lt (show q+16+8 < q+32 by omega)).ne (lower.symm.trans m')

theorem Range.sixteen_iff_three (r : Range q 16 64) (H : Leveled) :
    ¬Every H q 16 64 ↔ ThreeImages q := by
  refine ⟨fun bad => ?_,r.three_forces_failure H⟩
  have q4 : 64 ≤ q := by have := r.top;omega
  have m := (r.sixteen_decision H (by decide) q4).mp bad
  have a := r.winner_ok H
  have lt (j) (v : j ≤ q+64) : 2^j < 2^(q+64)+1 := Nat.lt_succ_of_le (pow_le v)
  exact ⟨selected q 16 64,(finite_critical H (lt _ (by omega))).mpr a.1.choose_spec,
    (finite_image H (lt _ (by omega)).le (lt _ (by omega))).mpr a.first,
    (finite_image H (lt _ (by omega)).le (lt _ (by omega))).mpr m,
    (finite_image H (lt _ (by omega)).le (Nat.lt_succ_self _)).mpr a.endpt⟩

theorem Range.three_refutes (r : Range q 16 64) (H : Leveled) (e : ThreeImages q) :
    ¬DyadicTests.Universal H := by
  intro all
  exact r.three_forces_failure H e fun L p ne =>
    all _ _ (r.step H p ne) _ (r.front H L)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.sixteen_iff_three
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.three_refutes
