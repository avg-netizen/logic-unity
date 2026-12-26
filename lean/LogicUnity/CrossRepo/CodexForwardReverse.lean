import LogicUnity.CrossRepo.CodexForwardParity

/-!
# Reverse propagation from two translated powers

Equality on the final two powers of an aligned dyadic interval in
the exponents forces equality all the way to its left endpoint.
Both the origin and every exponent may be translated.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Step

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (Triple Slide Scale pow_lt pow_le)

variable {p a b d c k m : ℕ} {H : Leveled} {g : (initial H).A}

theorem grow_strict (dv : 2^(a+d) ∣ p) (z : (initial H).act g p = p)
    (e : p+2^b < (initial H).act g (p+2^a)) :
    p+2^(b+d) < (initial H).act g (p+2^(a+d)) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    have u := ih ((pow_dvd_pow 2 (Nat.le_succ _)).trans dv)
    have t := carry_triple (Slide.divides (n:=a+d+1) dv).jump g
    rw [z] at t
    have h := RealizeTapeGaps.triple ((Nat.le_add_right ..).trans_lt u) t
    rw [←Nat.add_assoc,pow_succ _ (b+d),←Nat.add_assoc]
    omega

theorem earlier_ratio (H : Leveled) (dv : 2^(b+d) ∣ p) (pos : p < c)
    (t : Triple c (p+2^(b+d)) (p+2^(b+d+d))) : p+2^b ≤ c := by
  by_contra! small
  obtain ⟨f,row⟩ := (actual_triple H).mp t
  have crit : (initial H).crit f = c := row.1.choose_spec
  have first : (initial H).act f c = p+2^(b+d) := row.2 0 (by simp)
  have second : (initial H).act f (p+2^(b+d)) = p+2^(b+d+d) := row.2 1 (by simp)
  have high := first.symm.trans_lt ((initial H).act_strictMono f small)
  exact (grow_strict dv ((initial H).crit_fix _ _ (pos.trans_eq crit.symm)) high).ne
    second.symm

theorem reverse_half (dv : 2^(a+2^(k+1)+m) ∣ p) (align : 2^(k+1) ∣ a)
    (z : (initial H).act g p = p)
    (mid : (initial H).act g (p+2^(a+2^k)) = p+2^(a+2^k+m))
    (right : (initial H).act g (p+2^(a+2^(k+1))) = p+2^(a+2^(k+1)+m)) :
    (initial H).act g (p+2^a) = p+2^(a+m) := by
  have l : 2^k ≤ 2^(k+1) := pow_le (Nat.le_succ _)
  have src := (pow_dvd_pow 2 (Nat.le_add_right (a+2^(k+1)) m)).trans dv
  have tr : Triple (p+2^a) (p+2^(a+2^k)) (p+2^(a+2^(k+1))) :=
    (Slide.divides src).triple (Scale.divides align).jump
      (pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)))
      (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self _)) _)) le_rfl
  have t := carry_triple tr g
  have eq : a+2^k+m = a+m+2^k := by omega
  rw [mid,right,eq,show a+2^(k+1)+m = a+m+2^k+2^k by rw [pow_succ];omega] at t
  have pos := z.symm.trans_lt ((initial H).act_strictMono g
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos a)))
  apply le_antisymm _ (earlier_ratio H ((pow_dvd_pow 2 (by omega)).trans dv) pos t)
  by_contra! excess
  have u := grow_strict ((pow_dvd_pow 2 (Nat.add_le_add_left l a)).trans src) z excess
  rw [mid,eq] at u
  exact lt_irrefl _ u

theorem reverse_block (dv : 2^(a+2^k+m) ∣ p) (align : 2^k ∣ a)
    (z : (initial H).act g p = p)
    (prev : (initial H).act g (p+2^(a+2^k-1)) = p+2^(a+2^k-1+m))
    (right : (initial H).act g (p+2^(a+2^k)) = p+2^(a+2^k+m)) :
    (initial H).act g (p+2^a) = p+2^(a+m) := by
  induction k generalizing a with
  | zero => simpa using prev
  | succ k ih =>
    have av := dvd_add ((pow_dvd_pow 2 (Nat.le_succ k)).trans align) (dvd_refl (2^k))
    have cut := reverse_half dv align z
    apply cut _ right
    rw [show a+2^(k+1)=a+2^k+2^k by rw [pow_succ];omega] at dv prev right
    exact ih dv av prev right

end LogicUnity.CrossRepo.RealizeCompletion.Step

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.reverse_block
