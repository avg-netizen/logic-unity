import LogicUnity.CrossRepo.CodexForwardSuffix

/-!
# The two possible profiles of a raised solution of width sixteen

Below 128 the high midpoint forces a dilation by a factor of 256
on every remaining interior power. In particular no mixed pattern
of good and bad images is possible within the second half.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (Triple pow_lt pow_le exp_lt exp_le Scale jump_pow PosCross)
open DyadicRows (Picks)

variable {a b q n d i j k t : ℕ} {H : Leveled} {f : (initial H).A} {L : List ℕ}

theorem aligned_eight (zero : (initial H).act f 0 = 0)
    (da : 8 ∣ a) (db : 8 ∣ b) (start : (initial H).act f (2^a) = 2^b)
    (upper : (initial H).act f (2^(a+8)) < 2^(b+2^2059))
    (next : (initial H).act f (2^(a+1)) < 2^(b+8)) (u : i < 8) :
    (initial H).act f (2^(a+i)) = 2^(b+i) := by
  have tr := carry_triple (jump_pow (a+7)) f
  rw [zero] at tr
  have le := return_bound db (eight_return da) (growth zero start 1) next upper
    (pow_lt (by omega)) tr
  exact fill zero start (le_antisymm le (growth zero start 7)) (by omega)

theorem aligned_ratio (da : 2^(k+1) ∣ a) (start : (initial H).act f (2^a) = 2^b)
    (low : 2^(b+j) ≤ (initial H).act f (2^(a+2^k))) :
    2^(b+j+j) ≤ (initial H).act f (2^(a+2^(k+1))) := by
  have tr := carry_triple (Scale.divides da).jump f
  have l := start.symm.trans_lt ((initial H).act_strictMono f
    (pow_lt (show a < a+2^k from Nat.lt_add_of_pos_right (Nat.two_pow_pos _))))
  have r := (initial H).act_strictMono f (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self k)) a))
  rw [start] at tr
  have g := tr.ratio l r le_rfl (pow_lt (Nat.lt_succ_self b)) low
  rw [pow_add _ (b+j),Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ low).trans g

theorem aligned_next (da : 8 ∣ a) (dq : 64 ∣ q)
    (start : (initial H).act f (2^a) = 2^(q+32))
    (small : (initial H).act f (2^(a+8)) < 2^(q+128)) :
    (initial H).act f (2^(a+1)) < 2^(q+32+8) := by
  by_contra! big
  have b := aligned_ratio (k:=0) ((by decide : 2 ∣ 8).trans da) start big
  have c := aligned_ratio (k:=1) (j:=16) ((by decide : 4 ∣ 8).trans da) start b
  have tr := carry_triple (Scale.divides (n:=3) da).jump f
  rw [start] at tr
  have cross : PosCross (2^(q+64)) ((initial H).act f (2^(a+8))) :=
    ⟨_,Nat.two_pow_pos (q+32),pow_lt (by omega),_,c,
      (initial H).act_strictMono f (pow_lt (show a+4 < a+8 by omega)),tr⟩
  exact small.not_ge (cross.band (Scale.divides (n:=6) dq).returns)

/-- The high profile, with the factor of 256 written as eight further
steps in the exponent. -/
theorem Holds.sixteen_profile (w : Holds H q 16 n f) (r : Frame q 16)
    (n8 : n < 128) (q4 : 64 ≤ q) (bad : ¬ Tight H q 16 f) :
    (∀ i < 8, (initial H).act f (2^(q+i)) = 2^(q+16+i)) ∧
    (∀ i < 8, (initial H).act f (2^(q+8+i)) = 2^(q+32+i)) := by
  have dv : 64 ∣ q := by
    obtain ⟨j,e⟩ := r.base
    rw [e] at q4 ⊢
    exact pow_dvd_pow 2 (exp_le (i:=6) q4)
  have dd := (by decide : 8 ∣ 64).trans dv
  have start := (w.bad_sixteen r n8.le q4).mp bad
  have small : (initial H).act f (2^(q+8+8)) < 2^(q+128) :=
    w.endpt.trans_lt (pow_lt (Nat.add_lt_add_left n8 q))
  have cell := aligned_next (dvd_add dd (dvd_refl 8)) dv start small
  have b : 128 < 2^2059 := (by decide : 128 < 2^8).trans_le (pow_le (by decide))
  refine ⟨fun i l => w.first_eight r (by decide) (n8.trans (b.trans_le (Nat.le_add_left ..))) l,?_⟩
  intro i l
  exact aligned_eight w.zero (dvd_add dd (dvd_refl 8)) (dvd_add dd (by decide))
    start (small.trans (pow_lt (by omega))) cell l

theorem Range.sixteen_layout (r : Range q 16 n) (H : Leveled) (p : Picks 16 (i::L))
    (n8 : n < 128) (q4 : 64 ≤ q) :
    Pass H q 16 n (i::L) ↔ i < 8 ∨ Every H q 16 n := by
  have w := r.winner_ok H
  rw [r.head H p,r.every_iff_tight H (by decide)]
  by_cases t : Tight H q 16 (winner H q 16 n)
  · exact iff_of_true (t _ (p.2 i (by simp)).2) (Or.inr t)
  obtain ⟨low,high⟩ := w.sixteen_profile r.toFrame n8 q4 t
  have u := (p.2 i (by simp)).2
  refine ⟨fun h => Or.inl ?_,fun a => low _ (a.resolve_right t)⟩
  by_contra! ge
  have e := high (i-8) (by omega)
  rw [show q+8+(i-8) = q+i by omega] at e
  exact (pow_lt (show q+16+i < q+32+(i-8) by omega)).ne (h.symm.trans e)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Holds.sixteen_profile
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.sixteen_layout
