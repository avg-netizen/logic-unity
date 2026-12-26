import LogicUnity.CrossRepo.CodexForwardCut

/-!
# Exact locations of the first cut through the eightfold bound

Any non-tight raised solution must hit the cut on a dyadic suffix
of length at least eight. At width sixteen there is only the midpoint.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (Triple pow_lt pow_le exp_lt exp_le Scale)
open DotWitnessForkRecord (cut_exact_at_or_below_eight)

variable {q n d i j t : ℕ} {H : Leveled} {f : (initial H).A}

theorem Holds.bad_suffix (w : Holds H q d n f) (r : Frame q d)
    (wide : 8 ≤ d) (small : n < d+(d-8)+2^2059) (n8 : n ≤ 8*d) (q4 : 4*d ≤ q) :
    ¬ Tight H q d f ↔ ∃ j, 8 ≤ 2^j ∧ 2^j < d ∧
      (initial H).act f (2^(q+(d-2^j))) = 2^(q+(d+d)) := by
  constructor
  · intro bad
    have atEight := not_lt.mp ((w.tight_iff_before_last_block r wide small n8 q4).not.mp bad)
    suffices go : ∀ m, 8 ≤ 2^m → 2^m ≤ d →
        (initial H).act f (2^(q+(d-2^m))) < 2^(q+(d+d)) →
        ∃ j, 8 ≤ 2^j ∧ 2^j < d ∧
          (initial H).act f (2^(q+(d-2^j))) = 2^(q+(d+d)) by
      obtain ⟨u,e⟩ := r.gap
      apply go u (e ▸ wide) e.ge
      rw [←e,Nat.sub_self,Nat.add_zero,w.first]
      exact pow_lt (by omega)
    intro m
    induction m with
    | zero => intro h;exact False.elim ((by decide : ¬ 8 ≤ 2^0) h)
    | succ m ih =>
      intro low hi pre
      have half : 2^(m+1) = 2^m + 2^m := by rw [pow_succ,Nat.mul_two]
      have old : 8 ≤ 2^m := by
        by_contra! h
        have j : m < 3 := exp_lt (j:=3) h
        have k : 3 ≤ m+1 := exp_le (i:=3) low
        rw [show m = 2 by omega] at pre
        rw [Nat.add_assoc q d d] at atEight
        exact pre.not_ge atEight
      rcases lt_or_ge ((initial H).act f (2^(q+(d-2^m)))) (2^(q+(d+d))) with before|after
      · exact ih old (by omega) before
      refine ⟨m,old,by omega,?_⟩
      have dv : 2^(m+1) ∣ d := by
        obtain ⟨k,e⟩ := r.gap
        rw [e] at hi ⊢
        exact pow_dvd_pow 2 (exp_le hi)
      have dv' := dvd_add (dv.trans r.divides) (Nat.dvd_sub dv (dvd_refl _))
      have tr := carry_triple (Scale.divides dv').jump f
      rw [show q+(d-2^(m+1))+2^m = q+(d-2^m) by omega,
          show q+(d-2^(m+1))+2^(m+1) = q+d by omega,w.endpt] at tr
      exact cut_exact_at_or_below_eight r q4
        ((pow_le (Nat.le_add_right ..)).trans (w.lower _)) pre after
        (((initial H).act_strictMono f (pow_lt (by omega))).trans_eq w.endpt)
        (pow_le (Nat.add_le_add_left n8 q)) tr
  rintro ⟨j,l,u,hit⟩ tight
  exact (pow_lt (show q+d+(d-2^j) < q+(d+d) by omega)).ne
    ((tight _ (by omega)).symm.trans hit)

theorem Holds.bad_sixteen (w : Holds H q 16 n f) (r : Frame q 16)
    (n8 : n ≤ 128) (q4 : 64 ≤ q) :
    ¬ Tight H q 16 f ↔ (initial H).act f (2^(q+8)) = 2^(q+32) := by
  have small : n < 16+(16-8)+2^2059 :=
    lt_of_le_of_lt n8 ((by decide : 128 < 16+(16-8)+2^8).trans_le
      (Nat.add_le_add_left (pow_le (by decide : 8 ≤ 2059)) _))
  rw [w.bad_suffix r (by decide) small n8 q4]
  constructor
  · rintro ⟨j,l,u,h⟩
    have a : 3 ≤ j := exp_le (i:=3) l
    have b : j < 4 := exp_lt (j:=4) u
    rw [show j = 3 by omega] at h
    exact h
  exact fun h => ⟨3,by decide,by decide,h⟩

theorem Range.sixteen_decision (r : Range q 16 n) (H : Leveled)
    (n8 : n ≤ 128) (q4 : 64 ≤ q) :
    ¬ Every H q 16 n ↔ (initial H).act (winner H q 16 n) (2^(q+8)) = 2^(q+32) :=
  (r.every_iff_tight H (by decide)).not.trans
    ((r.winner_ok H).bad_sixteen r.toFrame n8 q4)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Holds.bad_suffix
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.sixteen_decision
