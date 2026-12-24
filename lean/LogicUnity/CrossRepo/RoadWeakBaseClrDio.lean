import LogicUnity.CrossRepo.RoadWeakBaseOccUp

/-!
# WEAK BASE: smaller numbers with the same sums and the same order, in every model of RCA₀

* `shrink_num`: let v₀, …, v_{n−1} be numbers and V one of them, V > 0 and V ≥ 4w, where w depends only on n (`Cert n 8 w`). Then there are u₀, …, not all 0, such that the numbers v_a − u_a
  have the same order, the same equations v_a + v_b = v_c, and are 0 only where v_a = 0.

The proof is simultaneous approximation by the pigeonhole principle: for some 1 ≤ q ≤ w each q·v_a/V differs from an integer u_a by less than 1/8. An equation between the v's gives an equation between the u's up to an error below 3/8, so exactly.
On ℕ the bound was found by another argument (`small_vec`, with zero-sum sequences).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false

/-- u is close to q·v/V: the difference is below 1/8. -/
def Ap (q V v u : 𝔐.N) : Prop := 8 * (q * v) < 8 * (u * V) + V ∧ 8 * (u * V) < 8 * (q * v) + V

theorem ap_zero {q V : 𝔐.N} (h : 0 < V) : Ap q V 0 0 := by unfold Ap; rw [RCA0.mul_zero, zero_mul, RCA0.mul_zero, zero_add]; exact ⟨h, h⟩

theorem mul_lt_cancel {x y V : 𝔐.N} (h : x * V < y * V) : x < y := not_le.mp fun k => absurd (RCA0.mul_le _ _ _ _ k (le_refl V)) (not_le.mpr h)

/-- An error of 3/8 is no error for integers. -/
theorem round {x y V : 𝔐.N} (h : 8 * (x * V) < 8 * (y * V) + 3 * V) : x ≤ y := by
  by_contra c
  have c : y + 1 ≤ x := (succ_le _ _).mpr (not_le.mp c)
  have k := RCA0.mul_le _ _ _ _ (le_refl (8 : 𝔐.N)) (RCA0.mul_le _ _ _ _ c (le_refl V))
  have k := k.trans_lt h
  rw [show 8 * ((y + 1) * V) = 8 * (y * V) + 3 * V + 5 * V by ring] at k
  exact absurd k (not_lt.mpr le_self_add)

theorem ap_add {q V a b c x y z : 𝔐.N} (ha : Ap q V a x) (hb : Ap q V b y) (hc : Ap q V c z) (e : a + b = c) : x + y = z := by
  subst e
  refine le_antisymm (round (V := V) ?_) (round (V := V) ?_)
  · calc 8 * ((x + y) * V) = 8 * (x * V) + 8 * (y * V) := by ring
      _ < (8 * (q * a) + V) + (8 * (q * b) + V) := add_lt_add ha.2 hb.2
      _ = 8 * (q * (a + b)) + 2 * V := by ring
      _ < 8 * (z * V) + V + 2 * V := add_lt_add_left hc.1 _
      _ = 8 * (z * V) + 3 * V := by ring
  · calc 8 * (z * V) < 8 * (q * (a + b)) + V := hc.2
      _ = 8 * (q * a) + 8 * (q * b) + V := by ring
      _ < (8 * (x * V) + V) + (8 * (y * V) + V) + V := add_lt_add_left (add_lt_add ha.1 hb.1) _
      _ = 8 * ((x + y) * V) + 3 * V := by ring

theorem ap_eq {q V a x y : 𝔐.N} (V0 : 0 < V) (ha : Ap q V a x) (hb : Ap q V a y) : x = y := by
  have := ap_add ha (ap_zero V0) hb (RCA0.add_zero a); rwa [RCA0.add_zero] at this

theorem ap_lt {q V a d x y : 𝔐.N} (H : 4 * q ≤ V) (ha : Ap q V a x) (hb : Ap q V (a + d + 1) y) : y ≤ x + d := by
  by_contra c
  have c : x + d + 1 ≤ y := (succ_le _ _).mpr (not_le.mp c)
  have h1 := (RCA0.mul_le _ _ _ _ (le_refl (8 : 𝔐.N)) (RCA0.mul_le _ _ _ _ c (le_refl V))).trans_lt hb.2
  have h2 : 8 * (q * (a + d + 1)) + V < 8 * (x * V) + V + 2 * ((d + 1) * V) + V := by
    calc 8 * (q * (a + d + 1)) + V = 8 * (q * a) + 2 * ((d + 1) * (4 * q)) + V := by ring
      _ < 8 * (x * V) + V + 2 * ((d + 1) * V) + V := add_lt_add_left (add_lt_add_of_lt_of_le ha.1 (RCA0.mul_le _ _ _ _ le_rfl (RCA0.mul_le _ _ _ _ le_rfl H))) _
  have h3 := h1.trans h2
  rw [show 8 * ((x + d + 1) * V) = 8 * (x * V) + V + 2 * ((d + 1) * V) + V + (4 * V + 6 * (d * V)) by ring] at h3
  exact absurd h3 (not_lt.mpr le_self_add)

/-- The box of q·v modulo V, among 8. -/
def Bx (V v q b : 𝔐.N) : Prop := ∃ k, k < q * v + 1 ∧ ∃ r, r < V ∧ (q * v = k * V + r ∧ (b * V ≤ 8 * r ∧ 8 * r < (b + 1) * V))

theorem div_lt (a : 𝔐.N) {V : 𝔐.N} (V0 : 0 < V) : ∃ k, k < a + 1 ∧ ∃ r, r < V ∧ a = k * V + r := by
  rcases zero_or_succ V with rfl | ⟨b, rfl⟩
  · exact absurd V0 (RCA0.irrefl _)
  · obtain ⟨k, hk, -⟩ := div_ex a b
    obtain ⟨k, hk, e⟩ := rem_spec a b
    exact ⟨k, hk, _, rem_lt a b, e⟩

theorem bx_ex (v q : 𝔐.N) {V : 𝔐.N} (V0 : 0 < V) : ∃ b, b < 8 ∧ Bx V v q b := by
  obtain ⟨k, hk, r, hr, e⟩ := div_lt (q * v) V0
  obtain ⟨b, -, s, hs, e'⟩ := div_lt (8 * r) V0
  refine ⟨b, mul_lt_cancel (V := V) ?_, k, hk, r, hr, e, e' ▸ le_self_add, ?_⟩
  · calc b * V ≤ 8 * r := e' ▸ le_self_add
      _ < 8 * V := by
        rw [show 8 * r = r * 8 by ring, show 8 * V = V * 8 by ring]
        refine not_le.mp fun c => absurd hr (not_lt.mpr ?_)
        by_contra c'
        have := RCA0.mul_le _ _ _ _ ((succ_le _ _).mpr (not_le.mp c')) (le_refl (8 : 𝔐.N))
        have := this.trans c
        rw [show (r + 1) * 8 = r * 8 + 7 + 1 by ring] at this
        exact absurd ((lt_succ_self _).trans_le this) (not_lt.mpr le_self_add)
  · rw [e']; calc b * V + s < b * V + V := add_lt_add_right hs _
      _ = (b + 1) * V := by ring

/-- Two multiples in the same box: the difference is close to a multiple of V. -/
theorem bx_ap {V v q q' b : 𝔐.N} (l : q ≤ q') (h : Bx V v q b) (h' : Bx V v q' b) : ∃ d u, q' = q + d ∧ Ap d V v u := by
  obtain ⟨d, rfl⟩ := (RCA0.le_iff _ _).mp l
  obtain ⟨k, -, r, hr, e, b1, b2⟩ := h
  obtain ⟨k', -, r', hr', e', b1', b2'⟩ := h'
  have kk : k ≤ k' := by
    by_contra c
    have c := RCA0.mul_le _ _ _ _ ((succ_le _ _).mpr (not_le.mp c)) (le_refl V)
    have : q * v ≤ (q + d) * v := RCA0.mul_le _ _ _ _ le_self_add le_rfl
    rw [e, e'] at this
    have := (le_self_add.trans this).trans_lt (add_lt_add_of_le_of_lt le_rfl hr' : k' * V + r' < k' * V + V)
    rw [show k' * V + V = (k' + 1) * V by ring] at this
    exact absurd c (not_le.mpr this)
  obtain ⟨u, rfl⟩ := (RCA0.le_iff _ _).mp kk
  -- d·v + r = u·V + r'
  have E : d * v + r = u * V + r' := RCA0.cancel (k * V) _ _ (by
    calc k * V + (d * v + r) = (k * V + r) + d * v := by ring
      _ = (q + d) * v := by rw [← e]; ring
      _ = k * V + (u * V + r') := by rw [e']; ring)
  refine ⟨d, u, rfl, ?_, ?_⟩
  · have : 8 * (d * v) + 8 * r < 8 * (u * V) + V + 8 * r := by
      calc 8 * (d * v) + 8 * r = 8 * (u * V) + 8 * r' := by rw [← mul_add, E, mul_add]
        _ < 8 * (u * V) + (b + 1) * V := add_lt_add_right b2' _
        _ = 8 * (u * V) + V + b * V := by ring
        _ ≤ 8 * (u * V) + V + 8 * r := add_le_add le_rfl b1
    exact lt_of_add_lt_add_right this
  · have : 8 * (u * V) + 8 * r' < 8 * (d * v) + V + 8 * r' := by
      calc 8 * (u * V) + 8 * r' = 8 * (d * v) + 8 * r := by rw [← mul_add, ← E, mul_add]
        _ < 8 * (d * v) + (b + 1) * V := add_lt_add_right b2 _
        _ = 8 * (d * v) + V + b * V := by ring
        _ ≤ 8 * (d * v) + V + 8 * r' := add_le_add le_rfl b1'
    exact lt_of_add_lt_add_right this

/-- **Smaller numbers with the same sums and order.** v = v' + u, place by place. -/
theorem shrink_num {n w v m : 𝔐.N} (C : Cert n 8 w) (hm : m < n) (big : 4 * w ≤ ent v m) (pos : 0 < ent v m) :
    ∃ v' u, (∀ a, a < n → ent v a = ent v' a + ent u a) ∧ 0 < ent u m ∧ (∀ a, a < n → ent v a ≠ 0 → ent v' a ≠ 0) ∧ (∀ a, a < n → ∀ b, b < n → ent v a = ent v b → ent v' a = ent v' b) ∧
      (∀ a, a < n → ∀ b, b < n → ent v a < ent v b → ent v' a < ent v' b) ∧ ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ent v a + ent v b = ent v c → ent v' a + ent v' b = ent v' c := by
  set V := ent v m with hV
  -- the boxes of all places, for each q
  obtain ⟨r, -, r2, r3⟩ := exists_seq (R := fun q t => IsSeq t ∧ (len t = n ∧ ∀ a, a < n → ent t a < 8 ∧ Bx V (ent v a) q (ent t a))) (by unfold Bx; bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (w + 1) fun q _ => by
    obtain ⟨t, h1, h2, h3⟩ := exists_seq (R := fun a b => b < 8 ∧ Bx V (ent v a) q b) (by unfold Bx; bdd [Fn0.ent]) n fun a _ => bx_ex _ q pos
    exact ⟨t, h1, h2, h3⟩
  obtain ⟨q, q', l, hq', e⟩ : ∃ q q', q < q' ∧ q' < w + 1 ∧ ent r q = ent r q' := by
    by_contra c
    have := inj_le (r := r) (a := w + 1) (b := w) (fun i hi => C.bd (r3 i hi).1 (r3 i hi).2.1.le fun a ha => ((r3 i hi).2.2 a ((r3 i hi).2.1 ▸ ha)).1) fun i hi j hj e => by
      rcases lt_trichotomy i j with k | k | k
      exacts [absurd ⟨i, j, k, hj, e⟩ c, k, absurd ⟨j, i, k, hi, e.symm⟩ c]
    exact absurd (lt_succ_self w) (not_lt.mpr this)
  obtain ⟨d, rfl⟩ := (RCA0.le_iff _ _).mp l.le
  have hd : 0 < d := pos_iff_ne_zero.mpr fun h => by rw [h, RCA0.add_zero] at l; exact RCA0.irrefl _ l
  have A (a) (ha : a < n) : ∃ u, Ap d V (ent v a) u := by
    obtain ⟨d', u, e1, h⟩ := bx_ap l.le ((r3 q (l.trans hq')).2.2 a ha).2 (e ▸ ((r3 _ hq').2.2 a ha).2)
    obtain rfl := RCA0.cancel _ _ _ e1; exact ⟨u, h⟩
  have H : 4 * d ≤ V := (RCA0.mul_le _ _ _ _ le_rfl (le_add_self.trans ((lt_succ_le _ _).mp hq'))).trans big
  have low {a u : 𝔐.N} (h : Ap d V a u) : a ≠ 0 → ∃ x, x ≠ 0 ∧ a = x + u := fun h0 => by
    obtain ⟨y, rfl⟩ := (zero_or_succ a).resolve_left h0
    have : u ≤ 0 + y := ap_lt H (ap_zero pos) (by rwa [zero_add])
    rw [zero_add] at this
    obtain ⟨x, rfl⟩ := (RCA0.le_iff _ _).mp this
    exact ⟨x + 1, succ_ne_zero x, by ring⟩
  have dif {a u : 𝔐.N} (h : Ap d V a u) : ∃ x, a = x + u := by
    by_cases h0 : a = 0
    · subst h0; exact ⟨0, by rw [ap_eq pos h (ap_zero pos), RCA0.add_zero]⟩
    · obtain ⟨x, -, e⟩ := low h h0; exact ⟨x, e⟩
  obtain ⟨U, -, -, hU⟩ := exists_seq (R := fun a u => Ap d V (ent v a) u) (by unfold Ap; bdd [Fn0.ent]) n A
  obtain ⟨v', -, -, hv⟩ := exists_seq (R := fun a x => ent v a = x + ent U a) (by bdd [Fn0.ent]) n fun a ha => dif (hU a ha)
  refine ⟨v', U, hv, ?_, fun a ha h0 h => ?_, fun a ha b hb e => ?_, fun a ha b hb lt => ?_, fun a ha b hb c hc e => ?_⟩
  · have : ent U m = d := ap_eq pos (hU m hm) (by
      show Ap d V V d
      exact ⟨by have := add_lt_add_right pos (8 * (d * V)); rwa [RCA0.add_zero] at this, by have := add_lt_add_right pos (8 * (d * V)); rwa [RCA0.add_zero] at this⟩)
    rw [this]; exact hd
  · obtain ⟨x, hx, e⟩ := low (hU a ha) h0
    have := hv a ha; rw [h, zero_add] at this
    exact hx (RCA0.cancel (ent U a) _ _ (by rw [RCA0.add_zero, add_comm, ← e, ← this]))
  · have h1 := ap_eq pos (hU a ha) (e ▸ hU b hb)
    have := (hv a ha).symm.trans (e.trans (hv b hb))
    rw [h1] at this
    exact RCA0.cancel (ent U b) _ _ (by rw [add_comm, this, add_comm])
  · obtain ⟨y, e⟩ := (RCA0.lt_iff _ _).mp lt
    have k := ap_lt H (hU a ha) (e ▸ hU b hb)
    refine not_le.mp fun c => ?_
    have := add_le_add c k
    rw [← hv b hb, e, hv a ha, show ent v' a + (ent U a + y) = ent v' a + ent U a + y by ring] at this
    exact absurd (lt_succ_self _) (not_lt.mpr this)
  · have k := ap_add (hU a ha) (hU b hb) (hU c hc) e
    rw [hv a ha, hv b hb, hv c hc, ← k] at e
    exact RCA0.cancel (ent U a + ent U b) _ _ (by rw [show ent U a + ent U b + (ent v' a + ent v' b) = ent v' a + ent U a + (ent v' b + ent U b) by ring, e]; ring)

end LogicUnity.CrossRepo.WeakBase.Clr
