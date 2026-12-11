import LogicUnity.TrackA.BridgeGadget

/-! A-R46, relative to the two reach characterizations in Wilken (2006),
Theorems 3.5 and 3.9. Their realization by the original presentation remains
a separate obligation. All ordinal and literal-pattern calculations below
take place in the existing ordinal hierarchy and raw rank relation. -/

namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- The elementary reach laws used here and the two published characterizations.
The increment in the short law and the index in the long law are strictly below
the source. In particular neither law settles a nontrivial reach out of one. -/
structure WilkenReachLaws (R : Ordinal.{0} → Ordinal.{0} → Prop) : Prop where
  interval : ∀ {a b c}, R a c → a ≤ b → b ≤ c → R a b
  trans : ∀ {a b c}, R a b → R b c → R a c
  cofinal : ∀ {a b}, a ≤ b → IsSuccLimit b →
    (∀ c < b, ∃ d, c ≤ d ∧ d < b ∧ R a d) → R a b
  one : ¬ R 1 (1+1)
  short : ∀ {a d}, 0 < d → d < a →
    (R a (a+d) ↔ ∃ k ≠ 0, a = ω ^ (ω ^ d * k))
  long : ∀ {a i}, 0 < i → i < a →
    (R a (a*(1+i)) ↔ a ∈ Set.range (veblen i))

variable {R : Ordinal.{0} → Ordinal.{0} → Prop}

private theorem eps_of_long (h : WilkenReachLaws R) {a c : Ordinal.{0}}
    (ha : 0 < a) (hc : a+a ≤ c) (hr : R a c) : ω ^ a = a := by
  have hr' := h.interval hr le_self_add hc
  have h1 : 1 < a := (one_le_iff_pos.2 ha).lt_of_ne fun he => by
    subst a
    exact h.one hr'
  have hr'' : R a (a*(1+1)) := by simpa only [mul_add_one, mul_one] using hr'
  obtain ⟨z, rfl⟩ := (h.long zero_lt_one h1).1 hr''
  exact omega0_opow_epsilon z

private theorem omegaOmega_lt_epsilonZero : (ω ^ ω : Ordinal.{0}) < ε₀ := by
  calc ω ^ ω < ω ^ ε₀ := (opow_lt_opow_iff_right one_lt_omega0).2 (omega0_lt_epsilon 0)
       _ = ε₀ := omega0_opow_epsilon 0

private theorem shape_lt_omegaOmega : ∀ es : List ℕ, shapeOrd es < ω ^ ω
  | [] => by simpa [shapeOrd] using opow_pos ω omega0_pos
  | j :: es => isPrincipal_add_omega0_opow ω
      ((opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 j)) (shape_lt_omegaOmega es)

/-- A single arc with top the indicated sum of positive increasing principal nodes. -/
def SingleArcAt (R : Ordinal.{0} → Ordinal.{0} → Prop) (es : List ℕ) (a : Ordinal.{0}) : Prop :=
  0 < a ∧ ∃ e : ℕ → Ordinal.{0}, e 0 = a ∧
    (∀ j, e j < e (j+1) ∧ IsPrincipal (· + ·) (e (j+1))) ∧ R a (es.map e).sum

private theorem shapeSum (a : Ordinal.{0}) : ∀ es : List ℕ,
    (es.map (fun j : ℕ => a * ω ^ (j : Ordinal.{0}))).sum = a * shapeOrd es
  | [] => by simp [shapeOrd]
  | j :: es => by rw [List.map_cons, List.sum_cons, shapeSum a es, shapeOrd, mul_add]

private theorem shapeLower (e : ℕ → Ordinal.{0})
    (he : ∀ j, e j < e (j+1) ∧ IsPrincipal (· + ·) (e (j+1))) (es : List ℕ) :
    e 0 * shapeOrd es ≤ (es.map e).sum := by
  have nodes (j : ℕ) : e 0 * ω ^ (j : Ordinal.{0}) ≤ e j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, opow_add_one, ← mul_assoc]
      exact (mul_le_mul_left ih ω).trans
        (add_eq_right_iff_mul_omega0_le.1 ((he j).2.add_eq_right (he j).1))
  induction es with
  | nil => simp [shapeOrd]
  | cons j es ih =>
    rw [List.map_cons, List.sum_cons, shapeOrd, mul_add]
    exact add_le_add (nodes j) ih

/-- The least source is achieved by the explicit nodes `a·ω^j` for every shape
with `1+ξ = shapeOrd es`. This also covers the finite left-subtraction convention. -/
theorem singleArc_isLeast (h : WilkenReachLaws R) (es : List ℕ) {ξ : Ordinal.{0}}
    (hi : 0 < ξ) (hs : 1+ξ = shapeOrd es) :
    IsLeast {a | SingleArcAt R es a} (veblen ξ 0) := by
  have hξ := (le_add_self : ξ ≤ 1+ξ).trans_lt (hs ▸ shape_lt_omegaOmega es)
  have small : ξ < ε₀ := hξ.trans omegaOmega_lt_epsilonZero
  let a := veblen ξ 0
  have ea : ω ^ a = a := by
    rw [← veblen_zero_apply]
    exact veblen_veblen_of_lt hi 0
  have pa : 0 < a := veblen_pos
  have hia : ξ < a := small.trans_le (epsilon_zero_le_of_omega0_opow_le ea.le)
  constructor
  · refine ⟨pa, fun j => a * ω ^ (j : Ordinal.{0}), by simp [a], ?_, ?_⟩
    · intro j
      refine ⟨(mul_lt_mul_iff_right₀ pa).2 ((opow_lt_opow_iff_right one_lt_omega0).2
        (by exact_mod_cast Nat.lt_succ_self j)), ?_⟩
      change IsPrincipal (· + ·) (a * ω ^ ((j+1 : ℕ) : Ordinal.{0}))
      rw [← ea, ← opow_add]
      exact isPrincipal_add_omega0_opow _
    · rw [shapeSum, ← hs]
      exact (h.long hi hia).2 ⟨0,rfl⟩
  · rintro x ⟨hx,e,rfl,he,hr⟩
    have bound := shapeLower e he es
    rw [← hs] at bound
    have dbl : e 0 + e 0 ≤ (es.map e).sum := by
      calc e 0 + e 0 = e 0 * (1+1) := by rw [mul_add_one, mul_one]
           _ ≤ _ := (mul_le_mul_right ((add_le_add_iff_left 1).2 (one_le_iff_pos.2 hi)) _).trans bound
    have fix := eps_of_long h hx dbl hr
    have hix := small.trans_le (epsilon_zero_le_of_omega0_opow_le fix.le)
    obtain ⟨z,hz⟩ := (h.long hi hix).1 (h.interval hr
      (le_mul_left _ (zero_lt_one.trans_le le_self_add)) bound)
    rw [← hz]
    exact veblen_le_veblen_iff_right.2 zero_le

/-- The infinite-shape rows ending in a positive exponent have this same raw rank. -/
theorem bridge_positive_shape (h : WilkenReachLaws R) (es : List ℕ) (j : ℕ) :
    let s := es ++ [j+1]
    HasRankRaw (pat4 (place4 (arcTerm s))) (veblen (shapeOrd s) 0) ∧
      IsLeast {a | SingleArcAt R s a} (veblen (shapeOrd s) 0) := by
  have hω : ω ≤ shapeOrd (es ++ [j+1]) := by
    rw [shapeOrd_append]
    apply le_trans _ le_add_self
    simpa only [opow_one] using opow_le_opow_right omega0_pos
      (show (1 : Ordinal.{0}) ≤ ((j+1 : ℕ) : Ordinal.{0}) by exact_mod_cast Nat.succ_pos j)
  exact ⟨bridge_append_pos es j, singleArc_isLeast h _ (omega0_pos.trans_le hω)
    (one_add_of_omega0_le hω)⟩

/-- The same bridge for infinite shapes ending in a zero exponent. -/
theorem bridge_zero_shape (h : WilkenReachLaws R) (es : List ℕ)
    (hω : ω ≤ shapeOrd (es ++ [0])) :
    let s := es ++ [0]
    HasRankRaw (pat4 (place4 (arcTermSucc s))) (veblen (shapeOrd s) 0) ∧
      IsLeast {a | SingleArcAt R s a} (veblen (shapeOrd s) 0) := by
  exact ⟨by simpa only [one_add_of_omega0_le hω] using bridge_append_zero es,
    singleArc_isLeast h _ (omega0_pos.trans_le hω) (one_add_of_omega0_le hω)⟩


/-- Square reach is precisely the diagonal Veblen fixed-point property above one. -/
theorem square_reach_iff (h : WilkenReachLaws R) {a : Ordinal.{0}} (ha : 1 < a) :
    R a (a*a) ↔ veblen a 0 = a := by
  have pos := zero_lt_one.trans ha
  have below : a ≤ a*a := le_mul_left a pos
  constructor
  · intro hr
    have dbl : a+a ≤ a*a := by
      simpa only [mul_add_one, mul_one] using
        mul_le_mul_right (Order.add_one_le_of_lt ha) a
    have ea := eps_of_long h pos dbl hr
    have lim : IsSuccLimit a := ea ▸ isSuccLimit_opow_left isSuccLimit_omega0 pos.ne'
    have p : IsPrincipal (· + ·) a := ea ▸ isPrincipal_add_omega0_opow a
    apply le_antisymm _ (left_le_veblen _ _)
    apply (isNormal_veblen_zero.le_iff_forall_le lim).2
    intro i hi
    have hs := lim.add_one_lt hi
    have right := mul_le_mul_right (p ha hs).le a
    have hlow : a ≤ a * (1+(i+1)) := le_mul_left _ (zero_lt_one.trans_le le_self_add)
    have mem := (h.long (show 0 < i+1 from zero_le.trans_lt (lt_add_one i)) hs).1
      (h.interval hr hlow right)
    have fix := (mem_range_veblen (zero_le.trans_lt (lt_add_one i)).ne').1 mem i (lt_add_one i)
    exact (veblen_le_veblen_iff_right.2 zero_le).trans fix.le
  · intro fix
    have ea : ω ^ a = a := by
      rw [← veblen_zero_apply, ← fix]
      simpa only [fix] using veblen_veblen_of_lt pos (0 : Ordinal.{0})
    have lim : IsSuccLimit a := ea ▸ isSuccLimit_opow_left isSuccLimit_omega0 pos.ne'
    have p : IsPrincipal (· + ·) a := ea ▸ isPrincipal_add_omega0_opow a
    apply h.cofinal below (isSuccLimit_mul_right pos lim)
    intro c hc
    obtain ⟨i,hi,hci⟩ := ((isNormal_mul_right pos).lt_iff_exists_lt lim).1 hc
    let j := max i 1
    have hj : j < a := max_lt hi ha
    have jp : 0 < j := zero_lt_one.trans_le (le_max_right _ _)
    have m : a ∈ Set.range (veblen j) := ⟨a, by
      simpa only [fix] using veblen_veblen_of_lt hj (0 : Ordinal.{0})⟩
    exact ⟨a * (1+j), hci.le.trans (mul_le_mul_right ((le_max_left i 1).trans le_add_self) a),
      (mul_lt_mul_iff_right₀ pos).2 (p ha hj), (h.long jp hj).2 m⟩

/-- Every source strictly between one and Γ₀ has a uniform bound below Γ₀
on its whole reach. The square of the source is already such a bound. -/
theorem reach_bounded_below_gamma (h : WilkenReachLaws R) {a : Ordinal.{0}}
    (ha : 1 < a) (hg : a < Γ₀) : a*a < Γ₀ ∧ ∀ c, R a c → c < a*a := by
  have gfix := veblen_gamma_zero (0 : Ordinal.{0})
  have geps : ω ^ (Γ₀ : Ordinal.{0}) = Γ₀ := by
    rw [← veblen_zero_apply]
    simpa only [gfix] using veblen_veblen_of_lt (gamma_pos (o := (0 : Ordinal.{0}))) (0 : Ordinal.{0})
  have pm : IsPrincipal (· * ·) (Γ₀ : Ordinal.{0}) := by
    simpa only [geps] using isPrincipal_mul_omega0_opow_opow (Γ₀ : Ordinal.{0})
  refine ⟨pm hg hg, fun c hr => ?_⟩
  by_contra! hc
  have fix := (square_reach_iff h ha).1 (h.interval hr (le_mul_left a (zero_lt_one.trans ha)) hc)
  exact hg.not_ge (gamma_zero_le_of_veblen_le fix.le)

/-- The exponent factorization alone forces a partner above an epsilon source
to be at least its square. This ordinal calculation uses no reach axiom. -/
theorem square_le_of_partner_factor {a b k : Ordinal.{0}} (hab : a < b) (ea : ω ^ a = a)
    (hk : k ≠ 0) (eqb : b = ω ^ (ω ^ a * k)) : a*a ≤ b := by
  rw [ea] at eqb
  have k1 : 1 < k := (one_le_iff_pos.2 (pos_iff_ne_zero.2 hk)).lt_of_ne fun he => by
    rw [← he, mul_one, ea] at eqb
    exact hab.ne eqb.symm
  calc a*a = ω ^ (a * (1+1)) := by rw [mul_add_one, mul_one, opow_add, ea]
       _ ≤ ω ^ (a*k) := opow_le_opow_right omega0_pos (mul_le_mul_right (Order.add_one_le_of_lt k1) a)
       _ = b := eqb.symm

/-- A partner larger than an epsilon source and reaching the sum is at least its square. -/
theorem square_le_partner (h : WilkenReachLaws R) {a b : Ordinal.{0}}
    (ha : 0 < a) (hab : a < b) (ea : ω ^ a = a) (hr : R b (b+a)) : a*a ≤ b := by
  obtain ⟨k,hk,eqb⟩ := (h.short ha hab).1 hr
  exact square_le_of_partner_factor hab ea hk eqb

/-- The positive gadget exists exactly at the gamma numbers. At each such
source its least possible partner is its square. -/
theorem gamma_gadget_iff (h : WilkenReachLaws R) {a : Ordinal.{0}} (ha : 0 < a) :
    (∃ b, a < b ∧ R a (b+a) ∧ R b (b+a)) ↔ veblen a 0 = a := by
  constructor
  · rintro ⟨b,hab,hr,hs⟩
    have ea := eps_of_long h ha (add_le_add_left hab.le a) hr
    have one := one_lt_omega0.trans ((omega0_lt_epsilon 0).trans_le
      (epsilon_zero_le_of_omega0_opow_le ea.le))
    exact (square_reach_iff h one).1 (h.interval hr (le_mul_left _ ha)
      ((square_le_partner h ha hab ea hs).trans le_self_add))
  · intro fix
    obtain ⟨j,hj⟩ := mem_range_gamma.2 fix
    have one : 1 < a := hj ▸ one_lt_omega0.trans (omega0_lt_gamma j)
    have ea : ω ^ a = a := by
      rw [← veblen_zero_apply]
      simpa only [fix] using veblen_veblen_of_lt ha (0 : Ordinal.{0})
    have hab : a < a*a := by simpa using (mul_lt_mul_iff_right₀ ha).2 one
    have hb : R (a*a) (a*a+a) := (h.short ha hab).2 ⟨1+1, (zero_lt_one.trans_le le_self_add).ne', by
      rw [ea, mul_add_one, mul_one, opow_add, ea]⟩
    exact ⟨a*a,hab,h.trans ((square_reach_iff h one).2 fix) hb,hb⟩

/-- The literal gamma gadget has rank Γ₀. Its least source is Γ₀ and, at
that source, its least partner is Γ₀². -/
theorem bridge_gamma_gadget (h : WilkenReachLaws R) :
    HasRankRaw (pat5 (place5 (gadgetTermSucc 1 []))) (Γ₀ : Ordinal.{0}) ∧
    IsLeast {a | 0 < a ∧ ∃ b, a < b ∧ R a (b+a) ∧ R b (b+a)} Γ₀ ∧
    IsLeast {b | Γ₀ < b ∧ R Γ₀ (b+Γ₀) ∧ R b (b+Γ₀)} (Γ₀ * Γ₀) := by
  have hg := veblen_gamma_zero (0 : Ordinal.{0})
  have ep : ω ^ (Γ₀ : Ordinal.{0}) = Γ₀ := by
    rw [← veblen_zero_apply]
    simpa only [hg] using veblen_veblen_of_lt (gamma_pos (o := (0 : Ordinal.{0}))) (0 : Ordinal.{0})
  have one := one_lt_omega0.trans (omega0_lt_gamma (0 : Ordinal.{0}))
  have hab : (Γ₀ : Ordinal.{0}) < Γ₀ * Γ₀ := by simpa using (mul_lt_mul_iff_right₀ (gamma_pos (o := (0 : Ordinal.{0})))).2 one
  have hs : R (Γ₀ * Γ₀) (Γ₀ * Γ₀ + Γ₀) := (h.short gamma_pos hab).2
    ⟨1+1, (zero_lt_one.trans_le le_self_add).ne', by rw [ep, mul_add_one, mul_one, opow_add, ep]⟩
  have hr := h.trans ((square_reach_iff h one).2 hg) hs
  refine ⟨bridge_gadget_gamma0, ⟨⟨gamma_pos,_,hab,hr,hs⟩,?_⟩, ⟨⟨hab,hr,hs⟩,?_⟩⟩
  · rintro a ⟨ha,hb⟩
    exact gamma_zero_le_of_veblen_le ((gamma_gadget_iff h ha).1 hb).le
  · rintro b ⟨hb,_,hbr⟩
    exact square_le_partner h gamma_pos hb ep hbr

/-- A shape that can be reflected to a smaller positive source cannot be
passed strictly by its least Veblen source. The two inputs specialize the
original finite-diagram lemmas `pull_shape` (zero parameters) and
`veblen_le_of_reach_shape`. No Wilken reach characterization is needed. -/
theorem singleArc_reach_ceiling {es : List ℕ} {ξ : Ordinal.{0}}
    (pull : ∀ {a c}, 0 < a → R a c → a * shapeOrd es < c →
      ∃ y w, y < a ∧ 0 < y ∧ y * shapeOrd es ≤ w ∧ R y w)
    (lower : ∀ {y w}, 0 < y → y * shapeOrd es ≤ w → R y w → veblen ξ 0 ≤ y)
    {c} (hr : R (veblen ξ 0) c) : c ≤ veblen ξ 0 * shapeOrd es := by
  by_contra! hc
  obtain ⟨y,w,hy,hy0,hw,hr'⟩ := pull veblen_pos hr hc
  exact hy.not_ge (lower hy0 hw hr')

end LogicUnity.Lanes.AstraA6
