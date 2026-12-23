import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimSlow

/-!
# The two hierarchies have the same sets below δ exactly for ample δ

`number_mem`: for closed δ, each set T b with b < δ is an element of L_δ[N]. `exists_slow`: if δ ≤ mu s Λ, there are a predicate N and a set of
ordinals X in level ω·(s + s·Λ + 1) + 3 that is not T b for any b < δ. `same_sets_iff`: **for closed δ the sets T b with b < δ are the bounded
sets of ordinals of L_δ[N] for every N iff δ is ample**, that is, iff ω^δ = δ. `limC_fails`: so for δ = ω^(ω^(a+ω)), a closed limit of closed
ordinals, this is false for some N. `add_omega_fails`: for δ = γ + ω, γ a limit, it is false for every N.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open Rel (Lev cls os)

set_option autoImplicit false

universe u

/-! ### From numbers to sets -/

/-- **For closed δ, the sets T b with b < δ are elements of L_δ[N].** -/
theorem number_mem {N : Set (Set Ordinal.{u})} {d b : Ordinal.{u}} (hd : Closed d) (hb : b < d) : os b (T N b) ∈ Lev (cls N) d := by
  refine Rel.lev_mono ?_ (Rel.hier_mem pairRule N b)
  exact_mod_cast (hd.nat (hd.mul hd.omega_lt hb) 3).le

/-! ### The steps μ ↦ pr 0 (μ+1) -/

theorem le_pr (a b : Ordinal.{u}) : b ≤ pr a b := by simpa using pi2_le (pr a b)

theorem mu_base (s i : Ordinal.{u}) : s ≤ mu s i := le_of_forall_lt fun _ h => lt_mu.mpr (.inl h)

theorem pr_le_mu {s i j : Ordinal.{u}} (h : j < i) : pr 0 (mu s j + 1) ≤ mu s i := le_of_forall_lt fun _ k => lt_mu.mpr (.inr ⟨j, h, k⟩)

theorem mu_mono {s i j : Ordinal.{u}} (h : j < i) : mu s j < mu s i :=
  (lt_add_of_pos_right _ one_pos).trans_le ((le_pr 0 _).trans (pr_le_mu h))

theorem mu_limit {s i b : Ordinal.{u}} (hi : Order.IsSuccLimit i) (h : b < mu s i) : ∃ j < i, b < mu s j := by
  rcases lt_mu.mp h with k | ⟨j, hj, k⟩
  · exact ⟨0, hi.bot_lt, k.trans_le (mu_base s 0)⟩
  · exact ⟨_, hi.succ_lt hj, k.trans_le (pr_le_mu (Order.lt_succ j))⟩

theorem mu_closed {s i : Ordinal.{u}} (hi : Order.IsSuccLimit i) : Closed (mu s i) := by
  have key {a b : Ordinal.{u}} (ha : a < mu s i) (hb : b < mu s i) : pr a b < mu s i := by
    obtain ⟨j, hj, k⟩ := mu_limit hi (max_lt ha hb)
    refine (pr_lt_max ?_).trans_le (pr_le_mu hj)
    rw [max_eq_right (zero_le (a := mu s j + 1))]
    exact k.trans (lt_add_of_pos_right _ one_pos)
  have pos : 0 < mu s i := zero_le.trans_lt (mu_mono hi.bot_lt)
  refine ⟨(lim_iff _).mpr ⟨pos.ne', isSuccPrelimit_iff_omega0_dvd.mp (Order.isSuccPrelimit_iff_succ_lt.mpr fun b hb => ?_)⟩,
    fun a ha b hb => ⟨pr a b, key ha hb, lim_pr a b, g_pr a b⟩⟩
  obtain ⟨j, hj, k⟩ := mu_limit hi hb
  exact (Order.succ_le_of_lt k).trans_lt (mu_mono hj)

theorem mu_limC {s i : Ordinal.{u}} (h0 : 0 < i) (h : ∀ j < i, j + ω < i) : LimC (mu s i) := by
  have hi : Order.IsSuccLimit i := ⟨fun m => h0.ne' (le_antisymm (m zero_le) zero_le),
    Order.isSuccPrelimit_iff_succ_lt.mpr fun j hj => lt_of_le_of_lt (by
      rw [Order.succ_eq_add_one]; gcongr; exact one_lt_omega0.le) (h j hj)⟩
  refine ⟨mu_closed hi, fun x hx => ?_⟩
  obtain ⟨j, hj, k⟩ := mu_limit hi hx
  exact ⟨_, k.trans (mu_mono (lt_add_of_pos_right _ omega0_pos)), mu_mono (h j hj), mu_closed (isSuccLimit_add _ isSuccLimit_omega0)⟩

theorem mu_small {κ : Cardinal.{u}} (r : κ.IsRegular) (h : ℵ₀ < κ) {s : Ordinal.{u}} (hs : s < κ.ord) (i : Ordinal.{u}) (hi : i < κ.ord) :
    mu s i < κ.ord := by
  have hκ := closed_card h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨t, t1, t2⟩ := bound r hi (fun j => pr 0 (mu s j + 1)) fun j hj =>
      hκ.pr hκ.zero (by simpa using hκ.nat (ih j hj (hj.trans hi)) 1)
    refine lt_of_le_of_lt (le_of_forall_lt fun b hb => ?_) (max_lt hs t1)
    rcases lt_mu.mp hb with k | ⟨j, hj, k⟩
    · exact k.trans_le (le_max_left _ _)
    · exact (k.trans_le (t2 j hj)).trans_le (le_max_right _ _)

/-! ### A set without a number -/

theorem exists_onto {s B : Ordinal.{u}} (h : B.card ≤ s.card) : ∃ f : Ordinal.{u} → Ordinal.{u}, ∀ b < B, ∃ r < s, f r = b := by
  rw [← mk_toType, ← mk_toType, Cardinal.le_def] at h
  obtain ⟨g⟩ := h
  let G (b : Ordinal.{u}) : Ordinal.{u} := if h : b < B then (ToType.mk.symm (g (ToType.mk ⟨b, h⟩))).1 else 0
  have Gs (b : Ordinal.{u}) (hb : b < B) : G b < s := by
    simp only [G, dif_pos hb]; exact (ToType.mk.symm (g (ToType.mk ⟨b, hb⟩))).2
  have inj : InjOn G (Iio B) := by
    intro a ha b hb e
    simp only [G, dif_pos (show a < B from ha), dif_pos (show b < B from hb)] at e
    have := g.injective (ToType.mk.symm.injective (Subtype.ext e))
    exact congrArg Subtype.val (ToType.mk.injective this)
  exact ⟨Function.invFunOn G (Iio B), fun b hb => ⟨G b, Gs b hb, inj.leftInvOn_invFunOn hb⟩⟩

/-- **A predicate N and a set without a number.** N is a family of subsets of P = s + s·Λ, and X is a subset of P + 1 in level ω·(P+1) + 3. -/
theorem exists_slow {s i : Ordinal.{u}} (hs : ω ≤ s) (hi : i < (Order.succ s.card).ord) :
    ∃ N : Set (Set Ordinal.{u}), (∀ X ∈ N, X ⊆ Iio (s + s * i)) ∧ ∃ X ⊆ Iio (Order.succ (s + s * i)),
      os (Order.succ (s + s * i)) X ∈ Lev (cls N) (ω * Order.succ (s + s * i) + 3) ∧ ∀ b < mu s i, T N b ≠ X := by
  have s0 : 0 < s := omega0_pos.trans_le hs
  have c0 : ℵ₀ ≤ s.card := by simpa using card_le_card hs
  have reg : (Order.succ s.card).IsRegular := isRegular_succ c0
  have big : ℵ₀ < Order.succ s.card := c0.trans_lt (Order.lt_succ _)
  have hκ := closed_card big
  have ss : s < (Order.succ s.card).ord := lt_ord.mpr (Order.lt_succ _)
  have ex (j : Ordinal.{u}) (hj : j < i) : ∃ f : Ordinal.{u} → Ordinal.{u}, ∀ b < pr 0 (mu s j + 1), ∃ r < s, f r = b :=
    exists_onto (Order.lt_succ_iff.mp (lt_ord.mp (hκ.pr hκ.zero (by simpa using hκ.nat (mu_small reg big ss j (hj.trans hi)) 1))))
  choose! f hf using ex
  let e (p : Ordinal.{u}) : Ordinal.{u} := f ((p - s) / s) ((p - s) % s)
  obtain ⟨β, hβ⟩ := exists_bit (fun p => s ≤ p ∧ p < s + s * i) e
  refine ⟨Nb β, ?_, Cod β (s + s * i), fun x hx => Order.lt_succ_iff.mpr (cod_le hx), cod_mem _,
    no_number hβ i le_rfl (fun j hj b hb => ?_) _ le_rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ x hx
    exact (cod_le hx).trans_lt ((hβ p).mp hp).1.2
  · obtain ⟨r, hr, er⟩ := hf j hj b hb
    refine ⟨r, hr, ?_⟩
    have h1 : s + s * j + r - s = s * j + r := by rw [add_assoc, Ordinal.add_sub_cancel]
    have h2 : (s * j + r) / s = j := by rw [Ordinal.mul_add_div _ s0.ne', Ordinal.div_eq_zero_of_lt hr, add_zero]
    have h3 : (s * j + r) % s = r := by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr]
    simp only [e, h1, h2, h3]; exact er

/-! ### Exactly the ample ordinals -/

/-- **A closed δ that is not ample.** There are a predicate N, a family of subsets of some P < δ, and a set of ordinals in L_δ[N] that is not
T b for any b < δ. -/
theorem not_ample {d : Ordinal.{u}} (hd : Closed d) (h : ¬ Ample d) : ∃ N : Set (Set Ordinal.{u}), ∃ P < d, (∀ X ∈ N, X ⊆ Iio P) ∧
    ∃ X ⊆ Iio (Order.succ P), os (Order.succ P) X ∈ Lev (cls N) d ∧ ∀ b < d, T N b ≠ X := by
  unfold Ample at h
  push Not at h
  obtain ⟨D, hD, no⟩ := h
  have w := hd.omega_lt
  let s := max D ω
  have sd : s < d := max_lt hD w
  have one : (1 : Ordinal.{u}) < d := one_lt_omega0.trans w
  let i (x : Ordinal.{u}) : Ordinal.{u} := ω * ω * (x + 1)
  have im {x y : Ordinal.{u}} (l : x < y) : i x < i y := by
    have : x + 1 < y + 1 := by simpa using l
    simp only [i]; gcongr
    exact mul_pos omega0_pos omega0_pos
  have i1 {x : Ordinal.{u}} (hx : x < d) : i x < d := hd.mul (hd.mul w w) (hd.add hx one)
  have ssd : s * s < d := hd.mul sd sd
  have le : d ≤ mu s (i (s * s)) := by
    by_contra c
    have c := not_le.mp c
    have DD : D * D ≤ s * s := mul_le_mul' (le_max_left _ _) (le_max_left _ _)
    refine no (fun x => mu s (i x)) ⟨fun x _ => ?_, fun x hx => ?_, fun x _ => ?_, fun x y l _ => mu_mono (im l)⟩
    · refine (le_max_left D ω).trans_lt ((mu_base s 0).trans_lt (mu_mono ?_))
      exact mul_pos (mul_pos omega0_pos omega0_pos) (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos))
    · rcases (hx.trans DD).lt_or_eq with l | l
      · exact (mu_mono (im l)).trans c
      · rw [l]; exact c
    · refine mu_limC (mul_pos (mul_pos omega0_pos omega0_pos) (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos))) fun j hj => ?_
      have e : i x = ω * (ω * (x + 1)) := mul_assoc _ _ _
      have lim : Order.IsSuccLimit (ω * (x + 1)) := by
        refine isSuccLimit_mul_left isSuccLimit_omega0 (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ one_pos))
      rw [e] at hj ⊢
      obtain ⟨k, hk, l⟩ := (lt_mul_iff_of_isSuccLimit lim).mp hj
      calc j + ω ≤ ω * k + ω := by gcongr
        _ = ω * (k + 1) := by rw [mul_add, mul_one]
        _ < ω * (ω * (x + 1)) := by gcongr; exacts [omega0_pos, lim.succ_lt hk]
  have c0 : ℵ₀ ≤ s.card := by rw [← card_omega0]; exact card_le_card (le_max_right D ω)
  have hκ := closed_card (c0.trans_lt (Order.lt_succ s.card))
  have ss : s < (Order.succ s.card).ord := lt_ord.mpr (Order.lt_succ _)
  have hi : i (s * s) < (Order.succ s.card).ord :=
    hκ.mul (hκ.mul hκ.omega_lt hκ.omega_lt) (hκ.add (hκ.mul ss ss) (one_lt_omega0.trans hκ.omega_lt))
  obtain ⟨N, hN, X, hX, k1, k2⟩ := exists_slow (le_max_right D ω) hi
  have hP : s + s * i (s * s) < d := hd.add sd (hd.mul sd (i1 ssd))
  refine ⟨N, _, hP, hN, X, hX, Rel.lev_mono ?_ k1, fun b hb => k2 b (hb.trans_le le)⟩
  exact_mod_cast (hd.nat (hd.mul w (hd.isLimit.succ_lt hP)) 3).le

/-- **The two hierarchies have the same bounded sets of ordinals below a closed δ, for every predicate N, iff δ is ample.** -/
theorem same_sets_iff {d : Ordinal.{u}} (hd : Closed d) : Ample d ↔ ∀ (N : Set (Set Ordinal.{u})) (X : Set Ordinal.{u}),
    (∃ b < d, T N b = X) ↔ ∃ b < d, X ⊆ Iio b ∧ os b X ∈ Lev (cls N) d := by
  refine ⟨fun h N X => same_sets h X, fun h => ?_⟩
  by_contra c
  obtain ⟨N, P, hP, -, X, hX, k1, k2⟩ := not_ample hd c
  obtain ⟨b, hb, e⟩ := (h N X).mpr ⟨_, hd.isLimit.succ_lt hP, hX, k1⟩
  exact k2 b hb e

/-- **The same for elements of levels**: for closed δ, the set of ordinals of each element of a level below δ is T b for some b < δ, for every N,
iff ω^δ = δ. -/
theorem number_iff {d : Ordinal.{u}} (hd : Closed d) : ω ^ d = d ↔ ∀ N : Set (Set Ordinal.{u}), ∀ a < d, ∀ y ∈ Lev (cls N) a,
    ∃ b < d, T N b = {o | o.toZFSet ∈ y} := by
  rw [← ample_iff hd.zero]
  refine ⟨fun h N a ha y hy => number h ha hy, fun h => ?_⟩
  by_contra c
  obtain ⟨N, P, hP, -, X, hX, k1, k2⟩ := not_ample hd c
  rw [Rel.lev_limit hd.isLimit] at k1
  simp only [mem_iUnion, mem_Iio, exists_prop] at k1
  obtain ⟨a, ha, k1⟩ := k1
  obtain ⟨b, hb, e⟩ := h N a ha _ k1
  refine k2 b hb (e.trans ?_)
  ext o
  exact Rel.ord_os.trans ⟨fun k => k.2, fun k => ⟨hX k, k⟩⟩

/-- **A closed limit of closed ordinals is not enough.** For δ = ω^(ω^(a+ω)) there are N and a set of ordinals in L_δ[N] without a number
below δ. -/
theorem limC_fails (a : Ordinal.{u}) : ∃ d, a < d ∧ LimC d ∧ ∃ N : Set (Set Ordinal.{u}), ∃ P < d, (∀ X ∈ N, X ⊆ Iio P) ∧
    ∃ X ⊆ Iio (Order.succ P), os (Order.succ P) X ∈ Lev (cls N) d ∧ ∀ b < d, T N b ≠ X :=
  have h := limC_not_ample a
  ⟨_, h.1, h.2.1, not_ample h.2.1.1 h.2.2⟩

/-! ### δ = γ + ω -/

/-- **For δ = γ + ω, γ a limit, the sets of L_δ[N] have no numbers below δ, for any N**: one of the 17 sets γ ∖ k, k ≤ 16, is not T b for any
b < δ. They are elements of level γ + 1. -/
theorem add_omega_fails (N : Set (Set Ordinal.{u})) {c : Ordinal.{u}} (hc : Order.IsSuccLimit c) :
    ∃ X ⊆ Iio c, os c X ∈ Lev (cls N) (Order.succ c) ∧ ∀ b < c + ω, T N b ≠ X := by
  have hl : Lim c := (lim_iff c).mpr ⟨hc.bot_lt.ne', isSuccPrelimit_iff_omega0_dvd.mp hc.isSuccPrelimit⟩
  have w : ω ≤ c := omega0_le_of_isSuccLimit hc
  have nat (k : ℕ) : (k : Ordinal.{u}) < c := (natCast_lt_omega0 k).trans_le w
  let X (k : ℕ) : Set Ordinal.{u} := {x | (k : Ordinal.{u}) ≤ x ∧ x < c}
  by_contra no
  push Not at no
  have mem (k : ℕ) : os c (X k) ∈ Lev (cls N) (Order.succ c) := by
    obtain ⟨y, hy, e⟩ := Rel.lev_cut (V := cls N) (a := c) (Rel.and' (Rel.ordF 1) (Rel.not' (Rel.mem' 1 0)) : Rel.F 2)
      ![⟨_, (Rel.ord_mem c k).mpr (nat k)⟩]
    have : y = os c (X k) := by
      ext z
      rw [e, Rel.mem_os]
      have key (hz : z ∈ Lev (cls N) c) := Rel.tr_ordF (V := cls N) (Rel.lev_transitive c) (1 : Fin 2)
        (Fin.snoc ![⟨_, (Rel.ord_mem c k).mpr (nat k)⟩] ⟨z, hz⟩)
      constructor
      · rintro ⟨hz, h⟩
        rw [Rel.In', Rel.tr_and, Rel.tr_not] at h
        have o : z.IsOrdinal := (key hz).mp h.1
        have h2 : ¬ z ∈ (k : Ordinal.{u}).toZFSet := h.2
        rw [← o.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff] at h2
        exact ⟨z.rank, Rel.rank_lt hz, ⟨not_lt.mp h2, Rel.rank_lt hz⟩, o.toZFSet_rank_eq⟩
      · rintro ⟨x, hx, h, rfl⟩
        have hz := (Rel.ord_mem (V := cls N) c x).mpr hx
        refine ⟨hz, ?_⟩
        rw [Rel.In', Rel.tr_and, Rel.tr_not]
        refine ⟨(key hz).mpr (ZFSet.isOrdinal_toZFSet x), fun h2 => ?_⟩
        exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.mp h2) (not_lt.mpr h.1)
    exact this ▸ hy
  have ex (k : ℕ) : ∃ n : ℕ, n < 16 ∧ T N (c + n) = X k := by
    obtain ⟨b, hb, e⟩ := no (X k) (fun x h => h.2) (mem k)
    have cb : c ≤ b := by
      by_contra l
      have h := max_lt (nat k) (not_le.mp l)
      have : max (k : Ordinal.{u}) b ∈ T N b := e ▸ ⟨le_max_left _ _, h⟩
      exact absurd (show max (k : Ordinal.{u}) b < b from T_sub b this) (not_lt.mpr (le_max_right _ _))
    obtain ⟨x, rfl⟩ := exists_add_of_le cb
    obtain ⟨n, rfl⟩ := lt_omega0.mp (by simpa using hb : x < ω)
    refine ⟨n, not_le.mp fun hn => ?_, e⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have h : (k : Ordinal.{u}) ∈ T N (c + (m+1 : ℕ)) := e ▸ ⟨le_rfl, nat k⟩
    obtain ⟨l, ll, j, -, j2, ej, -⟩ := ((T_rule _ _).mp h).2 (c + m) (by rw [Order.succ_eq_add_one, add_assoc]; push_cast; rfl)
    have := (lim_unique hl ll ej).2
    omega
  choose n hn e using ex
  obtain ⟨x, hx, y, hy, ne, exy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range 17) (t := Finset.range 16)
    (by simp) (f := n) (fun k _ => by simpa using hn k)
  have key {x y : ℕ} (l : x < y) (exy : n x = n y) : False := by
    have h : X x = X y := by rw [← e x, ← e y, exy]
    have : (x : Ordinal.{u}) ∈ X y := h ▸ ⟨le_rfl, nat x⟩
    exact absurd (by exact_mod_cast this.1 : y ≤ x) (not_le.mpr l)
  rcases lt_or_gt_of_ne ne with l | l
  · exact key l exy
  · exact key l exy.symm

end LogicUnity.CrossRepo.MainCoitPart
