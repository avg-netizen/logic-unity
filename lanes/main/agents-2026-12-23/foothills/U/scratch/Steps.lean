import LogicUnity.CrossRepo.RoadFoothillsMonadic

/-!
# How far up the tower for depth `n`

A foothill (region U, lane F, 26 December 2026). Order 1 only, over the order alone; nothing on orders 2 and 3, on labelled patterns, or
on the systems E and I.

The check of `RoadFoothillsCertificate` succeeds from some step of the tower `0, 1, ω, ω ^ ω, …` on. Here are bounds for this step.

* `lower`: **for first-order types of depth `n` the check fails at each step `j ≤ 2 ^ n - 2`.** Reason: with `n` quantifiers one can say that there is a chain of
  `2 ^ n - 1` points, each reaching the next (`Dy`: split the chain in the middle), and there is a chain of `2 ^ n - 1` points below `ω ^ a` iff `a` is above the step `2 ^ n - 2` (`chain_down`, `chain_up`). `lower_monadic`: the same with quantifiers over sets.
* `upper`: **for each `Cong` with `N` classes the check succeeds at each step `j ≥ N ^ 2`.** Reason: the class of `M a` never returns to an earlier value (`new_value`), and
  between two changes the set of the classes of the reaches grows with each step of the tower or never again (`closed_up`).
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSteps
open Ordinal hiding add
open Set RoadFoothillsRule RoadFoothillsTypes RoadFoothillsTower RoadFoothillsFamily RoadFoothillBase.Jump
open RoadFoothillsCertificate (split succ_eps tower tower_succ tower_lt tower_mono)

/-- `k` steps of the tower, from `z` on. -/
noncomputable def E (k : ℕ) (z : O) : O := (fun a : O => ω ^ a)^[k] z

theorem E_succ (k : ℕ) (z : O) : E (k + 1) z = ω ^ E k z := Function.iterate_succ_apply' _ _ _
theorem E_add (i j : ℕ) (z : O) : E (i + j) z = E i (E j z) := Function.iterate_add_apply _ _ _ _
theorem E_mono (k : ℕ) {x y : O} (h : x ≤ y) : E k x ≤ E k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [E_succ, E_succ]; exact pow_mono ih
theorem E_le {i j : ℕ} (h : i ≤ j) (z : O) : E i z ≤ E j z :=
  (monotone_nat_of_le_succ (f := fun k => E k z) fun k => by rw [E_succ]; exact right_le_opow _ one_lt_omega0) h
theorem E_lt (k : ℕ) {z : O} (h : z < ε₀) : E k z < ε₀ := by
  induction k with
  | zero => exact h
  | succ k ih => rw [E_succ]; exact pow_eps ih

/-! ### Lower bound: chains with `2 ^ n - 1` points need only depth `n` -/

/-- `x` is before `y` and reaches it; `none` is no condition. -/
def S (A : Str.{1}) : Option A.C → Option A.C → Prop
  | some x, some y => A.lt x y ∧ A.r x y
  | _, _ => True

theorem S_none {A : Str.{1}} (u : Option A.C) : S A u none := by cases u <;> trivial

/-- There is a chain of `2 ^ n - 1` points between `u` and `v`: said with `n` quantifiers. -/
def Dy (A : Str.{1}) : ℕ → Option A.C → Option A.C → Prop
  | 0, _, _ => True
  | n + 1, u, v => ∃ x, S A u (some x) ∧ S A (some x) v ∧ Dy A n u (some x) ∧ Dy A n (some x) v

/-- `u` and `u'` are both absent, or a pair of `s`. -/
def Pa {A B : Str.{1}} (s : Set (A.C × B.C)) (u : Option A.C) (u' : Option B.C) : Prop := (u = none ∧ u' = none) ∨ ∃ p ∈ s, u = some p.1 ∧ u' = some p.2

theorem Pa.S {A B : Str.{1}} {s : Set (A.C × B.C)} (h : Eqv A B 0 s) {u v : Option A.C} {u' v' : Option B.C} (hu : Pa s u u') (hv : Pa s v v') (k : S A u v) : S B u' v' := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩
  · trivial
  rcases hv with ⟨rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩
  · trivial
  · exact ⟨(h p hp q hq).2.1.1 k.1, (h p hp q hq).2.2.1 k.2⟩

theorem Dy.map {A B : Str.{1}} : ∀ {n : ℕ} {s : Set (A.C × B.C)}, Eqv A B n s → ∀ {u v : Option A.C} {u' v' : Option B.C}, Pa s u u' → Pa s v v' → Dy A n u v → Dy B n u' v'
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, s, h, u, v, u', v', hu, hv, ⟨x, h1, h2, h3, h4⟩ => by
      obtain ⟨y, hy⟩ := h.1 x
      have k0 := hy.le (Nat.zero_le n)
      have up : ∀ {w w'}, Pa s w w' → Pa (insert (x, y) s) w w' := fun h => h.imp_right fun ⟨p, hp, e⟩ => ⟨p, .inr hp, e⟩
      have px : Pa (insert (x, y) s) (some x) (some y) := .inr ⟨(x, y), .inl rfl, rfl, rfl⟩
      exact ⟨y, Pa.S k0 (up hu) px h1, Pa.S k0 px (up hv) h2, Dy.map hy (up hu) px h3, Dy.map hy px (up hv) h4⟩

/-- The last exponent. -/
noncomputable def ex (x : O) : O := by classical exact if h : x ≠ 0 then (last_exists x h).choose_spec.choose else 0

theorem ex_spec {x : O} (h : x ≠ 0) : ∃ θ, x = θ + ω ^ ex x := by
  rw [ex, dif_pos h]; exact ⟨_, (last_exists x h).choose_spec.choose_spec⟩

/-- A point that reaches a later point has a last exponent one step of the tower higher. -/
theorem chain_step {x y : O} (x0 : x ≠ 0) (hx : x < ε₀) (l : x < y) (h : Rel x y) : ω ^ ex y ≤ ex x := by
  obtain ⟨θ, hθ⟩ := ex_spec x0
  obtain ⟨θ', hθ'⟩ := ex_spec (bot_le.trans_lt l).ne'
  have h2 := ((rel_iff hθ).1 h).2
  obtain ⟨ξ, rfl⟩ := exists_add_of_le l.le
  have ξ0 : ξ ≠ 0 := by rintro rfl; rw [add_zero] at l; exact l.ne rfl
  obtain ⟨θ₂, e₂, h3⟩ := last_exists ξ ξ0
  have e : e₂ = ex (x + ξ) := by
    refine last_unique (θ := x + θ₂) (θ' := θ') ?_
    rw [add_assoc, ← h3]; exact hθ'
  rw [← e]
  have k : ω ^ e₂ ≤ ρ (ex x) := (by rw [h3]; exact le_add_self : ω ^ e₂ ≤ ξ).trans (le_of_add_le_add_left h2)
  have e0 : ex x ≠ 0 := fun h0 => by
    rw [h0, ρ_zero] at k; exact absurd k (not_le.2 (opow_pos _ omega0_pos))
  have := (opow_lt_opow_iff_right one_lt_omega0).1 (k.trans_lt (ρ_lt (last_lt hθ hx) e0))
  exact (pow_mono (Order.lt_add_one_iff.1 this)).trans (opow_log_le_self _ e0)

section down
variable {a : O} (ha : a ≤ ε₀)
include ha

theorem st {x y : (M a).C} (h : S (M a) (some x) (some y)) : ω ^ ex y.1 ≤ ex x.1 :=
  chain_step x.2.1.ne' (x.2.2.trans_le ((pow_mono ha).trans (omega0_opow_epsilon 0).le)) h.1 h.2

theorem d1 : ∀ {n : ℕ} {u v : (M a).C}, Dy (M a) n (some u) (some v) → S (M a) (some u) (some v) → E (2 ^ n) (ex v.1) ≤ ex u.1
  | 0, u, v, _, h => st ha h
  | n + 1, u, v, ⟨x, h1, h2, h3, h4⟩, _ => by
      rw [pow_succ, mul_two, E_add]; exact (E_mono _ (d1 h4 h2)).trans (d1 h3 h1)

theorem d2 : ∀ {n : ℕ} {v : (M a).C}, Dy (M a) n none (some v) → ∃ w : (M a).C, E (2 ^ n - 1) (ex v.1) ≤ ex w.1
  | 0, v, _ => ⟨v, le_rfl⟩
  | n + 1, v, ⟨x, _, h2, h3, h4⟩ => by
      obtain ⟨w, hw⟩ := d2 h3
      have p : 0 < 2 ^ n := by positivity
      refine ⟨w, ?_⟩
      rw [show 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n by omega, E_add]; exact (E_mono _ (d1 ha h4 h2)).trans hw

theorem d3 : ∀ {n : ℕ} {u : (M a).C}, Dy (M a) n (some u) none → E (2 ^ n - 1) 0 ≤ ex u.1
  | 0, u, _ => bot_le
  | n + 1, u, ⟨x, h1, _, h3, h4⟩ => by
      have p : 0 < 2 ^ n := by positivity
      rw [show 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) by omega, E_add]; exact (E_mono _ (d3 h4)).trans (d1 ha h3 h1)

/-- A chain of `2 ^ n - 1` points lies below `ω ^ a` only if `a` is above the step `2 ^ n - 2`. -/
theorem chain_down {n : ℕ} (h : Dy (M a) (n + 1) none none) : tower (2 ^ (n + 1) - 2) < a := by
  obtain ⟨x, -, -, h3, h4⟩ := h
  obtain ⟨w, hw⟩ := d2 ha h3
  have p : 0 < 2 ^ n := by positivity
  have k : E (2 ^ (n + 1) - 2) 0 ≤ ex w.1 := by
    rw [show 2 ^ (n + 1) - 2 = (2 ^ n - 1) + (2 ^ n - 1) by omega, E_add]; exact (E_mono _ (d3 ha h4)).trans hw
  obtain ⟨θ, hθ⟩ := ex_spec w.2.1.ne'
  exact lt_of_le_of_lt k (closedM hθ w.2.2 (w.2.2.trans_le ((pow_mono ha).trans (omega0_opow_epsilon 0).le))).1
end down

/-- A chain of `L` points: `F L 1`, …, `F L L`. -/
noncomputable def F (L : ℕ) : ℕ → O
  | 0 => 0
  | i + 1 => F L i + ω ^ tower (L - 1 - i)

theorem F_le {L : ℕ} : ∀ (d i : ℕ), i + d ≤ L → F L (i + d) ≤ F L i + ρ (tower (L - i))
  | 0, _, _ => le_self_add
  | d + 1, i, h => by
      have := F_le (L := L) d (i + 1) (by omega)
      rw [show i + (d + 1) = i + 1 + d by omega]
      refine this.trans (le_of_eq ?_)
      have e : ρ (tower (L - i)) = ω ^ tower (L - (i + 1)) + ρ (tower (L - (i + 1))) := by
        rw [← ρ_pow (tower_lt _), ← tower_succ]; congr 2; omega
      rw [F, add_assoc, show L - 1 - i = L - (i + 1) by omega, e]

theorem F_lt {L i j : ℕ} (h : i < j) : F L i < F L j := by
  have : StrictMono (F L) := strictMono_nat_of_lt_succ fun i => lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  exact this h

theorem chain_up {n : ℕ} {a : O} (h : tower (2 ^ (n + 1) - 2) < a) : Dy (M a) (n + 1) none none := by
  classical
  have p0 : 0 < 2 ^ (n + 1) := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L + 1 = 2 ^ (n + 1) := ⟨2 ^ (n + 1) - 1, by omega⟩
  have lt : ∀ i, F L i < ω ^ a := fun i => by
    induction i with
    | zero => exact opow_pos _ omega0_pos
    | succ i ih => exact add_pow ih (pow_lt ((tower_mono (by omega)).trans_lt h))
  let G : ℕ → Option (M a).C := fun i => if hi : 0 < i ∧ i ≤ L then some ⟨F L i, F_lt (i := 0) hi.1, lt i⟩ else none
  have GS : ∀ i j, i < j → S (M a) (G i) (G j) := fun i j hij => by
    by_cases hi : 0 < i ∧ i ≤ L
    · by_cases hj : 0 < j ∧ j ≤ L
      · simp only [G, dif_pos hi, dif_pos hj]
        refine ⟨F_lt hij, ?_⟩
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        refine (rel_iff (θ := F L i) (e := tower (L - 1 - i)) rfl).2 ⟨(F_lt hij).le, ?_⟩
        have := F_le (L := L) (j - (i + 1)) (i + 1) (by omega)
        rwa [show i + 1 + (j - (i + 1)) = j by omega, show L - (i + 1) = L - 1 - i by omega] at this
      · rw [show G j = none from dif_neg hj]; exact S_none _
    · simp only [G, dif_neg hi]; trivial
  have key : ∀ (m i j : ℕ), i + 2 ^ m ≤ j → j ≤ L + 1 → Dy (M a) m (G i) (G j) := fun m => by
    induction m with
    | zero => intro _ _ _ _; trivial
    | succ m ih =>
      intro i j h1 h2
      have p : 0 < 2 ^ m := by positivity
      rw [pow_succ] at h1
      have hx : 0 < i + 2 ^ m ∧ i + 2 ^ m ≤ L := ⟨by omega, by omega⟩
      have e : G (i + 2 ^ m) = some ⟨F L (i + 2 ^ m), F_lt (i := 0) hx.1, lt _⟩ := dif_pos hx
      refine ⟨⟨F L (i + 2 ^ m), F_lt (i := 0) hx.1, lt _⟩, ?_, ?_, ?_, ?_⟩ <;> rw [← e]
      exacts [GS _ _ (by omega), GS _ _ (by omega), ih _ _ le_rfl (by omega), ih _ _ (by omega) h2]
  have := key (n + 1) 0 (L + 1) (by omega) le_rfl
  have e0 : G 0 = none := dif_neg (by omega)
  have e1 : G (L + 1) = none := dif_neg (by omega)
  rwa [e0, e1] at this

/-- **Lower bound.** For first-order types of depth `n` the check fails at each step `j ≤ 2 ^ n - 2` of the tower. -/
theorem lower {n j : ℕ} (h : j + 2 ≤ 2 ^ n) : ¬ (firstOrder n).Cert (tower j) := fun H => by
  cases n with
  | zero => simp at h
  | succ n =>
  have e : Same (n + 1) (M ε₀) (M (tower j)) := Cong.cl_eq.1 (((firstOrder (n + 1)).cert_iff (tower_lt j)).1 H ε₀ (tower_lt j).le le_rfl)
  have k := chain_down (tower_lt j).le (Dy.map e (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (chain_up (n := n) (tower_lt _)))
  exact absurd k (not_lt.2 (tower_mono (by omega)))

/-! ### The same for types with quantifiers over sets -/

open RoadFoothillsMonadic in
def Pm {A B : Str.{1}} {k : ℕ} (z : Tup A k) (v : Tup B k) (u : Option A.C) (u' : Option B.C) : Prop :=
  (u = none ∧ u' = none) ∨ ∃ i a b, z i = {a} ∧ v i = {b} ∧ u = some a ∧ u' = some b

open RoadFoothillsMonadic in
theorem Pm.S {A B : Str.{1}} {k : ℕ} {z : Tup A k} {v : Tup B k} (h : At z v) {u w : Option A.C} {u' w' : Option B.C} (hu : Pm z v u u') (hw : Pm z v w w')
    (c : S A u w) : S B u' w' := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨i, a, b, h1, h2, rfl, rfl⟩
  · trivial
  rcases hw with ⟨rfl, rfl⟩ | ⟨j, a', b', h3, h4, rfl, rfl⟩
  · trivial
  have := h i j
  rw [h1, h2, h3, h4, lt_pt, lt_pt, re_pt, re_pt] at this
  exact ⟨this.2.2.2.1.1 c.1, this.2.2.2.2.1 c.2⟩

open RoadFoothillsMonadic in
theorem Dy.mapM {A B : Str.{1}} : ∀ {n k : ℕ} {z : Tup A k} {v : Tup B k}, mtp A n z = mtp B n v → ∀ {u w : Option A.C} {u' w' : Option B.C},
    Pm z v u u' → Pm z v w w' → Dy A n u w → Dy B n u' w'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, k, z, v, h, u, w, u', w', hu, hw, ⟨x, h1, h2, h3, h4⟩ => by
      obtain ⟨Y, hY⟩ := forth h {x}
      have k0 := atoms hY
      obtain ⟨y, rfl⟩ : ∃ y, Y = {y} := by
        have := (k0 (Fin.last k) (Fin.last k)).2.1
        rw [ext_last, ext_last] at this
        exact sing_iff.1 (this.1 (sing_iff.2 ⟨x, rfl⟩))
      have up : ∀ {w w'}, Pm z v w w' → Pm (ext z {x}) (ext v {y}) w w' := fun h => h.imp_right fun ⟨i, a, b, e1, e2, e⟩ =>
        ⟨i.castSucc, a, b, by rw [ext_cast, e1], by rw [ext_cast, e2], e⟩
      have px : Pm (ext z {x}) (ext v {y}) (some x) (some y) := .inr ⟨Fin.last k, x, y, ext_last _ _, ext_last _ _, rfl, rfl⟩
      exact ⟨y, Pm.S k0 (up hu) px h1, Pm.S k0 px (up hw) h2, Dy.mapM hY (up hu) px h3, Dy.mapM hY px (up hw) h4⟩

/-- **Lower bound, with quantifiers over sets.** -/
theorem lower_monadic {n j : ℕ} (h : j + 2 ≤ 2 ^ n) : ¬ (RoadFoothillsMonadic.monadic n).Cert (tower j) := fun H => by
  cases n with
  | zero => simp at h
  | succ n =>
  have e : (RoadFoothillsMonadic.monadic (n + 1)).E.r (M ε₀) (M (tower j)) :=
    Cong.cl_eq.1 (((RoadFoothillsMonadic.monadic (n + 1)).cert_iff (tower_lt j)).1 H ε₀ (tower_lt j).le le_rfl)
  have k := chain_down (tower_lt j).le (Dy.mapM e (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (chain_up (n := n) (tower_lt _)))
  exact absurd k (not_lt.2 (tower_mono (by omega)))

/-! ### Upper bound -/

section upper
variable {K : Cong}

theorem down {c a : O} (h : c ≤ a) (ha : a ≤ ε₀) : ∃ y, K.m a = K.m c * y := ⟨K.cl (sub (Ico (ω ^ c) (ω ^ a))), K.isoCl (iso_down h ha).some⟩

theorem pred {a x : O} (h : a < x) (hx : x ≤ ε₀) : ∃ d, a ≤ d ∧ d < x ∧ K.m x = K.w (K.m d * K.R (K.t d)) := by
  by_cases hl : ∀ d < x, d + 1 < x
  · exact K.mt_lim hx h hl
  · push Not at hl
    obtain ⟨d, d1, d2⟩ := hl
    have e : x = d + 1 := le_antisymm d2 (Order.add_one_le_of_lt d1)
    subst e
    exact ⟨d, Order.lt_add_one_iff.1 h, d1, K.mt_succ (d1.trans_le hx)⟩

/-- Between two changes: if the class of `M a` stays the same for `N + 1` steps of the tower, it stays the same for ever. -/
theorem closed_up {c : O} (hc : c < ε₀) (H : ∀ a, c ≤ a → a ≤ E (Nat.card K.T + 1) c → K.m a = K.m c) : K.Cert c := by
  let U : ℕ → Set K.T := fun r => K.t '' Ico c (E (r + 1) c)
  have mono : ∀ r, U r ⊆ U (r + 1) := fun r => image_mono (Ico_subset_Ico_right (E_le (by omega) c))
  obtain ⟨r, hr, e⟩ : ∃ r < Nat.card K.T, U (r + 1) ⊆ U r := by
    by_contra k
    push Not at k
    have : ∀ r ≤ Nat.card K.T, r + 1 ≤ (U r).ncard := fun r => by
      induction r with
      | zero =>
        intro _
        have : (U 0).Nonempty := ⟨_, c, ⟨le_rfl, by rw [E_succ]; exact lt_pow hc⟩, rfl⟩
        exact (Set.ncard_pos (Set.toFinite _)).2 this
      | succ r ih =>
        intro hr
        have := Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.2 ⟨mono r, k r (by omega)⟩) (Set.toFinite _)
        have := ih (by omega); omega
    have h1 := this _ le_rfl
    have h2 := Set.ncard_le_ncard (Set.subset_univ (U (Nat.card K.T))) (Set.toFinite _)
    rw [Set.ncard_univ] at h2; omega
  set y := E (r + 1) c with hy
  have cy : c ≤ y := E_le (Nat.zero_le _) c
  have yE : y ≤ E (Nat.card K.T + 1) c := E_le (by omega) c
  have yε : y < ε₀ := E_lt _ hc
  have H' : ∀ l, c ≤ l → l ≤ y → K.m l = K.m c := fun l h1 h2 => H l h1 (h2.trans yE)
  have key : ∀ δ, c ≤ δ → δ < y → ∀ ε < y, K.m c * K.R (K.t δ) * K.t ε ∈ U r := by
    intro δ h1 h2 ε h3
    refine e ?_
    have big : ω ^ y = E (r + 1 + 1) c := (E_succ _ _).symm
    rcases lt_or_ge ε (ω ^ (δ + 1)) with k | k
    · have lt : ω ^ δ + ε < ω ^ y := add_pow (pow_lt h2) (h3.trans_le (right_le_opow _ one_lt_omega0))
      refine ⟨ω ^ δ + ε, ⟨h1.trans ((right_le_opow δ one_lt_omega0).trans le_self_add), by rw [← big]; exact lt⟩, ?_⟩
      rw [K.at_add k (lt.trans (pow_eps yε)), H' δ h1 h2.le]
    · have x0 : ε ≠ 0 := ((opow_pos _ omega0_pos).trans_le k).ne'
      obtain ⟨l, a, l1, -, e, h4, hl⟩ := split (h3.trans yε) x0
      have dl : δ + 1 ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 k
      have cl : c ≤ l := h1.trans (le_self_add.trans dl)
      refine ⟨ε, ⟨cl.trans l1.le, by rw [← big]; exact h3.trans_le (right_le_opow _ one_lt_omega0)⟩, ?_⟩
      have e1 : K.t ε = K.m c * (K.R (K.t l) * K.t a) := by
        conv_lhs => rw [e]
        rw [K.at_add h4 (by rw [← e]; exact h3.trans yε), H' l cl (l1.trans h3).le, mul_assoc]
      have e2 : K.m c = K.w (K.m c * K.R (K.t δ)) := by
        have := K.mt_succ (h2.trans yε)
        rwa [H' (δ + 1) (h1.trans le_self_add) (Order.add_one_le_of_lt h2), H' δ h1 h2.le] at this
      have e3 : K.m c * K.R (K.t δ) * K.m c = K.m c := by
        have := K.w_mul (K.m c * K.R (K.t δ)) 1
        rw [mul_one, one_mul, ← e2] at this
        exact this.symm
      rw [e1, ← mul_assoc (K.m c * K.R (K.t δ)), e3]
  have low : ω ^ c ≤ y := by rw [hy, E_succ]; exact pow_mono (E_le (Nat.zero_le _) c)
  have all : ∀ s, K.Clo (K.m c) (K.N0 c) (K.Q0 c) s → s ∈ U r := fun s h => by
    induction h with
    | base h => obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, ⟨hx.1, lt_of_lt_of_le hx.2 low⟩, rfl⟩
    | old _ k ih =>
      obtain ⟨δ, h1, rfl⟩ := ih; obtain ⟨ε, h3, rfl⟩ := k
      exact key δ h1.1 h1.2 ε (lt_of_lt_of_le h3 low)
    | new _ _ ih1 ih2 =>
      obtain ⟨δ, h1, rfl⟩ := ih1; obtain ⟨ε, h3, rfl⟩ := ih2
      exact key δ h1.1 h1.2 ε h3.2
  intro s hs
  obtain ⟨x, h1, rfl⟩ := all s hs
  have := K.mt_succ (h1.2.trans yε)
  rwa [H' (x + 1) (h1.1.trans le_self_add) (Order.add_one_le_of_lt h1.2), H' x h1.1 h1.2.le, eq_comm] at this

/-- If the check fails at `c`, a class that did not occur before occurs within `N + 1` steps of the tower. -/
theorem new_value {c : O} (hc : c < ε₀) (h : ¬ K.Cert c) : ∃ b ≤ E (Nat.card K.T + 1) c, c < b ∧ ∀ a ≤ c, K.m b ≠ K.m a := by
  have ne : ∃ b, c ≤ b ∧ b ≤ E (Nat.card K.T + 1) c ∧ K.m b ≠ K.m c := by
    by_contra k; push Not at k; exact h (closed_up hc k)
  obtain ⟨b, ⟨b1, b2, b3⟩, hm⟩ := (wellFounded_lt (α := O)).has_min {b | c ≤ b ∧ b ≤ E (Nat.card K.T + 1) c ∧ K.m b ≠ K.m c} ne
  have cb : c < b := lt_of_le_of_ne b1 fun e => b3 (by rw [e])
  have bε : b ≤ ε₀ := b2.trans (E_lt _ hc).le
  refine ⟨b, b2, cb, fun a ha e => ?_⟩
  rcases ha.eq_or_lt with rfl | ac
  · exact b3 e
  obtain ⟨d, d1, d2, d3⟩ := pred (K := K) cb bε
  obtain ⟨d', d1', d2', d3'⟩ := pred (K := K) ac hc.le
  obtain ⟨z, hz⟩ := down (K := K) (ac.le.trans d1) (d2.le.trans bε)
  obtain ⟨y1, h1⟩ := down (K := K) cb.le bε
  obtain ⟨y2, h2⟩ := down (K := K) d1' (d2'.le.trans hc.le)
  obtain ⟨y3, h3⟩ := down (K := K) d2.le bε
  obtain ⟨y4, h4⟩ := down (K := K) (d2'.le.trans d1) (d2.le.trans bε)
  refine b3 (RoadFoothillsSteady.next_eq K.w_mul d3 (z := z) (by rw [e]; exact hz) d3' (z' := y1 * y2) ?_ (y := y3 * y2) ?_ h4)
  · rw [← mul_assoc, ← h1, e]; exact h2
  · rw [← mul_assoc, ← h3, e]; exact h2

/-- **Upper bound.** With `N` classes the check succeeds at each step `j ≥ N ^ 2` of the tower. -/
theorem upper (K : Cong) {j : ℕ} (hj : Nat.card K.T ^ 2 ≤ j) : K.Cert (tower j) := by
  set N := Nat.card K.T with hN
  have key : ∀ i, (∃ k < i, K.Cert (tower ((N + 1) * k))) ∨ i + 1 ≤ (K.m '' Iic (tower ((N + 1) * i))).ncard := fun i => by
    induction i with
    | zero => exact .inr ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, _, mem_Iic.2 le_rfl, rfl⟩)
    | succ i ih =>
      rcases ih with ⟨k, h1, h2⟩ | ih
      · exact .inl ⟨k, by omega, h2⟩
      by_cases hC : K.Cert (tower ((N + 1) * i))
      · exact .inl ⟨i, by omega, hC⟩
      obtain ⟨b, h1, h2, h3⟩ := new_value (tower_lt _) hC
      have e : E (N + 1) (tower ((N + 1) * i)) = tower ((N + 1) * (i + 1)) := by
        rw [show (N + 1) * (i + 1) = (N + 1) + (N + 1) * i by ring]; exact (E_add _ _ 0).symm
      rw [← hN, e] at h1
      refine .inr (lt_of_le_of_lt ih (Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.2 ⟨image_mono (Iic_subset_Iic.2 (h2.le.trans h1)), fun k => ?_⟩) (Set.toFinite _)))
      obtain ⟨a, ha, e⟩ := k ⟨b, h1, rfl⟩
      exact h3 a ha e.symm
  rcases key N with ⟨k, h1, h2⟩ | h
  · have l : (N + 1) * k ≤ j := by
      obtain ⟨d, hd⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
      refine le_trans ?_ hj
      rw [hd]; nlinarith
    refine (K.cert_iff (tower_lt j)).2 fun a h3 h4 => ?_
    have c := (K.cert_iff (tower_lt _)).1 h2
    exact (c a ((tower_mono l).trans h3) h4).trans (c _ (tower_mono l) (tower_lt j).le).symm
  · have h2 := Set.ncard_le_ncard (Set.subset_univ (K.m '' Iic (tower ((N + 1) * N)))) (Set.toFinite _)
    rw [Set.ncard_univ, ← hN] at h2; omega
end upper

#print axioms lower
#print axioms lower_monadic
#print axioms upper
end LogicUnity.CrossRepo.RoadFoothillsSteps
