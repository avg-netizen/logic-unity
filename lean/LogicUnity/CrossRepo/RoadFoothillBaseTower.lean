import LogicUnity.CrossRepo.RoadFoothillBasePair

/-!
# Resemblance of order 1 over one relation that crosses the cut: a tower of collapses

A foothill (region L, lane E, 26 December 2026); nothing on the systems E and I, nothing on orders 2 and 3.

Base: a well-order with one relation `P x y z`, read `z = p (x, y)`, for `x < y ≤ z`. Here `p` need only grow weakly with
`x`; `cls`: whether `p (x, y) < p (x', y)` does not depend on `y`; `fresh`: beyond each `z` there is a `ξ` with a greater
value of `p`. The terms `Tt` have symbols `om i` for `Ω_i`, collapses `th i b` for `ϑ_i b`, `i < n`, and, on the top level
`n` only, sums `cons a l` for `ω^a + l`.

`tower`: if `α ≤₁ β` for all `β`, the closed terms of level `0` have values below `α`, strictly increasing for the order
`Lt` of the terms, for every `n`. `tower_strict`: the case that `p` grows strictly with `x`. `add_weak`: `y + h (x)` with
`h` weakly growing and unbounded satisfies the hypotheses. (That the systems together reach the ordinal of `Π¹₁-CA₀` is not
in Lean.)
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Tower

open Jump (Cp ResP)

variable {M : Type*} [LinearOrder M]

inductive Tt
  | om (i : ℕ)
  | nil
  | cons (a l : Tt)
  | th (i : ℕ) (b : Tt)

/-- The exponents of a sum. -/
def Mem (e : Tt) : Tt → Prop
  | .cons a l => e = a ∨ Mem e l
  | _ => False

/-- `c` is a parameter of level below `k` in the term: a greatest part of such a level that is not hidden in another one. -/
def Par (k : ℕ) : Tt → Tt → Prop
  | .om j, c => j < k ∧ c = .om j
  | .nil, _ => False
  | .cons a l, c => Par k a c ∨ Par k l c
  | .th j b, c => (j < k ∧ c = .th j b) ∨ (k ≤ j ∧ Par k b c)

/-- The order of the terms. -/
inductive Lt : Tt → Tt → Prop
  | om_om {i j : ℕ} : i < j → Lt (.om i) (.om j)
  | om_th {i j : ℕ} (b : Tt) : i ≤ j → Lt (.om i) (.th j b)
  | th_om {i j : ℕ} (a : Tt) : i < j → Lt (.th i a) (.om j)
  | th_th {i j : ℕ} (a b : Tt) : i < j → Lt (.th i a) (.th j b)
  | om_cons (i : ℕ) (a l : Tt) : Lt (.om i) (.cons a l)
  | th_cons (i : ℕ) (b a l : Tt) : Lt (.th i b) (.cons a l)
  | nil_cons (a l : Tt) : Lt .nil (.cons a l)
  | tail (a : Tt) {l l' : Tt} : Lt l l' → Lt (.cons a l) (.cons a l')
  | head {a b l : Tt} (l' : Tt) : Lt a b → (∀ e, Mem e l → Lt e b) → Lt (.cons a l) (.cons b l')
  | arg {i : ℕ} {a b : Tt} : Lt a b → (∀ c, Par (i + 1) a c → Lt c (.th i b)) → Lt (.th i a) (.th i b)
  | under {i : ℕ} (a b c : Tt) : Par (i + 1) b c → Lt (.th i a) c → Lt (.th i a) (.th i b)
  | is {i : ℕ} (a b : Tt) : Par (i + 1) b (.th i a) → Lt (.th i a) (.th i b)

/-- Well-formed on level `m`; `true` for the rest of a sum. Sums occur on the level `n` only. -/
def Wf (n : ℕ) : ℕ → Bool → Tt → Prop
  | m, false, .om j => j ≤ m
  | _, true, .om _ => False
  | _, b, .nil => b = true
  | m, _, .cons a l => m = n ∧ Wf n m false a ∧ Wf n m true l
  | m, false, .th i b => i ≤ m ∧ i < n ∧ Wf n (i + 1) false b
  | _, true, .th _ _ => False

/-- Between `z` and `μ` it can be seen that `p` takes a greater value at some `ξ > z` than at `z`. -/
def Vis (P : M → M → M → Prop) (z μ : M) : Prop := ∃ ξ ν u v, z < ξ ∧ ξ < ν ∧ P z ν u ∧ P ξ ν v ∧ u < v ∧ v < μ

/-- The point `z` stands for the term on level `m`, where `κ i` stands for `Ω_i`, `i ≤ m`, and all witnesses are below `β`. -/
def Re (P : M → M → M → Prop) (R : M → M → Prop) (n : ℕ) : Tt → ℕ → (ℕ → M) → M → Option M → M → Prop
  | .om j, m, κ, _, none, z => j ≤ m ∧ z = κ j
  | .om _, _, _, _, some _, _ => False
  | .nil, _, _, _, none, _ => False
  | .nil, _, _, β, some s, z => s < z ∧ ∃ w, Vis P z w ∧ R z w ∧ w < β
  | .cons a l, m, κ, β, o, z => m = n ∧ ∃ x ζ ω μ y, Re P R n a m κ β none x ∧ o.getD (κ n) < ζ ∧ x < ζ ∧ P x μ y ∧ R ζ y ∧ y < β ∧
      (Vis P ζ ω ∧ ω < μ) ∧ Re P R n l m κ β (some y) z
  | .th i b, m, κ, β, none, z => i ≤ m ∧ i < n ∧ κ i < z ∧ ∃ x μ y, (i < m → y < κ (i + 1)) ∧ (i = m → y < β) ∧
      Re P R n b (i + 1) (Function.update κ (i + 1) z) μ none x ∧ z < μ ∧ x < μ ∧ P x μ y ∧ R z y ∧
        Vis P z μ
  | .th _ _, _, _, _, some _, _ => False

variable {P : M → M → M → Prop} {R : M → M → Prop} {n : ℕ}

theorem re_wf : ∀ (t : Tt) (m : ℕ) (κ : ℕ → M) (β : M) (o : Option M) (z : M), Re P R n t m κ β o z → Wf n m o.isSome t
  | .om _, _, _, _, none, _, h => h.1
  | .om _, _, _, _, some _, _, h => h.elim
  | .nil, _, _, _, none, _, h => h.elim
  | .nil, _, _, _, some _, _, _ => rfl
  | .cons a l, m, κ, β, o, z, h => by
    obtain ⟨h0, x, ζ, ω, μ, y, h1, -, -, -, -, -, -, h6⟩ := h
    have := And.intro h0 (And.intro (re_wf a _ _ _ _ _ h1) (re_wf l _ _ _ _ _ h6))
    cases o <;> exact this
  | .th i b, _, _, _, none, _, h => by
    obtain ⟨h0, h1, -, x, μ, y, -, -, h2, -⟩ := h
    exact ⟨h0, h1, re_wf b _ _ _ _ _ h2⟩
  | .th _ _, _, _, _, some _, _, h => h.elim

/-- Only the points `κ i`, `i ≤ m`, count, and the bound may be raised. -/
theorem re_env : ∀ (t : Tt) (m : ℕ) (κ κ' : ℕ → M) (β β' : M) (o : Option M) (z : M), (∀ i ≤ m, κ i = κ' i) → β ≤ β' →
    Re P R n t m κ β o z → Re P R n t m κ' β' o z
  | .om _, _, _, _, _, _, none, _, e, _, h => ⟨h.1, h.2.trans (e _ h.1)⟩
  | .om _, _, _, _, _, _, some _, _, _, _, h => h.elim
  | .nil, _, _, _, _, _, none, _, _, _, h => h.elim
  | .nil, _, _, _, _, _, some _, _, _, k, h => ⟨h.1, h.2.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans_le k⟩⟩
  | .cons a l, m, κ, κ', β, β', o, z, e, k, h => by
    obtain ⟨h0, x, ζ, ω, μ, y, h1, h2, h3, h4, h5, h7, h8, h6⟩ := h
    exact ⟨h0, x, ζ, ω, μ, y, re_env a _ _ _ _ _ _ _ e k h1, by rwa [← e n h0.ge], h3, h4, h5, h7.trans_le k, h8,
      re_env l _ _ _ _ _ _ _ e k h6⟩
  | .th i b, m, κ, κ', β, β', none, z, e, k, h => by
    obtain ⟨h0, h1, h2, x, μ, y, h3, h4, h5, h6⟩ := h
    refine ⟨h0, h1, by rwa [← e i h0], x, μ, y, fun l => by rw [← e (i + 1) l]; exact h3 l, fun l => (h4 l).trans_le k, ?_, h6⟩
    refine re_env b _ _ _ _ _ _ _ (fun j hj => ?_) le_rfl h5
    by_cases hji : j = i + 1
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact e j (by omega)
  | .th _ _, _, _, _, _, _, some _, _, _, _, h => h.elim

/-- A parameter of level at most `i` can be read on every level from `i` on. -/
theorem re_conv {c : Tt} {i m : ℕ} {κ κ' : ℕ → M} {β β' w : M} (hc : ∃ b, Par (i + 1) b c) (e : ∀ j ≤ i, κ j = κ' j)
    (im : i ≤ m) (h : Re P R n c (i + 1) κ β none w) (h1 : i < m → κ (i + 1) ≤ κ' (i + 1)) (h2 : i = m → κ (i + 1) ≤ β') :
    Re P R n c m κ' β' none w := by
  have lv : (∃ j ≤ i, c = .om j) ∨ ∃ j ≤ i, ∃ b, c = .th j b := by
    obtain ⟨b, hb⟩ := hc
    induction b with
    | om j => exact .inl ⟨j, by have := hb.1; omega, hb.2⟩
    | nil => exact hb.elim
    | cons a l iha ihl => exact hb.elim iha ihl
    | th j b ih =>
      rcases hb with hb | hb
      · exact .inr ⟨j, by have := hb.1; omega, b, hb.2⟩
      · exact ih hb.2
  rcases lv with ⟨j, hj, rfl⟩ | ⟨j, hj, b, rfl⟩
  · exact ⟨hj.trans im, h.2.trans (e j hj)⟩
  · obtain ⟨-, k1, k2, x, μ, y, k3, -, k5, k6⟩ := h
    refine ⟨hj.trans im, k1, by rwa [← e j hj], x, μ, y, fun l => ?_, fun l => ?_, ?_, k6⟩
    · have := k3 (by omega)
      rcases hj.lt_or_eq with q | rfl
      · rwa [← e (j + 1) q]
      · exact this.trans_le (h1 l)
    · obtain rfl : j = i := by omega
      exact (k3 (by omega)).trans_le (h2 l)
    · refine re_env b _ _ _ _ _ _ _ (fun q hq => ?_) le_rfl k5
      by_cases hqj : q = j + 1
      · subst hqj; simp
      · rw [Function.update_of_ne hqj, Function.update_of_ne hqj]; exact e q (by omega)

theorem no_par : ∀ (b c : Tt), ¬ Par 0 b c
  | .om _, _, h => absurd h.1 (by omega)
  | .nil, _, h => h
  | .cons a l, c, h => h.elim (no_par a c) (no_par l c)
  | .th _ b, c, h => h.elim (fun h => absurd h.1 (by omega)) fun h => no_par b c h.2

/-- A point that stands for a term gives points for its parameters, on the same level. -/
theorem par_re : ∀ (t : Tt) (m k : ℕ) (κ : ℕ → M) (β : M) (o : Option M) (z : M), k ≤ m → (∀ i < m, κ i < κ (i + 1)) →
    Re P R n t m κ β o z → ∀ c, Par k t c → ∃ w, Re P R n c m κ β none w
  | .om _, _, _, _, _, none, z, _, _, h, c, hc => ⟨z, by rw [hc.2]; exact h⟩
  | .om _, _, _, _, _, some _, _, _, _, h, _, _ => h.elim
  | .nil, _, _, _, _, _, _, _, _, _, _, hc => hc.elim
  | .cons a l, m, k, κ, β, o, z, km, mo, h, c, hc => by
    obtain ⟨-, x, ζ, ω, μ, y, h1, -, -, -, -, -, -, h6⟩ := h
    exact hc.elim (par_re a _ _ _ _ _ _ km mo h1 c) (par_re l _ _ _ _ _ _ km mo h6 c)
  | .th i b, m, k, κ, β, none, z, km, mo, h, c, hc => by
    rcases hc with hc | hc
    · exact ⟨z, by rw [hc.2]; exact h⟩
    · obtain ⟨h0, h1, h2, x, μ, y, h3, h4, h5, h6, -⟩ := h
      have mo' : ∀ j < i + 1, Function.update κ (i + 1) z j < Function.update κ (i + 1) z (j + 1) := fun j hj => by
        rw [Function.update_of_ne (by omega)]
        by_cases q : j = i
        · subst q; simpa using h2
        · rw [Function.update_of_ne (by omega)]; exact mo j (by omega)
      obtain ⟨w, hw⟩ := par_re b _ k _ _ _ _ (by omega) mo' h5 c hc.2
      -- `c` has a level below `k ≤ i`
      obtain ⟨i', rfl⟩ | rfl : (∃ i', k = i' + 1) ∨ k = 0 := by cases k; exacts [.inr rfl, .inl ⟨_, rfl⟩]
      · have up1 : Re P R n c (i' + 1) κ (κ (i' + 1)) none w := by
          have := hc.1
          refine re_down ⟨b, hc.2⟩ (fun j hj => Function.update_of_ne (by omega) _ _) (by omega) hw
        exact ⟨w, re_conv ⟨b, hc.2⟩ (fun _ _ => rfl) (by omega) up1 (fun _ => le_rfl) fun q => by omega⟩
      · exact (no_par b c hc.2).elim
  | .th _ _, _, _, _, _, some _, _, _, _, h, _, _ => h.elim
where
  re_down {c : Tt} {i m : ℕ} {κ κ' : ℕ → M} {β β' w : M} (hc : ∃ b, Par (i + 1) b c) (e : ∀ j ≤ i + 1, κ j = κ' j)
      (im : i + 1 ≤ m) (h : Re P R n c m κ β none w) : Re P R n c (i + 1) κ' β' none w := by
    have lv : (∃ j ≤ i, c = .om j) ∨ ∃ j ≤ i, ∃ b, c = .th j b := by
      obtain ⟨b, hb⟩ := hc
      induction b with
      | om j => exact .inl ⟨j, by have := hb.1; omega, hb.2⟩
      | nil => exact hb.elim
      | cons a l iha ihl => exact hb.elim iha ihl
      | th j b ih =>
        rcases hb with hb | hb
        · exact .inr ⟨j, by have := hb.1; omega, b, hb.2⟩
        · exact ih hb.2
    rcases lv with ⟨j, hj, rfl⟩ | ⟨j, hj, b, rfl⟩
    · exact ⟨by omega, h.2.trans (e j (by omega))⟩
    · obtain ⟨-, k1, k2, x, μ, y, k3, -, k5, k6⟩ := h
      refine ⟨by omega, k1, by rwa [← e j (by omega)], x, μ, y, fun l => ?_, fun l => by omega, ?_, k6⟩
      · rw [← e (j + 1) (by omega)]; exact k3 (by omega)
      · refine re_env b _ _ _ _ _ _ _ (fun q hq => ?_) le_rfl k5
        by_cases hqj : q = j + 1
        · subst hqj; simp
        · rw [Function.update_of_ne hqj, Function.update_of_ne hqj]; exact e q (by omega)

/-- Parameters of parameters. -/
theorem par_trans {k k' : ℕ} (kk : k ≤ k') : ∀ (a c d : Tt), Par k' a c → Par k c d → Par k a d
  | .om _, _, _, h, h' => by rw [h.2] at h'; exact h'
  | .nil, _, _, h, _ => h.elim
  | .cons a l, c, d, h, h' => h.imp (fun h => par_trans kk a c d h h') fun h => par_trans kk l c d h h'
  | .th j b, c, d, h, h' => by
    rcases h with h | h
    · rw [h.2] at h'; exact h'
    · exact .inr ⟨kk.trans h.1, par_trans kk b c d h.2 h'⟩

theorem par_wf {k : ℕ} : ∀ (a c : Tt) (m : ℕ) (o : Bool), Par (k + 1) a c → Wf n m o a → ∀ m', k ≤ m' → Wf n m' false c
  | .om j, _, _, false, h, _, m', hm => by rw [h.2]; exact (Nat.lt_succ_iff.1 h.1).trans hm
  | .om _, _, _, true, _, g, _, _ => g.elim
  | .nil, _, _, _, h, _, _, _ => h.elim
  | .cons a l, c, m, o, h, g, m', hm => by
    have g' : Wf n m false a ∧ Wf n m true l := by cases o <;> exact g.2
    exact h.elim (fun h => par_wf a c _ _ h g'.1 m' hm) fun h => par_wf l c _ _ h g'.2 m' hm
  | .th j b, c, m, false, h, g, m', hm => by
    rcases h with h | h
    · rw [h.2]; exact ⟨by have := h.1; omega, g.2⟩
    · exact par_wf b c _ _ h.2 g.2.2 m' hm
  | .th _ _, _, _, true, _, g, _, _ => g.elim

theorem le_top {κ : ℕ → M} : ∀ {i : ℕ}, (∀ j < i, κ j < κ (j + 1)) → ∀ j ≤ i, κ j ≤ κ i
  | 0, _, j, hj => by
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact le_rfl
  | i + 1, h, j, hj => by
    rcases hj.lt_or_eq with q | rfl
    · exact (le_top (fun k hk => h k (by omega)) j (by omega)).trans (h i (by omega)).le
    · exact le_rfl

theorem mono_upd {κ : ℕ → M} {i : ℕ} {z : M} (h : κ i < z) (mo : ∀ j < i, κ j < κ (j + 1)) :
    ∀ j < i + 1, Function.update κ (i + 1) z j < Function.update κ (i + 1) z (j + 1) := fun j hj => by
  rw [Function.update_of_ne (by omega)]
  by_cases q : j = i
  · subst q; simpa using h
  · rw [Function.update_of_ne (by omega)]; exact mo j (by omega)

theorem upd_lt {κ : ℕ → M} {i : ℕ} {z μ : M} (h : κ i < z) (mo : ∀ j < i, κ j < κ (j + 1)) (hz : z < μ) :
    ∀ j ≤ i + 1, Function.update κ (i + 1) z j < μ := fun j hj => by
  by_cases q : j = i + 1
  · subst q; simpa using hz
  · rw [Function.update_of_ne q]; exact ((le_top mo j (by omega)).trans_lt h).trans hz

/-! ### Finitely many points see that `z` stands for `t` -/

/-- `g` keeps order, `P` and `R` on `S`. -/
def On (P : M → M → M → Prop) (R : M → M → Prop) (S : Set M) (g : M → M) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a < b → g a < g b) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, P a b d → P (g a) (g b) (g d)) ∧
    ∀ a ∈ S, ∀ b ∈ S, R a b → R (g a) (g b)

theorem On.sub {S T : Set M} {g : M → M} (h : On P R T g) (l : S ⊆ T) : On P R S g :=
  ⟨fun a ha b hb => h.1 a (l ha) b (l hb), fun a ha b hb d hd => h.2.1 a (l ha) b (l hb) d (l hd), fun a ha b hb => h.2.2 a (l ha) b (l hb)⟩

variable (up : ∀ x y z, P x y z → y ≤ z)

include up in
theorem vis_lt {z μ : M} (h : Vis P z μ) : z < μ := by
  obtain ⟨ξ, ν, u, v, h1, h2, -, h4, -, h6⟩ := h
  exact ((h1.trans h2).trans_le (up _ _ _ h4)).trans h6

include up in
theorem vis_wit {z μ : M} (h : Vis P z μ) : ∃ T : Set M, T.Finite ∧ (∀ s ∈ T, s ≤ μ) ∧ ∀ g, On P R T g → Vis P (g z) (g μ) := by
  have zμ := vis_lt up h
  obtain ⟨ξ, ν, u, v, h1, h2, h3, h4, h5, h6⟩ := h
  have νv := up _ _ _ h4
  refine ⟨{z, ξ, ν, u, v, μ}, by simp, ?_, fun g hg => ⟨g ξ, g ν, g u, g v, hg.1 _ (by simp) _ (by simp) h1, hg.1 _ (by simp) _ (by simp) h2,
    hg.2.1 _ (by simp) _ (by simp) _ (by simp) h3, hg.2.1 _ (by simp) _ (by simp) _ (by simp) h4, hg.1 _ (by simp) _ (by simp) h5,
    hg.1 _ (by simp) _ (by simp) h6⟩⟩
  rintro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [zμ.le, (h2.trans_le νv).le.trans h6.le, νv.trans h6.le, h5.le.trans h6.le, h6.le, le_rfl]

include up in
theorem wits : ∀ (t : Tt) (m : ℕ) (κ : ℕ → M) (β : M) (o : Option M) (z : M), Re P R n t m κ β o z → (∀ i ≤ m, κ i < β) →
    (∀ i < m, κ i < κ (i + 1)) → (∀ s ∈ o, s < β) → z < β ∧ ∃ S : Set M, S.Finite ∧ (∀ s ∈ S, s ≤ β) ∧
      ∀ g, On P R S g → Re P R n t m (g ∘ κ) (g β) (o.map g) (g z)
  | .om _, _, κ, β, none, z, h, hκ, _, _ => ⟨h.2 ▸ hκ _ h.1, ∅, Set.finite_empty, by simp, fun g _ => ⟨h.1, congrArg g h.2⟩⟩
  | .om _, _, _, _, some _, _, h, _, _, _ => h.elim
  | .nil, _, _, _, none, _, h, _, _, _ => h.elim
  | .nil, _, _, β, some s, z, h, _, _, ho => by
    obtain ⟨h1, w, h2, h3, h4⟩ := h
    obtain ⟨T, T1, T2, T3⟩ := vis_wit (R := R) up h2
    have zw := vis_lt up h2
    refine ⟨zw.trans h4, T ∪ {s, z, w, β}, T1.union (by simp), ?_, fun g hg => ⟨hg.1 _ (.inr (by simp)) _ (.inr (by simp)) h1, g w,
      T3 g (hg.sub fun s hs => .inl hs), hg.2.2 _ (.inr (by simp)) _ (.inr (by simp)) h3, hg.1 _ (.inr (by simp)) _ (.inr (by simp)) h4⟩⟩
    rintro q (hq | hq)
    · exact (T2 q hq).trans h4.le
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [(ho _ rfl).le, (zw.trans h4).le, h4.le, le_rfl]
  | .cons a l, m, κ, β, o, z, h, hκ, mo, ho => by
    obtain ⟨h0, x, ζ, ω, μ, y, h1, h2, h3, h4, h5, h7, ⟨h8, h9⟩, h6⟩ := h
    obtain ⟨xβ, S, S1, S2, S3⟩ := wits a _ _ _ _ _ h1 hκ mo (by simp)
    obtain ⟨zβ, T, T1, T2, T3⟩ := wits l _ _ _ _ _ h6 hκ mo (by rintro s hs; cases hs; exact h7)
    obtain ⟨V, V1, V2, V3⟩ := vis_wit (R := R) up h8
    have oβ : o.getD (κ n) < β := by cases o; exacts [hκ n h0.ge, ho _ rfl]
    have μβ := (up _ _ _ h4).trans_lt h7
    have ωβ := h9.trans μβ
    have ζβ := (vis_lt up h8).trans ωβ
    refine ⟨zβ, S ∪ T ∪ V ∪ {o.getD (κ n), x, ζ, ω, μ, y, β}, ((S1.union T1).union V1).union (by simp), ?_, fun g hg => ?_⟩
    · rintro s (((hs | hs) | hs) | hs)
      · exact S2 s hs
      · exact T2 s hs
      · exact (V2 s hs).trans ωβ.le
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [oβ.le, xβ.le, ζβ.le, ωβ.le, μβ.le, h7.le, le_rfl]
    · have r1 := S3 g (hg.sub fun s hs => .inl (.inl (.inl hs)))
      have r2 := T3 g (hg.sub fun s hs => .inl (.inl (.inr hs)))
      have r3 := V3 g (hg.sub fun s hs => .inl (.inr hs))
      have e : (o.map g).getD ((g ∘ κ) n) = g (o.getD (κ n)) := by cases o <;> rfl
      exact ⟨h0, g x, g ζ, g ω, g μ, g y, r1, by rw [e]; exact hg.1 _ (.inr (by simp)) _ (.inr (by simp)) h2,
        hg.1 _ (.inr (by simp)) _ (.inr (by simp)) h3, hg.2.1 _ (.inr (by simp)) _ (.inr (by simp)) _ (.inr (by simp)) h4,
        hg.2.2 _ (.inr (by simp)) _ (.inr (by simp)) h5, hg.1 _ (.inr (by simp)) _ (.inr (by simp)) h7, ⟨r3, hg.1 _ (.inr (by simp)) _ (.inr (by simp)) h9⟩, r2⟩
  | .th i b, m, κ, β, none, z, h, hκ, mo, _ => by
    obtain ⟨h0, h1, h2, x, μ, y, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    obtain ⟨V, V1, V2, V3⟩ := vis_wit (R := R) up h10
    have yβ : y < β := by
      rcases h0.lt_or_eq with q | q
      · exact (h3 q).trans (hκ _ q)
      · exact h4 q
    have μy := up _ _ _ h8
    have mo' : ∀ j < i + 1, Function.update κ (i + 1) z j < Function.update κ (i + 1) z (j + 1) := fun j hj => by
      rw [Function.update_of_ne (by omega)]
      by_cases q : j = i
      · subst q; simpa using h2
      · rw [Function.update_of_ne (by omega)]; exact mo j (by omega)
    have lo := le_top (κ := κ) (i := i) fun j hj => mo j (by omega)
    have hκ' : ∀ j ≤ i + 1, Function.update κ (i + 1) z j < μ := fun j hj => by
      by_cases q : j = i + 1
      · subst q; simpa using h6
      · rw [Function.update_of_ne q]; exact ((lo j (by omega)).trans_lt h2).trans h6
    obtain ⟨-, S, S1, S2, S3⟩ := wits b _ _ _ _ _ h5 hκ' mo' (by simp)
    refine ⟨(h6.trans_le μy).trans yβ, S ∪ V ∪ ({κ i, z, x, μ, y, β} ∪ {s | i < m ∧ s = κ (i + 1)}), (S1.union V1).union ((by simp : Set.Finite _).union
      ((Set.finite_singleton (κ (i + 1))).subset fun s hs => hs.2)), ?_, fun g hg => ?_⟩
    · rintro s ((hs | hs) | hs | hs)
      · exact (S2 s hs).trans (μy.trans yβ.le)
      · exact (V2 s hs).trans (μy.trans yβ.le)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [(hκ i h0).le, (h6.trans_le μy).le.trans yβ.le, (h7.trans_le μy).le.trans yβ.le, μy.trans yβ.le, yβ.le, le_rfl]
      · exact hs.2 ▸ (hκ _ hs.1).le
    · have r := S3 g (hg.sub fun s hs => .inl (.inl hs))
      have r' := V3 g (hg.sub fun s hs => .inl (.inr hs))
      rw [Function.comp_update] at r
      exact ⟨h0, h1, hg.1 _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) h2, g x, g μ, g y,
        fun q => hg.1 _ (.inr (.inl (by simp))) _ (.inr (.inr ⟨q, rfl⟩)) (h3 q),
        fun q => hg.1 _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) (h4 q), r,
        hg.1 _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) h6, hg.1 _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) h7,
        hg.2.1 _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) h8,
        hg.2.2 _ (.inr (.inl (by simp))) _ (.inr (.inl (by simp))) h9, r'⟩
  | .th _ _, _, _, _, some _, _, h, _, _, _ => h.elim

/-! ### Copies -/

variable (h : ResP P R)

include h in
theorem copy {z β : M} (hz : R z β) {S : Set M} (hS : S.Finite) (hb : ∀ s ∈ S, s < β) :
    ∃ g : M → M, On P R S g ∧ (∀ s ∈ S, g s < z) ∧ ∀ s ∈ S, s < z → g s = s := by
  classical
  obtain ⟨T, rfl⟩ := hS.exists_finset_coe
  let e := T.equivFin
  obtain ⟨w, w1, w2, w3⟩ := ((h z β).1 hz).2 (Fin T.card) (fun a => (e.symm a : M)) fun a => hb _ (e.symm a).2
  have k : ∀ s (hs : s ∈ T), ((e.symm (e ⟨s, hs⟩) : T) : M) = s := fun s hs => by simp
  let g : M → M := fun s => if hs : s ∈ T then w (e ⟨s, hs⟩) else s
  have gs : ∀ s (hs : s ∈ T), g s = w (e ⟨s, hs⟩) := fun s hs => dif_pos hs
  refine ⟨g, ⟨fun a ha b hb l => ?_, fun a ha b hb d hd l => ?_, fun a ha b hb l => ?_⟩, fun s hs => ?_, fun s hs l => ?_⟩
  · rw [gs a ha, gs b hb]; exact (w1.1 _ _).1 (by beta_reduce; rw [k, k]; exact l)
  · rw [gs a ha, gs b hb, gs d hd]; exact (w1.2.1 _ _ _).1 (by beta_reduce; rw [k, k, k]; exact l)
  · rw [gs a ha, gs b hb]; exact (w1.2.2 _ _).1 (by beta_reduce; rw [k, k]; exact l)
  · rw [gs s hs]; exact w2 _
  · rw [gs s hs]; exact (w3 _ (by rw [k]; exact l)).trans (k s hs)

include h up in
/-- If `z` stands for `ϑ_i b` and resembles a later point, a smaller `z'` with witnesses below `z` stands for `ϑ_i b`. -/
theorem descend {κ : ℕ → M} {i : ℕ} (mo : ∀ j < i, κ j < κ (j + 1)) {b : Tt} {x μ y z β : M} (h1 : κ i < z)
    (h2 : Re P R n b (i + 1) (Function.update κ (i + 1) z) μ none x) (h3 : z < μ) (h4 : x < μ) (h5 : P x μ y) (h6 : R z β)
    (h7 : y < β) (h8 : Vis P z μ) : ∃ z' < z, κ i < z' ∧ ∃ x' μ' y', y' < z ∧ Re P R n b (i + 1) (Function.update κ (i + 1) z') μ' none x' ∧
      z' < μ' ∧ x' < μ' ∧ P x' μ' y' ∧ R z' y' ∧ Vis P z' μ' := by
  obtain ⟨-, S, S1, S2, S3⟩ := wits up b _ _ _ _ _ h2 (upd_lt h1 mo h3) (mono_upd h1 mo) (by simp)
  obtain ⟨V, V1, V2, V3⟩ := vis_wit (R := R) up h8
  have μy := up _ _ _ h5
  have lo := le_top mo
  obtain ⟨g, g1, g2, g3⟩ := copy h h6 (S := S ∪ V ∪ ({z, x, μ, y} ∪ κ '' {j | j ≤ i}))
    ((S1.union V1).union ((by simp : Set.Finite _).union ((Set.finite_le_nat i).image κ))) (by
      rintro s ((hs | hs) | hs | ⟨j, hj, rfl⟩)
      · exact ((S2 s hs).trans μy).trans_lt h7
      · exact ((V2 s hs).trans μy).trans_lt h7
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl | rfl
        exacts [(h3.trans_le μy).trans h7, (h4.trans_le μy).trans h7, μy.trans_lt h7, h7]
      · exact ((lo j hj).trans_lt h1).trans ((h3.trans_le μy).trans h7))
  have mz : z ∈ S ∪ V ∪ ({z, x, μ, y} ∪ κ '' {j | j ≤ i}) := .inr (.inl (by simp))
  have mx : x ∈ S ∪ V ∪ ({z, x, μ, y} ∪ κ '' {j | j ≤ i}) := .inr (.inl (by simp))
  have mμ : μ ∈ S ∪ V ∪ ({z, x, μ, y} ∪ κ '' {j | j ≤ i}) := .inr (.inl (by simp))
  have my : y ∈ S ∪ V ∪ ({z, x, μ, y} ∪ κ '' {j | j ≤ i}) := .inr (.inl (by simp))
  have mκ : ∀ j ≤ i, κ j ∈ S ∪ V ∪ ({z, x, μ, y} ∪ κ '' {j | j ≤ i}) := fun j hj => .inr (.inr ⟨j, hj, rfl⟩)
  have fκ : ∀ j ≤ i, g (κ j) = κ j := fun j hj => g3 _ (mκ j hj) ((lo j hj).trans_lt h1)
  have r := S3 g (g1.sub fun s hs => .inl (.inl hs))
  have r' := V3 g (g1.sub fun s hs => .inl (.inr hs))
  rw [Function.comp_update] at r
  refine ⟨g z, g2 _ mz, by rw [← fκ i le_rfl]; exact g1.1 _ (mκ i le_rfl) _ mz h1, g x, g μ, g y, g2 _ my, ?_, g1.1 _ mz _ mμ h3,
    g1.1 _ mx _ mμ h4, g1.2.1 _ mx _ mμ _ my h5, g1.2.2 _ mz _ my (h.mid h6 (h3.le.trans μy) h7.le), r'⟩
  refine re_env b _ _ _ _ _ _ _ (fun j hj => ?_) le_rfl r
  by_cases q : j = i + 1
  · subst q; simp
  · rw [Function.update_of_ne q, Function.update_of_ne q]; exact fκ j (by omega)

variable (mono : ∀ x x' y z z', x ≤ x' → P x y z → P x' y z' → z ≤ z')
  (cls : ∀ x x' μ y y', P x μ y → P x' μ y' → y < y' → ∀ μ₂ y₂ y₂', P x μ₂ y₂ → P x' μ₂ y₂' → y₂ < y₂')
  (total : ∀ x x' y z, P x y z → x' < y → ∃ z', P x' y z')

/-- `p` takes a greater value at `z` than at every smaller point. -/
def New (P : M → M → M → Prop) (z : M) : Prop := ∀ x < z, ∀ μ > z, ∀ y y', P x μ y → P z μ y' → y < y'

include h up mono cls total in
/-- If `z` resembles a point beyond which a greater value of `p` has been seen, then `p` is new at `z`. -/
theorem vis_new {z μ : M} (h1 : Vis P z μ) (h2 : R z μ) : New P z := by
  obtain ⟨V, V1, V2, V3⟩ := vis_wit (R := R) up h1
  intro x xz μ₂ zμ y y' hy hy'
  have zμ₁ := vis_lt up h1
  obtain ⟨ξ, ν, u, v, k1, k2, k3, k4, k5, k6⟩ := h1
  have νv := up _ _ _ k4
  obtain ⟨g, g1, g2, g3⟩ := copy h h2 (S := {x, z, ξ, ν, u, v}) (by simp) (by
    rintro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [xz.trans zμ₁, zμ₁, (k2.trans_le νv).trans k6, νv.trans_lt k6, k5.trans k6, k6])
  have e : g x = x := g3 x (by simp) xz
  have a1 : x < g z := by have := g1.1 x (by simp) z (by simp) xz; rwa [e] at this
  have a3 := g1.2.1 z (by simp) ν (by simp) u (by simp) k3
  have a4 := g1.2.1 ξ (by simp) ν (by simp) v (by simp) k4
  have a5 := g1.1 u (by simp) v (by simp) k5
  obtain ⟨y1, hy1⟩ := total _ (g z) _ _ hy' ((g2 z (by simp)).trans zμ)
  obtain ⟨y2, hy2⟩ := total _ (g ξ) _ _ hy' ((g2 ξ (by simp)).trans zμ)
  exact ((mono _ _ _ _ _ a1.le hy hy1).trans_lt (cls _ _ _ _ _ a3 a4 a5 _ _ _ hy1 hy2)).trans_le (mono _ _ _ _ _ (g2 ξ (by simp)).le hy2 hy')

include h up mono cls total in
theorem re_new : ∀ (t : Tt) (m : ℕ) (κ : ℕ → M) (β : M) (o : Option M) (z : M), (∀ j ≤ m, New P (κ j)) →
    Re P R n t m κ β o z → New P z
  | .om _, _, _, _, none, _, hκ, k => by rw [k.2]; exact hκ _ k.1
  | .om _, _, _, _, some _, _, _, k => k.elim
  | .nil, _, _, _, none, _, _, k => k.elim
  | .nil, _, _, _, some _, _, _, k => by
    obtain ⟨-, w, k1, k2, -⟩ := k
    exact vis_new up h mono cls total k1 k2
  | .cons _ l, _, _, _, _, _, hκ, k => by
    obtain ⟨-, x, ζ, ω, μ, y, -, -, -, -, -, -, -, k⟩ := k
    exact re_new l _ _ _ _ _ hκ k
  | .th _ _, _, _, _, none, _, _, k => by
    obtain ⟨-, -, -, x, μ, y, -, -, -, k3, -, k4, k5, k6⟩ := k
    exact vis_new up h mono cls total k6 (h.mid k5 k3.le (up _ _ _ k4))
  | .th _ _, _, _, _, some _, _, _, k => k.elim

include h up total in
/-- Below `ζ ≤₁ p (b, μ)` all sums with smaller exponents have room. -/
theorem room {κ : ℕ → M} {β ζ ω μ b y : M} (hb : b < ζ) (hB : New P b) (hy : P b μ y) (hR : R ζ y) (hβ : y < β)
    (hV : Vis P ζ ω) (hω : ω < μ) : ∀ (s : Tt), Wf n n true s →
    (∀ e, Mem e s → ∃ x < b, Re P R n e n κ β none x) → ∀ m < ζ, ∃ z < ζ, Re P R n s n κ β (some m) z
  | .om _, g, _, _, _ => g.elim
  | .th _ _, g, _, _, _ => g.elim
  | .nil, _, _, m, hm => by
    obtain ⟨V, V1, V2, V3⟩ := vis_wit (R := R) up hV
    have ωy := hω.trans_le (up _ _ _ hy)
    have ζω := vis_lt up hV
    obtain ⟨g', w1, w2, w3⟩ := copy h hR (S := V ∪ {m, ζ, ω}) (V1.union (by simp)) (by
      rintro s (hs | hs)
      · exact (V2 s hs).trans_lt ωy
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl
        exacts [(hm.trans ζω).trans ωy, ζω.trans ωy, ωy])
    have o1 := w1.1 m (.inr (by simp)) ζ (.inr (by simp)) hm
    rw [w3 m (.inr (by simp)) hm] at o1
    exact ⟨g' ζ, w2 _ (.inr (by simp)), o1, g' ω, V3 g' (w1.sub fun s hs => .inl hs),
      w1.2.2 _ (.inr (by simp)) _ (.inr (by simp)) (h.mid hR ζω.le ωy.le), ((w2 _ (.inr (by simp))).trans (ζω.trans ωy)).trans hβ⟩
  | .cons a l, g, H, m, hm => by
    obtain ⟨x, xb, hx⟩ := H a (.inl rfl)
    obtain ⟨V, V1, V2, V3⟩ := vis_wit (R := R) up hV
    have ζω := vis_lt up hV
    have xζ := xb.trans hb
    obtain ⟨y', hy'⟩ := total _ x _ _ hy (xζ.trans (ζω.trans hω))
    have l1 : y' < y := hB x xb _ (hb.trans (ζω.trans hω)) _ _ hy' hy
    have μy' := up _ _ _ hy'
    have ωy := hω.trans_le (up _ _ _ hy)
    obtain ⟨g', w1, w2, w3⟩ := copy h hR (S := V ∪ {m, x, ζ, ω, μ, y'}) (V1.union (by simp)) (by
      rintro s (hs | hs)
      · exact (V2 s hs).trans_lt ωy
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [(hm.trans ζω).trans ωy, (xζ.trans ζω).trans ωy, ζω.trans ωy, ωy, μy'.trans_lt l1, l1])
    have e0 : g' m = m := w3 m (.inr (by simp)) hm
    have e1 : g' x = x := w3 x (.inr (by simp)) xζ
    have o1 : m < g' ζ := by have := w1.1 m (.inr (by simp)) ζ (.inr (by simp)) hm; rwa [e0] at this
    have o2 : x < g' ζ := by have := w1.1 x (.inr (by simp)) ζ (.inr (by simp)) xζ; rwa [e1] at this
    have p1 : P x (g' μ) (g' y') := by
      have := w1.2.1 x (.inr (by simp)) μ (.inr (by simp)) y' (.inr (by simp)) hy'; rwa [e1] at this
    have r1 : R (g' ζ) (g' y') := w1.2.2 ζ (.inr (by simp)) y' (.inr (by simp)) (h.mid hR ((ζω.trans hω).le.trans μy') l1.le)
    have b1 : g' y' < ζ := w2 y' (.inr (by simp))
    obtain ⟨z, z1, z2⟩ := room hb hB hy hR hβ hV hω l g.2.2 (fun e he => H e (.inr he)) (g' y') b1
    exact ⟨z, z1, rfl, x, g' ζ, g' ω, g' μ, g' y', hx, o1, o2, p1, r1, (b1.trans (ζω.trans ωy)).trans hβ,
      ⟨V3 g' (w1.sub fun s hs => .inl hs), w1.1 _ (.inr (by simp)) _ (.inr (by simp)) hω⟩, z2⟩

theorem mem_wf : ∀ (l : Tt), Wf n n true l → ∀ e, Mem e l → Wf n n false e
  | .om _, _, _, h => h.elim
  | .th _ _, _, _, h => h.elim
  | .nil, _, _, h => h.elim
  | .cons a l, g, e, h => by
    rcases h with rfl | h
    · exact g.2.1
    · exact mem_wf l g.2.2 e h

theorem mem_par {k : ℕ} : ∀ (l e c : Tt), Mem e l → Par k e c → Par k l c
  | .om _, _, _, h, _ => h.elim
  | .th _ _, _, _, h, _ => h.elim
  | .nil, _, _, h, _ => h.elim
  | .cons a l, e, c, h, h' => by
    rcases h with rfl | h
    · exact .inl h'
    · exact .inr (mem_par l e c h h')

include up in
theorem re_ge : ∀ (l : Tt) (m : ℕ) (κ : ℕ → M) (β s z : M), Re P R n l m κ β (some s) z → s ≤ z
  | .om _, _, _, _, _, _, h => h.elim
  | .th _ _, _, _, _, _, _, h => h.elim
  | .nil, _, _, _, _, _, h => (show _ < _ from h.1).le
  | .cons a l, m, κ, β, s, z, h => by
    obtain ⟨-, x, ζ, ω, μ, y, -, h2, -, h4, -, -, h8, h6⟩ := h
    exact (((show s < ζ from h2).trans ((vis_lt up h8.1).trans h8.2)).le.trans (up _ _ _ h4)).trans (re_ge l _ _ _ y z h6)

include up in
theorem re_gt {m : ℕ} {κ : ℕ → M} {β : M} {o : Option M} {a l : Tt} {z : M} (h : Re P R n (.cons a l) m κ β o z) :
    m = n ∧ o.getD (κ n) < z := by
  obtain ⟨h0, x, ζ, ω, μ, y, -, h2, -, h4, -, -, h8, h6⟩ := h
  exact ⟨h0, (h2.trans ((vis_lt up h8.1).trans h8.2)).trans_le ((up _ _ _ h4).trans (re_ge up l _ _ _ y z h6))⟩

/-- From level `m` into the scope of `ϑ_i`, where `z` stands for `Ω_{i+1}`. -/
theorem inner {c a : Tt} {i m : ℕ} {κ : ℕ → M} {β μ z w : M} (hc : Par (i + 1) a c) (im : i ≤ m)
    (h : Re P R n c m κ β none w) (h' : ∀ j b, c = .th j b → Re P R n c j κ z none w) :
    Re P R n c (i + 1) (Function.update κ (i + 1) z) μ none w := by
  have lv : (∃ j ≤ i, c = .om j) ∨ ∃ j ≤ i, ∃ b, c = .th j b := by
    clear h h'
    induction a with
    | om j => exact .inl ⟨j, by have := hc.1; omega, hc.2⟩
    | nil => exact hc.elim
    | cons a l iha ihl => exact hc.elim iha ihl
    | th j b ih =>
      rcases hc with hb | hb
      · exact .inr ⟨j, by have := hb.1; omega, b, hb.2⟩
      · exact ih hb.2
  rcases lv with ⟨j, hj, rfl⟩ | ⟨j, hj, b, rfl⟩
  · exact ⟨by omega, by rw [Function.update_of_ne (by omega)]; exact h.2⟩
  · rcases hj.lt_or_eq with q | rfl
    · obtain ⟨-, k1, k2, x, μ', y, k3, -, k5, k6⟩ := h
      refine ⟨by omega, k1, by rwa [Function.update_of_ne (by omega)], x, μ', y, fun _ => ?_, fun l => by omega, ?_, k6⟩
      · rw [Function.update_of_ne (by omega)]; exact k3 (by omega)
      · refine re_env b _ _ _ _ _ _ _ (fun q hq => ?_) le_rfl k5
        by_cases hqj : q = j + 1
        · subst hqj; simp
        · rw [Function.update_of_ne hqj, Function.update_of_ne hqj, Function.update_of_ne (by omega)]
    · obtain ⟨-, k1, k2, x, μ', y, -, k4, k5, k6⟩ := h' j b rfl
      refine ⟨by omega, k1, by rwa [Function.update_of_ne (by omega)], x, μ', y, fun _ => ?_, fun l => by omega, ?_, k6⟩
      · simpa using k4 rfl
      · refine re_env b _ _ _ _ _ _ _ (fun q hq => ?_) le_rfl k5
        by_cases hqj : q = j + 1
        · subst hqj; simp
        · rw [Function.update_of_ne hqj, Function.update_of_ne hqj, Function.update_of_ne hqj]

/-- On a level above its own, the witnesses of `ϑ_i a` lie below `Ω_{i+1}`. -/
theorem re_low {i m : ℕ} {κ : ℕ → M} {β z w : M} {a : Tt} (h : Re P R n (.th i a) m κ β none w) (im : i < m) (hz : κ (i + 1) ≤ z) :
    Re P R n (.th i a) i κ z none w := by
  obtain ⟨-, k1, k2, x, μ', y, k3, -, k5, k6⟩ := h
  exact ⟨le_rfl, k1, k2, x, μ', y, fun q => by omega, fun _ => (k3 im).trans_le hz, k5, k6⟩

theorem re_lt {i m : ℕ} {κ : ℕ → M} {β w : M} {a : Tt} (up : ∀ x y z, P x y z → y ≤ z)
    (h : Re P R n (.th i a) m κ β none w) (im : i < m) : w < κ (i + 1) := by
  obtain ⟨-, -, -, x, μ', y, k3, -, -, k6, -, k8, -, -⟩ := h
  exact (k6.trans_le (up _ _ _ k8)).trans (k3 im)

include h up mono cls total in
/-- **Smaller terms stand lower.** -/
theorem lower {a b : Tt} (l : Lt a b) : ∀ (m : ℕ) (κ : ℕ → M) (β : M) (o : Option M) (z : M), m ≤ n → (∀ j ≤ m, κ j < β) →
    (∀ j < m, κ j < κ (j + 1)) → (∀ j ≤ m, New P (κ j)) → (∀ s ∈ o, s < β) → Re P R n b m κ β o z → Wf n m o.isSome a →
    (∀ c, Par m a c → ∃ w, Re P R n c m κ β none w) →
    ∃ z' < z, Re P R n a m κ β o z' ∧ ∀ i a', a = .th i a' → Re P R n a i κ z none z' := by
  have mle : ∀ {κ : ℕ → M} {m i j : ℕ}, (∀ j < m, κ j < κ (j + 1)) → i ≤ j → j ≤ m → κ i ≤ κ j := fun mo ij jm =>
    le_top (fun k hk => mo k (by omega)) _ ij
  induction l with
  | @om_om i j ij =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none => exact ⟨κ i, by rw [hz.2]; exact (mo i (by have := hz.1; omega)).trans_le (mle mo ij hz.1), ⟨g, rfl⟩, by simp⟩
  | @om_th i j b ij =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none => exact ⟨κ i, (mle mo ij hz.1).trans_lt hz.2.2.1, ⟨g, rfl⟩, by simp⟩
  | @th_om i j a ij =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      have im : i < m := lt_of_lt_of_le ij hz.1
      obtain ⟨w, hw⟩ := ex _ (.inl ⟨im, rfl⟩)
      have k : κ (i + 1) ≤ z := by rw [hz.2]; exact mle mo ij hz.1
      exact ⟨w, (re_lt up hw im).trans_le k, hw, fun _ _ e => by cases e; exact re_low hw im k⟩
  | @th_th i j a b ij =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      have im : i < m := lt_of_lt_of_le ij hz.1
      obtain ⟨w, hw⟩ := ex _ (.inl ⟨im, rfl⟩)
      have k : κ (i + 1) ≤ z := (mle mo ij hz.1).trans hz.2.2.1.le
      exact ⟨w, (re_lt up hw im).trans_le k, hw, fun _ _ e => by cases e; exact re_low hw im k⟩
  | om_cons i a l =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      obtain ⟨rfl, k⟩ := re_gt up hz
      exact ⟨κ i, (mle mo g le_rfl).trans_lt k, ⟨g, rfl⟩, by simp⟩
  | th_cons i b a l =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      obtain ⟨rfl, k⟩ := re_gt up hz
      obtain ⟨w, hw⟩ := ex _ (.inl ⟨g.2.1, rfl⟩)
      have k' : κ (i + 1) ≤ z := (mle mo g.2.1 le_rfl).trans (show κ m < z from k).le
      exact ⟨w, (re_lt up hw g.2.1).trans_le k', hw, fun _ _ e => by cases e; exact re_low hw g.2.1 k'⟩
  | nil_cons a l =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | none => exact absurd g (by simp [Wf])
    | some s =>
      obtain ⟨-, x, ζ, ω, μ, y, -, h2, -, h4, h5, h7, h8, h6⟩ := hz
      have ζω := vis_lt up h8.1
      have ωy := h8.2.trans_le (up _ _ _ h4)
      exact ⟨ζ, (ζω.trans ωy).trans_le (re_ge up l _ _ _ y z h6), ⟨h2, ω, h8.1, h.mid h5 ζω.le ωy.le, ωy.trans h7⟩, by simp⟩
  | @tail a l l' _ ih =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    obtain ⟨rfl, x, ζ, ω, μ, y, h1, h2, h3, h4, h5, h7, h8, h6⟩ := hz
    have g' : Wf m m true l := by cases o <;> exact g.2.2
    obtain ⟨z', k1, k2, -⟩ := ih m κ β (some y) z mn hκ mo hN (by rintro s hs; cases hs; exact h7) h6 g' fun c hc => ex c (.inr hc)
    exact ⟨z', k1, ⟨rfl, x, ζ, ω, μ, y, h1, h2, h3, h4, h5, h7, h8, k2⟩, by simp⟩
  | @head a b s l' _ _ ih ihs =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    obtain ⟨rfl, x, ζ, ω, μ, y, h1, h2, h3, h4, h5, h7, h8, h6⟩ := hz
    have g' : Wf m m true (.cons a s) := by cases o <;> exact g
    obtain ⟨z', k1, k2⟩ := room up h total h3 (re_new up h mono cls total b m κ β none x hN h1) h4 h5 h7 h8.1 h8.2 (.cons a s) g' (by
      rintro e (rfl | he)
      · obtain ⟨w, w1, w2, -⟩ := ih m κ β none x le_rfl hκ mo hN (by simp) h1 g'.2.1 fun c hc => ex c (.inl hc)
        exact ⟨w, w1, w2⟩
      · obtain ⟨w, w1, w2, -⟩ := ihs e he m κ β none x le_rfl hκ mo hN (by simp) h1 (mem_wf s g'.2.2 e he)
          fun c hc => ex c (.inr (mem_par s e c he hc))
        exact ⟨w, w1, w2⟩) (o.getD (κ m)) h2
    exact ⟨z', k1.trans ((vis_lt up h8.1).trans (h8.2.trans_le ((up _ _ _ h4).trans (re_ge up l' _ _ _ y z h6)))), k2, by simp⟩
  | @arg i a b _ _ ih ihs =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      have hz0 := hz
      obtain ⟨im, iN, h2, x, μ, y, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hz
      have moi : ∀ j < i, κ j < κ (j + 1) := fun j hj => mo j (by omega)
      have hN' : ∀ j ≤ i + 1, New P (Function.update κ (i + 1) z j) := fun j hj => by
        by_cases q : j = i + 1
        · subst q; simpa using vis_new up h mono cls total h10 (h.mid h9 h6.le (up _ _ _ h8))
        · rw [Function.update_of_ne q]; exact hN j (by omega)
      obtain ⟨x', l1, l2, -⟩ := ih (i + 1) _ μ none x iN (upd_lt h2 moi h6) (mono_upd h2 moi) hN' (by simp) h5 g.2.2 (by
        intro c hc
        obtain ⟨w, w1, w2, w3⟩ := ihs c hc m κ β none z mn hκ mo hN (by simp) hz0 (par_wf a c _ _ hc g.2.2 m im) (by
          intro d hd
          rcases im.lt_or_eq with q | rfl
          · obtain ⟨w0, hw0⟩ := ex _ (.inl ⟨q, rfl⟩)
            obtain ⟨-, -, v2, x0, μ0, y0, v3, -, v5, v6, -, v8, -, -⟩ := hw0
            obtain ⟨w, hw⟩ := par_re a _ (i + 1) _ _ _ _ le_rfl (mono_upd v2 moi) v5 c hc
            have hw' : Re P R n c m κ β none w := re_conv ⟨a, hc⟩ (fun j hj => Function.update_of_ne (by omega) _ _) im hw
              (fun _ => by simpa using ((v6.trans_le (up _ _ _ v8)).trans (v3 q)).le) fun e => by omega
            exact par_re c m m κ β none w le_rfl mo hw' d hd
          · exact ex d (.inr ⟨le_rfl, par_trans (by omega) a c d hc hd⟩))
        exact ⟨w, inner hc im w2 w3⟩)
      obtain ⟨y', hy'⟩ := total _ x' _ _ h8 (l1.trans h7)
      obtain ⟨z', e1, e2, x2, μ2, y2, e3, e4, e5, e6, e7, e8⟩ := descend up h moi h2 l2 h6 (l1.trans h7) hy' h9
        (re_new up h mono cls total b _ _ _ _ _ hN' h5 x' l1 μ h7 _ _ hy' h8) h10
      have zy : z < y := h6.trans_le (up _ _ _ h8)
      exact ⟨z', e1, ⟨im, iN, e2, x2, μ2, y2, fun q => (e3.trans zy).trans (h3 q), fun q => (e3.trans zy).trans (h4 q), e4, e5, e6, e7, e8⟩,
        fun _ _ e => by cases e; exact ⟨le_rfl, iN, e2, x2, μ2, y2, fun q => by omega, fun _ => e3, e4, e5, e6, e7, e8⟩⟩
  | @under i a b c hc _ ih =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      obtain ⟨im, iN, h2, x, μ, y, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hz
      have moi : ∀ j < i, κ j < κ (j + 1) := fun j hj => mo j (by omega)
      have zy : z < y := h6.trans_le (up _ _ _ h8)
      obtain ⟨w, hw⟩ := par_re b _ (i + 1) _ _ _ _ le_rfl (mono_upd h2 moi) h5 c hc
      have ek : ∀ j ≤ i, Function.update κ (i + 1) z j = κ j := fun j hj => Function.update_of_ne (by omega) _ _
      have w1 : Re P R n c m κ β none w := re_conv ⟨b, hc⟩ ek im hw
        (fun q => by simpa using (zy.trans (h3 q)).le) fun q => by simpa using (zy.trans (h4 q)).le
      have w2 : Re P R n c i κ z none w := re_conv ⟨b, hc⟩ ek le_rfl hw (fun q => by omega) fun _ => by simp
      have wz : w < z := (wits up c i κ z none w w2 (fun j hj => (le_top moi j hj).trans_lt h2) moi (by simp)).1
      obtain ⟨z', k1, k2, k3⟩ := ih m κ β none w mn hκ mo hN (by simp) w1 g ex
      exact ⟨z', k1.trans wz, k2, fun i' a' e => re_env _ _ _ _ _ _ _ _ (fun _ _ => rfl) wz.le (k3 i' a' e)⟩
  | @is i a b hc =>
    intro m κ β o z mn hκ mo hN ho hz g ex
    cases o with
    | some _ => exact g.elim
    | none =>
      obtain ⟨im, iN, h2, x, μ, y, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hz
      have moi : ∀ j < i, κ j < κ (j + 1) := fun j hj => mo j (by omega)
      have zy : z < y := h6.trans_le (up _ _ _ h8)
      obtain ⟨w, hw⟩ := par_re b _ (i + 1) _ _ _ _ le_rfl (mono_upd h2 moi) h5 _ hc
      have ek : ∀ j ≤ i, Function.update κ (i + 1) z j = κ j := fun j hj => Function.update_of_ne (by omega) _ _
      have w1 : Re P R n (.th i a) m κ β none w := re_conv ⟨b, hc⟩ ek im hw
        (fun q => by simpa using (zy.trans (h3 q)).le) fun q => by simpa using (zy.trans (h4 q)).le
      have w2 : Re P R n (.th i a) i κ z none w := re_conv ⟨b, hc⟩ ek le_rfl hw (fun q => by omega) fun _ => by simp
      have wz : w < z := (wits up _ i κ z none w w2 (fun j hj => (le_top moi j hj).trans_lt h2) moi (by simp)).1
      exact ⟨w, wz, w1, fun _ _ e => by cases e; exact w2⟩

/-! ### The tower -/

variable (fresh : ∀ z, ∃ ξ > z, ∀ μ y y', P z μ y → P ξ μ y' → y < y')
  (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)

include total fresh big in
theorem see (z : M) : ∃ μ, Vis P z μ := by
  obtain ⟨ξ, k1, k2⟩ := fresh z
  obtain ⟨ν, u1, ⟨x', z', u2⟩, -⟩ := big ξ
  obtain ⟨u, hu⟩ := total _ z _ _ u2 (k1.trans u1)
  obtain ⟨v, hv⟩ := total _ ξ _ _ u2 u1
  obtain ⟨μ, u3, -⟩ := big v
  exact ⟨μ, ξ, ν, u, v, k1, u1, hu, hv, k2 _ _ _ hu hv, u3⟩

include h up total fresh big in
/-- Over points `Ω_1 < … < Ω_n`, all `≤₁ ∞`, every term has a value. -/
theorem exists_re {Ω : ℕ → M} (mo : ∀ j < n, Ω j < Ω (j + 1)) (hΩ : ∀ j < n, ∀ β, Ω (j + 1) ≤ β → R (Ω (j + 1)) β) :
    ∀ (t : Tt) (m : ℕ) (o : Option M), m ≤ n → Wf n m o.isSome t → ∃ B z, Ω n ≤ B ∧ Re P R n t m Ω B o z ∧
      ∀ i b, t = .th i b → Re P R n t i Ω (Ω (i + 1)) none z
  | .om j, m, none, _, g => ⟨Ω n, Ω j, le_rfl, ⟨g, rfl⟩, by simp⟩
  | .om _, _, some _, _, g => g.elim
  | .nil, _, none, _, g => absurd g (by simp [Wf])
  | .nil, _, some s, _, _ => by
    obtain ⟨z, u1, -, u3⟩ := big s
    obtain ⟨w, u4⟩ := see total fresh big z
    obtain ⟨B, v1, -, -⟩ := big (max w (Ω n))
    exact ⟨B, z, (le_max_right _ _).trans v1.le, ⟨u1, w, u4, u3 _ (vis_lt up u4).le, (le_max_left _ _).trans_lt v1⟩, by simp⟩
  | .cons a l, m, o, mn, g => by
    have g' : m = n ∧ Wf n m false a ∧ Wf n m true l := by cases o <;> exact g
    obtain ⟨B1, x, b1, h1, -⟩ := exists_re mo hΩ a m none mn g'.2.1
    obtain ⟨ζ, u1, -, u3⟩ := big (max x (o.getD (Ω n)))
    obtain ⟨ω, u4⟩ := see total fresh big ζ
    obtain ⟨μ, u5, ⟨x', z', u2⟩, -⟩ := big ω
    have xζ := (le_max_left _ _).trans_lt u1
    have ζω := vis_lt up u4
    obtain ⟨y, hy⟩ := total _ x _ _ u2 (xζ.trans (ζω.trans u5))
    obtain ⟨B2, z, b2, h2, -⟩ := exists_re mo hΩ l m (some y) mn g'.2.2
    obtain ⟨B, v1, -, -⟩ := big (max (max B1 B2) y)
    have k1 : B1 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans v1.le
    have k2 : B2 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans v1.le
    exact ⟨B, z, b1.trans k1, ⟨g'.1, x, ζ, ω, μ, y, re_env a _ _ _ _ _ _ _ (fun _ _ => rfl) k1 h1, (le_max_right _ _).trans_lt u1,
      xζ, hy, u3 _ ((ζω.trans u5).le.trans (up _ _ _ hy)), (le_max_right _ _).trans_lt v1, ⟨u4, u5⟩,
      re_env l _ _ _ _ _ _ _ (fun _ _ => rfl) k2 h2⟩, by simp⟩
  | .th _ _, _, some _, _, g => g.elim
  | .th i b, m, none, mn, g => by
    obtain ⟨im, iN, g⟩ := g
    obtain ⟨B1, x, b1, h1, -⟩ := exists_re mo hΩ b (i + 1) none iN g
    obtain ⟨ω, u4⟩ := see total fresh big (Ω (i + 1))
    obtain ⟨μ, u1, ⟨x', z', u2⟩, -⟩ := big (max (max x B1) ω)
    have xμ : x < μ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt u1
    have B1μ : B1 < μ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt u1
    have ωμ : ω < μ := (le_max_right _ _).trans_lt u1
    have Ωμ : Ω (i + 1) < μ := (vis_lt up u4).trans ωμ
    obtain ⟨y, hy⟩ := total _ x _ _ u2 xμ
    obtain ⟨β, v1, -, -⟩ := big y
    obtain ⟨z, e1, e2, x2, μ2, y2, e3, e4, e5, e6, e7, e8⟩ := descend up h (κ := Ω) (i := i) (fun j hj => mo j (by omega)) (mo i iN)
      (by rw [Function.update_eq_self]; exact re_env b _ _ _ _ _ _ _ (fun _ _ => rfl) B1μ.le h1) Ωμ xμ hy
      (hΩ i iN β ((Ωμ.le.trans (up _ _ _ hy)).trans v1.le)) v1
      (by obtain ⟨ξ, ν, u, v, q1, q2, q3, q4, q5, q6⟩ := u4; exact ⟨ξ, ν, u, v, q1, q2, q3, q4, q5, q6.trans ωμ⟩)
    have k : Ω (i + 1) ≤ Ω n := le_top mo _ iN
    exact ⟨Ω n, z, le_rfl, ⟨im, iN, e2, x2, μ2, y2, fun _ => e3, fun _ => e3.trans_le k, e4, e5, e6, e7, e8⟩,
      fun _ _ e => by cases e; exact ⟨le_rfl, iN, e2, x2, μ2, y2, fun q => by omega, fun _ => e3, e4, e5, e6, e7, e8⟩⟩

include h up mono cls total fresh big in
/-- **Every `α ≤₁ ∞` has the closed terms of level `0` below it**, for each number `n` of collapses. -/
theorem tower [WellFoundedLT M] {α κ₀ : M} (h₀ : ∀ x, κ₀ ≤ x) (h0 : κ₀ < α) (hα : ∀ β, α ≤ β → R α β) (n : ℕ) (hn : 0 < n) :
    ∃ v : Tt → M, (∀ t, Wf n 0 false t → v t < α) ∧ ∀ s t, Wf n 0 false s → Wf n 0 false t → Lt s t → v s < v t := by
  classical
  choose nx nx1 nx2 nx3 using big
  let Ω : ℕ → M := fun j => Nat.casesOn j κ₀ fun j => nx^[j] α
  have mo : ∀ j < n, Ω j < Ω (j + 1) := fun j _ => by
    cases j with
    | zero => exact h0
    | succ j => show nx^[j] α < nx^[j + 1] α; rw [Function.iterate_succ_apply']; exact nx1 _
  have hΩ : ∀ j < n, ∀ β, Ω (j + 1) ≤ β → R (Ω (j + 1)) β := fun j _ => by
    cases j with
    | zero => exact hα
    | succ j => show ∀ β, nx^[j + 1] α ≤ β → R (nx^[j + 1] α) β; rw [Function.iterate_succ_apply']; exact nx3 _
  have hκ : ∀ j ≤ 0, Ω j < α := fun j hj => by
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact h0
  have ex : ∀ t, Wf n 0 false t → ∃ z, Re P R n t 0 Ω α none z := by
    intro t g
    obtain ⟨B, z, -, k, k'⟩ := exists_re up h total fresh (fun m => ⟨nx m, nx1 m, nx2 m, nx3 m⟩) mo hΩ t 0 none (by omega) g
    cases t with
    | om j => exact ⟨z, k.1, k.2⟩
    | nil => exact k.elim
    | cons a l => exact absurd k.1 (by omega)
    | th i b =>
      obtain rfl : i = 0 := by have := k.1; omega
      exact ⟨z, k' 0 b rfl⟩
  have ls : ∀ t, ∃ z, Wf n 0 false t → Re P R n t 0 Ω α none z ∧ ∀ z', Re P R n t 0 Ω α none z' → z ≤ z' := fun t => by
    by_cases g : Wf n 0 false t
    · obtain ⟨z, z1, z2⟩ := (wellFounded_lt (α := M)).has_min {z | Re P R n t 0 Ω α none z} (ex t g)
      exact ⟨z, fun _ => ⟨z1, fun z' hz' => not_lt.1 (z2 z' hz')⟩⟩
    · exact ⟨α, fun g' => absurd g' g⟩
  choose v hv using ls
  refine ⟨v, fun t g => (wits up t 0 Ω α none _ (hv t g).1 hκ (by omega) (by simp)).1, fun s t gs gt l => ?_⟩
  obtain ⟨z', k1, k2, -⟩ := lower up h mono cls total l 0 Ω α none _ (by omega) hκ (by omega) (fun j hj x hx => by
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact absurd hx (h₀ x).not_gt) (by simp) (hv t gt).1 gs
    fun c hc => (no_par s c hc).elim
  exact ((hv s gs).2 z' k2).trans_lt k1

/-- `tower` for a function that grows strictly with its small argument, defined for `y ∈ E`. -/
theorem tower_strict [WellFoundedLT M] {E : Set M} {p : M → M → M} {R : M → M → Prop} (h : ResP (Jump.Gr E p) R)
    (up : ∀ x y, x < y → y ∈ E → y ≤ p x y) (mono : ∀ x x' y, x < x' → x' < y → y ∈ E → p x y < p x' y)
    (big : ∀ m : M, ∃ μ > m, μ ∈ E ∧ ∀ β, μ ≤ β → R μ β) {α κ₀ : M} (h₀ : ∀ x, κ₀ ≤ x) (h0 : κ₀ < α)
    (hα : ∀ β, α ≤ β → R α β) (n : ℕ) (hn : 0 < n) :
    ∃ v : Tt → M, (∀ t, Wf n 0 false t → v t < α) ∧ ∀ s t, Wf n 0 false s → Wf n 0 false t → Lt s t → v s < v t := by
  have m1 : ∀ x x' y z z', x < x' → Jump.Gr E p x y z → Jump.Gr E p x' y z' → z < z' := fun x x' y z z' l h1 h2 => by
    rw [h1.2.2, h2.2.2]; exact mono x x' y l h2.1 h2.2.1
  have m2 : ∀ x x' y z z', x ≤ x' → Jump.Gr E p x y z → Jump.Gr E p x' y z' → z ≤ z' := fun x x' y z z' l h1 h2 => by
    rcases l.lt_or_eq with l | rfl
    · exact (m1 _ _ _ _ _ l h1 h2).le
    · exact (h1.2.2.trans h2.2.2.symm).le
  refine tower (P := Jump.Gr E p) (fun x y z hz => hz.2.2 ▸ up x y hz.1 hz.2.1) h m2 (fun x x' μ y y' h1 h2 l μ₂ y₂ y₂' h3 h4 => ?_)
    (fun x x' y z h1 h2 => ⟨_, h2, h1.2.1, rfl⟩) (fun z => ?_) (fun m => ?_) h₀ h0 hα n hn
  · exact m1 _ _ _ _ _ (not_le.1 fun q => (m2 _ _ _ _ _ q h2 h1).not_gt l) h3 h4
  · obtain ⟨ξ, k, -⟩ := big z
    exact ⟨ξ, k, fun μ y y' h1 h2 => m1 _ _ _ _ _ k h1 h2⟩
  · obtain ⟨μ, k1, k2, k3⟩ := big m
    exact ⟨μ, k1, ⟨m, _, k1, k2, rfl⟩, k3⟩

/-- `y + h (x)`, with `h` weakly growing and unbounded, satisfies the hypotheses of `tower` on `p`. -/
theorem add_weak (E : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (hf : Monotone f) (hu : ∀ z, ∃ ξ, f z < f ξ) :
    let P := Jump.Gr E fun x y => y + f x
    (∀ x y z, P x y z → y ≤ z) ∧ (∀ x x' y z z', x ≤ x' → P x y z → P x' y z' → z ≤ z') ∧
      (∀ x x' μ y y', P x μ y → P x' μ y' → y < y' → ∀ μ₂ y₂ y₂', P x μ₂ y₂ → P x' μ₂ y₂' → y₂ < y₂') ∧
      (∀ x x' y z, P x y z → x' < y → ∃ z', P x' y z') ∧ ∀ z, ∃ ξ > z, ∀ μ y y', P z μ y → P ξ μ y' → y < y' := by
  refine ⟨fun x y z k => ?_, fun x x' y z z' l k k' => ?_, fun x x' μ y y' k k' l μ₂ y₂ y₂' k₂ k₂' => ?_,
    fun x x' y z k l => ⟨_, l, k.2.1, rfl⟩, fun z => ?_⟩
  · rw [k.2.2]; exact le_self_add
  · rw [k.2.2, k'.2.2]; exact add_le_add_right (hf l) y
  · rw [k.2.2, k'.2.2] at l
    rw [k₂.2.2, k₂'.2.2]; exact (add_lt_add_iff_left μ₂).2 ((add_lt_add_iff_left μ).1 l)
  · obtain ⟨ξ, k⟩ := hu z
    refine ⟨ξ, not_le.1 fun q => (hf q).not_gt k, fun μ y y' h1 h2 => ?_⟩
    rw [h1.2.2, h2.2.2]; exact (add_lt_add_iff_left μ).2 k

end LogicUnity.CrossRepo.RoadFoothillBase.Tower
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Tower.tower_strict
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Tower.add_weak
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Tower.tower
