import EnxNum

/-!
# Patterns with marks for the next exponent, and their least copies

A pattern is a pattern of `mrp` with a list of marked steps. `CopyN`: copies of the pattern whose points are closed (`ClN`); a step from x to z is marked iff z is `Fst x y z` for some y.
`copyN_iff`: the copies by exponents. `nv`: the numbers of the least exponents ω·a + b. `copyN_least`: **the least copy**. `embN_iff`: **recovery.**
-/

namespace LogicUnity.CrossRepo.MainBenchEnx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainBenchCfx (Fst)
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-- Pattern with marked steps. -/
abbrev Dn := Dat × List ℕ

/-- The number of the exponent of step s. -/
noncomputable def rk (D : Dn) (s : ℕ) : ℕ := (rankOf D.1).getD s 0

/-- **Patterns**: exponents are first seen in increasing order; steps with the same exponent have the same mark. -/
def GoodN (D : Dn) : Prop := Good D.1 ∧ 0 < D.1.1 ∧ (∀ s < D.1.1 - 1, ∃ r < D.1.1 - 1, r ≤ s ∧ rk D r = rk D s ∧ ∀ q < r, rk D q < rk D r) ∧
  ∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, rk D s = rk D t → s ∈ D.2 → t ∈ D.2

/-- **Copies.** -/
def CopyN (D : Dn) (x : Fin D.1.1 → Iio α) : Prop := Copy D.1 x ∧ ClN (Set.range x) ∧
  ∀ s (h : s + 1 < D.1.1), s ∈ D.2 ↔ ∃ y, Fst (x ⟨s, by omega⟩) y (x ⟨s+1, h⟩)

/-- The copies by exponents. -/
def Exps (D : Dn) (x : Fin D.1.1 → Iio α) (ε : ℕ → Ordinal.{u}) : Prop := Steps x ε ∧ (∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, (ε s ≤ ε t ↔ rk D s ≤ rk D t)) ∧
  (∀ s < D.1.1 - 1, (s ∈ D.2 ↔ Mk (ε s))) ∧ ∀ s < D.1.1 - 1, ∀ δ, ε s = δ + 1 → ∃ t < D.1.1 - 1, ε t = δ

theorem copyN_iff {D : Dn} (g : GoodN D) (x : Fin D.1.1 → Iio α) : CopyN D x ↔ (x ⟨0, g.2.1⟩ : Ordinal.{u}) = 0 ∧ ∃ ε, Exps D x ε := by
  have K (ε : ℕ → Ordinal.{u}) : (∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, (ε s ≤ ε t ↔ Stp D.1 s t)) ↔ ∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, (ε s ≤ ε t ↔ rk D s ≤ rk D t) :=
    forall₂_congr fun s hs => forall₂_congr fun t ht => by rw [← (rankOf_spec g.1).2.1 s hs t ht]; rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨ε, H, k⟩ := (copy_iff g.1 x).mp h1
    obtain ⟨z, ε', H', -, dn⟩ := (clN_tuple h1.1 g.2.1).mp h2
    have e (s : ℕ) (hs : s < D.1.1 - 1) : ε' s = ε s := by
      have := H s (by omega)
      rw [H' s (by omega), add_right_inj] at this
      exact (opow_right_inj one_lt_omega0).mp this
    refine ⟨z, ε, H, (K ε).mp k, fun s hs => (h3 s (by omega)).trans (mark_iff (H s (by omega))), fun s hs δ q => ?_⟩
    obtain ⟨t, ht, q'⟩ := dn s hs δ (by rw [e s hs, q])
    exact ⟨t, ht, by rw [← e t ht, q']⟩
  · rintro ⟨z, ε, H, k, m, dn⟩
    refine ⟨(copy_iff g.1 x).mpr ⟨ε, H, (K ε).mpr k⟩, (clN_tuple H.mono g.2.1).mpr ⟨z, ε, H, fun s hs => ?_, dn⟩, fun s h => (m s (by omega)).trans (mark_iff (H s h)).symm⟩
    obtain ⟨r, hr, rs, e, q⟩ := g.2.2.1 s hs
    exact ⟨r, rs, le_antisymm ((k r hr s hs).mpr e.le) ((k s hs r hr).mpr e.ge), fun q' hq => lt_of_not_ge fun c => absurd ((k r hr q' (by omega)).mp c) (not_le.mpr (q q' hq))⟩

/-! ### The least exponents -/

/-- The exponent with number k is marked. -/
def Mkd (D : Dn) (k : ℕ) : Prop := ∃ s < D.1.1 - 1, rk D s = k ∧ s ∈ D.2

open Classical in
/-- The least exponents ω·a + b, as pairs: a mark goes to the next number, no mark to the next limit. -/
noncomputable def nv (D : Dn) : ℕ → ℕ × ℕ
  | 0 => if Mkd D 0 then (0, 0) else (1, 0)
  | k+1 => if Mkd D (k+1) then ((nv D k).1, (nv D k).2 + 1) else ((nv D k).1 + 1, 0)

theorem nv_step (D : Dn) (k : ℕ) : ov.{u} (nv D k) < ov (nv D (k+1)) := by
  refine (right_ov _ _ trivial trivial).mp ?_
  simp only [nlp, nv, decide_eq_true_eq]
  split_ifs <;> simp

theorem nv_mono (D : Dn) : StrictMono fun k => ov.{u} (nv D k) := strictMono_nat_of_lt_succ (nv_step D)

theorem ov_lim (a : ℕ) : ¬ Mk (ov.{u} (a+1, 0)) := by
  have : ov.{u} (a+1, 0) = ω * a + ω := by simp [ov, mul_add]
  rw [this]; exact lim_add _

theorem nv_mk (D : Dn) (k : ℕ) : Mk (ov.{u} (nv D k)) ↔ Mkd D k := by
  cases k with
  | zero =>
    rw [nv]; split_ifs with h
    · exact iff_of_true (.inl (by simp [ov])) h
    · exact iff_of_false (ov_lim 0) h
  | succ k =>
    rw [nv]; split_ifs with h
    · exact iff_of_true (.inr ⟨ov (nv D k), by simp [ov, add_assoc]⟩) h
    · exact iff_of_false (ov_lim _) h

theorem nv_succ {D : Dn} {k : ℕ} (h : Mkd D (k+1)) : ov.{u} (nv D (k+1)) = ov (nv D k) + 1 := by rw [nv, if_pos h]; simp [ov, add_assoc]

theorem mkd_iff {D : Dn} (g : GoodN D) {s : ℕ} (hs : s < D.1.1 - 1) : Mkd D (rk D s) ↔ s ∈ D.2 :=
  ⟨fun ⟨t, ht, e, m⟩ => g.2.2.2 t ht s hs e m, fun m => ⟨s, hs, rfl, m⟩⟩

/-- Each number of an exponent has all smaller numbers below it. -/
theorem rk_pred {D : Dn} (g : GoodN D) {s k : ℕ} (hs : s < D.1.1 - 1) (e : rk D s = k + 1) : ∃ t < D.1.1 - 1, rk D t = k := by
  rcases (rankOf_spec g.1).2.2 s hs with z | ⟨t, ht, q⟩
  · unfold rk at e; omega
  · exact ⟨t, ht, by unfold rk at e ⊢; omega⟩

/-- **They are the least exponents.** -/
theorem nv_le {D : Dn} (g : GoodN D) {x : Fin D.1.1 → Iio α} {ε : ℕ → Ordinal.{u}} (h : Exps D x ε) : ∀ k, ∀ s < D.1.1 - 1, rk D s = k → ov.{u} (nv D k) ≤ ε s := by
  obtain ⟨-, K, M, -⟩ := h
  intro k
  induction k with
  | zero =>
    intro s hs e
    have m := mkd_iff g hs
    rw [e] at m
    rw [nv]; split_ifs with c
    · simp [ov]
    · have := lim_step (pos_iff_ne_zero.mpr fun z => c (m.mpr ((M s hs).mpr (.inl z)))) (fun q => c (m.mpr ((M s hs).mpr q)))
      rw [zero_add] at this
      simpa [ov] using this
  | succ k ih =>
    intro s hs e
    obtain ⟨t, ht, q⟩ := rk_pred g hs e
    have l : ε t < ε s := by rw [← not_le, K s hs t ht]; omega
    have b := ih t ht q
    have m := mkd_iff g hs
    rw [e] at m
    by_cases c : Mkd D (k+1)
    · rw [nv_succ c, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (b.trans_lt l)
    · have := lim_step l (fun q => c (m.mpr ((M s hs).mpr q)))
      have e' : ov.{u} (nv D (k+1)) = ω * (nv D k).1 + ω := by rw [nv, if_neg c]; simp [ov, mul_add]
      rw [e']
      exact (add_le_add_left (le_self_add.trans b) _).trans this

/-! ### The least copy -/

/-- The exponents of the least copy. -/
noncomputable def expN (D : Dn) : List (ℕ × ℕ) := (rankOf D.1).map (nv D)

theorem expN_length {D : Dn} (g : GoodN D) : (expN D).length = D.1.1 - 1 := by rw [expN, List.length_map]; exact (rankOf_spec g.1).1

/-- The places of the least copy. -/
noncomputable def pn (D : Dn) (i : ℕ) : Ordinal.{u} := sm ov ((expN D).take i)

theorem pn_low (D : Dn) (i : ℕ) : pn.{u} D i < Wn := smp_low _

theorem pn_succ {D : Dn} (g : GoodN D) {i : ℕ} (hi : i + 1 < D.1.1) : pn.{u} D (i+1) = pn D i + ω ^ ov (nv D (rk D i)) := by
  have l : i < (rankOf D.1).length := by rw [(rankOf_spec g.1).1]; omega
  have l' : i < (expN D).length := by rw [expN_length g]; omega
  rw [pn, pn, List.take_add_one, List.getElem?_eq_getElem l', Option.toList_some, smp_app]
  simp only [sm, add_zero]
  congr 3
  simp only [expN, List.getElem_map, rk, List.getD_eq_getElem _ _ l]

/-- The least places are a copy where they have room. -/
theorem expN_copy {D : Dn} (g : GoodN D) (b : ∀ i : Fin D.1.1, pn.{u} D i < α) : CopyN D fun i : Fin D.1.1 => (⟨pn D i, b i⟩ : Iio α) := by
  refine (copyN_iff g _).mpr ⟨rfl, fun s => ov (nv D (rk D s)), fun i hi => pn_succ g hi, fun s _ t _ => (nv_mono D).le_iff_le, fun s hs => ?_, fun s hs δ q => ?_⟩
  · rw [nv_mk, mkd_iff g hs]
  · have m := (nv_mk.{u} D (rk D s)).mp (.inr ⟨δ, q⟩)
    beta_reduce at q ⊢
    cases e : rk D s with
    | zero =>
      rw [e] at q m
      rw [nv, if_pos m] at q
      exact absurd (q.symm.trans (by simp [ov])) (lt_of_lt_of_le one_pos (le_add_self : (1 : Ordinal.{u}) ≤ δ + 1)).ne'
    | succ k =>
      rw [e] at q m
      obtain ⟨t, ht, r⟩ := rk_pred g hs e
      exact ⟨t, ht, by rw [nv_succ m] at q; rw [r]; exact sinj q⟩

/-- **The least copy.** -/
theorem copyN_least {D : Dn} (g : GoodN D) {x : Fin D.1.1 → Iio α} (h : CopyN D x) :
    ∃ b : ∀ i : Fin D.1.1, pn D i < α, CopyN D (fun i : Fin D.1.1 => (⟨pn D i, b i⟩ : Iio α)) ∧ ∀ i : Fin D.1.1, (⟨pn D i, b i⟩ : Iio α) ≤ x i := by
  obtain ⟨-, ε, E⟩ := (copyN_iff g x).mp h
  have le : ∀ i (hi : i < D.1.1), pn.{u} D i ≤ x ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact zero_le
    | succ i ih =>
      intro hi
      rw [pn_succ g hi, E.1 i hi]
      exact add_le_add (ih (by omega)) ((opow_le_opow_iff_right one_lt_omega0).mpr (nv_le g E _ i (by omega) rfl))
  have b : ∀ i : Fin D.1.1, pn.{u} D i < α := fun i => (le i i.2).trans_lt (x i).2
  exact ⟨b, expN_copy g b, fun i => le i i.2⟩

theorem occursN_iff {D : Dn} (g : GoodN D) : (∃ x : Fin D.1.1 → Iio α, CopyN D x) ↔ ∀ i < D.1.1, pn.{u} D i < α := by
  constructor
  · rintro ⟨x, h⟩ i hi
    obtain ⟨b, -⟩ := copyN_least g h; exact b ⟨i, hi⟩
  · exact fun b => ⟨_, expN_copy g fun i => b i i.2⟩

/-! ### Every finite closed set is a copy -/

open Classical in
/-- The facts of a tuple. -/
noncomputable def diagN {n : ℕ} (x : Fin n → Iio α) : Dn :=
  (diag x, (List.range n).filter fun s => decide (∃ h : s + 1 < n, ∃ y, Fst (x ⟨s, by omega⟩) y (x ⟨s+1, h⟩)))

theorem diagN_copy {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (n0 : 0 < n) (c : ClN (Set.range x)) : GoodN (diagN x) ∧ CopyN (diagN x) x := by
  classical
  obtain ⟨g, h⟩ := diag_copy hx c.2.1
  have mem (s : ℕ) (hs : s + 1 < n) : s ∈ (diagN x).2 ↔ ∃ y, Fst (x ⟨s, by omega⟩) y (x ⟨s+1, hs⟩) := by
    simp only [diagN, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, k⟩ => k, fun k => ⟨by omega, hs, k⟩⟩
  obtain ⟨z, ε, H, an, dn⟩ := (clN_tuple hx n0).mp c
  have K : ∀ s < n - 1, ∀ t < n - 1, (ε s ≤ ε t ↔ rk (diagN x) s ≤ rk (diagN x) t) := by
    obtain ⟨ε', H', k⟩ := (copy_iff g x).mp h
    have e (s : ℕ) (hs : s < n - 1) : ε s = ε' s := by
      have := H s (by omega)
      have := (H' s (show s + 1 < n by omega)).symm.trans this
      exact ((opow_right_inj one_lt_omega0).mp (add_left_cancel this)).symm
    intro s hs t ht
    rw [e s hs, e t ht, k s hs t ht, ← (rankOf_spec g).2.1 s hs t ht]; rfl
  refine ⟨⟨g, n0, fun s hs => ?_, fun s hs t ht e m => ?_⟩, h, c, fun s hs => mem s hs⟩
  · obtain ⟨r, rs, e, q⟩ := an s hs
    have hs : s < n - 1 := hs
    exact ⟨r, show r < n - 1 by omega, rs, le_antisymm ((K r (by omega) s hs).mp e.le) ((K s hs r (by omega)).mp e.ge), fun q' hq => lt_of_not_ge fun c =>
      absurd ((K r (by omega) q' (by omega)).mpr c) (not_le.mpr (q q' hq))⟩
  · have hs : s < n - 1 := hs
    have ht : t < n - 1 := ht
    have e' : ε s = ε t := le_antisymm ((K s hs t ht).mpr e.le) ((K t ht s hs).mpr e.ge)
    rw [mem s (by omega), mark_iff (H s (by omega))] at m
    rw [mem t (by omega), mark_iff (H t (by omega)), ← e']; exact m

/-- Every finite set lies in a copy. -/
theorem exists_copyN {F : Set (Iio α)} (h : F.Finite) (a : 0 < α) : ∃ (D : Dn) (c : Fin D.1.1 → Iio α), GoodN D ∧ CopyN D c ∧ F ⊆ Set.range c ∧
    ∀ S', ClN S' → F ⊆ S' → Set.range c ⊆ S' := by
  obtain ⟨S, hS, cS, FS, m⟩ := clN_hull F h
  obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
  have n0 : 0 < n := by
    obtain ⟨i, -⟩ := cS.1 ⟨0, a⟩ (low_iff.mpr rfl)
    exact lt_of_le_of_lt (Nat.zero_le _) i.2
  exact ⟨diagN x, x, (diagN_copy hx n0 cS).1, (diagN_copy hx n0 cS).2, FS, m⟩

/-! ### Recovery -/

theorem embN_copy {g : Iio α → Iio β} (hg : EmbN g) {D : Dn} (G : GoodN D) {c : Fin D.1.1 → Iio α} (hc : CopyN D c) : CopyN D (g ∘ c) := by
  obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ := hg
  obtain ⟨z, ε, H, K, M, dn⟩ := (copyN_iff G c).mp hc
  have dom (s : ℕ) (hs : s < D.1.1 - 1) : ω ^ ε s < α := step_small (H s (by omega) ▸ (c _).2)
  have one (s : ℕ) (hs : s < D.1.1 - 1) : 1 < α := (Order.one_le_iff_pos.mpr (pw_pos (ε s))).trans_lt (dom s hs)
  have suc {δ : Ordinal.{u}} {s : ℕ} (hs : s < D.1.1 - 1) (e : ε s = δ + 1) : h (ε s) = h δ + 1 := by rw [e]; exact h5 δ (e ▸ dom s hs)
  refine (copyN_iff G _).mpr ⟨h3 _ z, fun s => h (ε s), fun i hi => ?_, fun s hs t ht => ?_, fun s hs => ?_, fun s hs δ q => ?_⟩
  · have := h2 (c ⟨i, by omega⟩) (ε i) (H i hi ▸ (c _).2)
    rw [Function.comp, Function.comp, ← this]
    exact congrArg (fun z => (g z : Ordinal.{u})) (Subtype.ext (H i hi))
  · exact (h1.le_iff_le (dom s hs) (dom t ht)).trans (K s hs t ht)
  · refine (M s hs).trans ⟨?_, h6 _ (dom s hs)⟩
    rintro (e | ⟨δ, e⟩)
    · exact .inl (by beta_reduce; rw [e]; exact h4 (one s hs))
    · exact .inr ⟨h δ, suc hs e⟩
  · rcases h6 _ (dom s hs) (.inr ⟨δ, q⟩) with e | ⟨δ', e⟩
    · have q : h (ε s) = δ + 1 := q
      rw [e, h4 (one s hs)] at q
      exact absurd q (lt_of_lt_of_le one_pos (le_add_self : (1 : Ordinal.{u}) ≤ δ + 1)).ne
    · obtain ⟨t, ht, e'⟩ := dn s hs δ' e
      exact ⟨t, ht, by have := (suc hs e).symm.trans q; beta_reduce; rw [e']; exact sinj this⟩

/-- **Recovery**: the maps that take copies to copies are the embeddings. -/
theorem embN_iff (g : Iio α → Iio β) : EmbN g ↔ ∀ D, GoodN D → ∀ c : Fin D.1.1 → Iio α, CopyN D c → CopyN D (g ∘ c) := by
  refine ⟨fun hg D G c hc => embN_copy hg G hc, fun H => ?_⟩
  by_cases a : 0 < α
  swap
  · have no (z : Iio α) : False := a (lt_of_le_of_lt zero_le z.2)
    have no' {o : Ordinal.{u}} (h : o < α) : False := a (lt_of_le_of_lt zero_le h)
    exact ⟨id, fun _ h => (no' h).elim, fun x => (no x).elim, fun o => (no o).elim, fun h => (no' h).elim, fun _ h => (no' h).elim, fun _ h => (no' h).elim⟩
  have S : Scales g := (scales_iff g).mpr fun D G c hc => by
    obtain ⟨E, y, hE, hy, sub, -⟩ := exists_copyN (Set.finite_range c) a
    choose s hs using fun i => sub ⟨i, rfl⟩
    have e : c = y ∘ s := funext fun i => (hs i).symm
    have := copy_same hy.1 (H E hE y hy).1 s (e ▸ hc)
    rw [e]; exact this
  obtain ⟨h, h1, h2⟩ := S
  -- each exponent is the exponent of a step of a copy
  have get (c : Ordinal.{u}) (hc : ω ^ c < α) : ∃ (D : Dn) (y : Fin D.1.1 → Iio α) (G : GoodN D) (ε : ℕ → Ordinal.{u}) (r : ℕ), r < D.1.1 - 1 ∧ ε r = c ∧ Exps D y ε ∧
      (∃ ε', Exps D (g ∘ y) ε' ∧ ∀ s < D.1.1 - 1, ε' s = h (ε s)) ∧ (g (y ⟨0, G.2.1⟩) : Ordinal.{u}) = 0 ∧ ∀ s < D.1.1 - 1, ω ^ ε s < α := by
    obtain ⟨D, y, G, hy, sub, -⟩ := exists_copyN (Set.toFinite ({⟨ω ^ c, hc⟩} : Set (Iio α))) a
    obtain ⟨⟨j, hj⟩, ej⟩ := sub rfl
    obtain ⟨z, ε, E⟩ := (copyN_iff G y).mp hy
    obtain ⟨z', ε', E'⟩ := (copyN_iff G _).mp (H D G y hy)
    obtain ⟨r, rfl, er, -⟩ := st_find E.1 (fun _ => z) hj (congrArg Subtype.val ej)
    have dom (s : ℕ) (hs : s < D.1.1 - 1) : (y ⟨s, by omega⟩ : Ordinal.{u}) + ω ^ ε s < α := E.1 s (by omega) ▸ (y _).2
    have same (s : ℕ) (hs : s < D.1.1 - 1) : ε' s = h (ε s) := by
      have q1 := E'.1 s (by omega)
      have q2 := h2 _ (ε s) (dom s hs)
      have q3 : y ⟨s+1, by omega⟩ = ⟨y ⟨s, by omega⟩ + ω ^ ε s, dom s hs⟩ := Subtype.ext (E.1 s (by omega))
      rw [Function.comp, Function.comp, q3, q2, add_right_inj] at q1
      exact ((opow_right_inj one_lt_omega0).mp q1).symm
    exact ⟨D, y, G, ε, r, by omega, er, E, ⟨ε', E', same⟩, z', fun s hs => step_small (dom s hs)⟩
  refine ⟨h, h1, h2, fun o ho => ?_, fun one => ?_, fun ε hε => ?_, fun ε hε m => ?_⟩
  · obtain ⟨D, y, G, hy, sub, -⟩ := exists_copyN (Set.toFinite ({o} : Set (Iio α))) a
    have z := ((copyN_iff G y).mp hy).1
    have z' := ((copyN_iff G _).mp (H D G y hy)).1
    have : y ⟨0, G.2.1⟩ = o := Subtype.ext (z.trans ho.symm)
    rw [Function.comp, this] at z'; exact z'
  · obtain ⟨D, y, G, ε, r, hr, er, E, ⟨ε₁, E', sa⟩, -, dom⟩ := get 0 (by rw [opow_zero]; exact one)
    have m := (E'.2.2.1 r hr).mp ((E.2.2.1 r hr).mpr (.inl er))
    rw [sa r hr, er] at m
    rcases m with m | ⟨δ, m⟩
    · exact m
    · obtain ⟨t, ht, q⟩ := E'.2.2.2 r hr δ (by rw [sa r hr, er, m])
      rw [sa t ht] at q
      have l : h (ε t) < h 0 := by rw [q, m]; exact lt_add_of_pos_right _ one_pos
      exact absurd ((h1.lt_iff_lt (dom t ht) (show (0 : Ordinal.{u}) ∈ {ε | ω ^ ε < α} by simpa using one)).mp l) (not_lt.mpr zero_le)
  · obtain ⟨D, y, G, ε', r, hr, er, E, ⟨ε₁, E', sa⟩, -, dom⟩ := get (ε + 1) hε
    have lt : ε < ε + 1 := lt_add_of_pos_right _ one_pos
    have hε' : ω ^ ε < α := ((opow_lt_opow_iff_right one_lt_omega0).mpr lt).trans hε
    have l := h1 hε' hε lt
    have m := (E'.2.2.1 r hr).mp ((E.2.2.1 r hr).mpr (.inr ⟨ε, er⟩))
    rw [sa r hr, er] at m
    rcases m with m | ⟨δ, m⟩
    · rw [m] at l; exact absurd l (not_lt.mpr zero_le)
    · obtain ⟨t, ht, q⟩ := E'.2.2.2 r hr δ (by rw [sa r hr, er, m])
      rw [sa t ht] at q
      have a1 : h (ε' t) < h (ε + 1) := by rw [q, m]; exact lt_add_of_pos_right _ one_pos
      have a1 := (h1.lt_iff_lt (dom t ht) hε).mp a1
      rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at a1
      have a2 : h ε ≤ h (ε' t) := by rw [q]; rw [m, ← Order.succ_eq_add_one, Order.lt_succ_iff] at l; exact l
      have a2 := (h1.le_iff_le hε' (dom t ht)).mp a2
      rw [m, ← q, le_antisymm a1 a2]
  · obtain ⟨D, y, G, ε', r, hr, er, E, ⟨ε₁, E', sa⟩, -, dom⟩ := get ε hε
    have := (E.2.2.1 r hr).mp ((E'.2.2.1 r hr).mpr (by rw [sa r hr, er]; exact m))
    rwa [er] at this

#print axioms copyN_least
#print axioms embN_iff

end LogicUnity.CrossRepo.MainBenchEnx
