import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Left division chains and critical points: which laws bound the length

A toy setting of its own: a set `A` with one operation, an action on a linear order `K` with a
greatest element (`⊤` = "no critical point"), a critical point for each element, and an agreement
relation `agree γ x y` ("`x` and `y` agree below `γ`"). The laws are those that elementary
embeddings of a limit rank satisfy; here they are assumptions, and no embedding is used.
Close to known results: for Laver tables the bound is the classical one, and J. Van Name,
*Generalizations of Laver tables* (arXiv 1812.02761), Proposition 3.19, has the termination for
permutative left distributive systems with finitely many critical points.

* `crit_ne_of_le`: in a chain `a (n+1) = a n * b n` a critical point `κ < ⊤` that is a maximum of
  the stretch from `m` to `n` does not occur at both ends.
* `length_lt`: if the first `L` critical points lie in a finite set `S` without `⊤`, then
  `L < 2 ^ S.card`.
* `exists_periodic_chain`: without left distributivity this fails, in a model with three elements.
* `trivial_or_unbounded`: if below each `κ < ⊤` there are only finitely many critical points,
  then a chain has an element without critical point, or its critical points are unbounded.
-/

namespace LogicUnity.FoothillChain

/-- The laws without left distributivity. `op a b` is the application of `a` to `b`. -/
structure Weak (A K : Type*) [LinearOrder K] [OrderTop K] where
  op : A → A → A
  act : A → K → K
  crit : A → K
  agree : K → A → A → Prop
  lt_act : ∀ a γ, crit a ≤ γ → γ < ⊤ → γ < act a γ
  act_top : ∀ a, act a ⊤ = ⊤
  crit_op : ∀ a b, crit (op a b) = act a (crit b)
  refl : ∀ γ a, agree γ a a
  symm : ∀ γ a b, agree γ a b → agree γ b a
  trans : ∀ γ a b c, agree γ a b → agree γ b c → agree γ a c
  mono : ∀ γ δ a b, γ ≤ δ → agree δ a b → agree γ a b
  op_left : ∀ γ a a' b, agree γ a a' → agree γ (op a b) (op a' b)
  op_right : ∀ γ a b b', agree γ b b' → agree (act a γ) (op a b) (op a b')
  coherent : ∀ γ a b, γ ≤ crit a → agree γ (op a b) b
  agree_crit : ∀ γ a b, agree γ a b → crit a < γ → crit b = crit a

/-- The laws. That `a` fixes the critical points below its own is not listed: it follows
(`Laws.act_lt`). -/
structure Laws (A K : Type*) [LinearOrder K] [OrderTop K] extends Weak A K where
  ld : ∀ a b c, op a (op b c) = op (op a b) (op a c)

namespace Laws

variable {A K : Type*} [LinearOrder K] [OrderTop K] (L : Laws A K)

/-- `a` fixes the critical points below its own. -/
theorem act_lt (a b : A) (h : L.crit b < L.crit a) : L.act a (L.crit b) = L.crit b := by
  rw [← L.crit_op]
  exact L.agree_crit _ _ _ (L.symm _ _ _ (L.coherent _ a b le_rfl)) h

/-- The critical point of `a` is not the image of a critical point under `a`. -/
theorem act_ne_crit (a b : A) (h : L.crit a < ⊤) : L.act a (L.crit b) ≠ L.crit a := by
  rcases lt_or_ge (L.crit b) (L.crit a) with hl | hl
  · rw [L.act_lt a b hl]; exact hl.ne
  · rcases eq_or_lt_of_le (le_top : L.crit b ≤ ⊤) with ht | ht
    · rw [ht, L.act_top]; exact h.ne'
    · exact (lt_of_le_of_lt hl (L.lt_act a _ hl ht)).ne'

/-- Later members of a chain agree with a multiple of the first, beyond its critical point. -/
theorem agree_multiple (a b : ℕ → A) (hab : ∀ n, a (n + 1) = L.op (a n) (b n)) (m : ℕ)
    (ht : L.crit (a m) < ⊤) (i : ℕ)
    (hle : ∀ j, j ≤ i → L.crit (a (m + j)) ≤ L.crit (a m)) :
    ∃ δ, L.crit (a m) < δ ∧ ∃ B, L.agree δ (a (m + i + 1)) (L.op (a m) B) := by
  induction i with
  | zero =>
    refine ⟨⊤, ht, b m, ?_⟩
    rw [Nat.add_zero, hab]
    exact L.refl _ _
  | succ i ih =>
    obtain ⟨δ, hδ, B, hB⟩ := ih fun j hj => hle j (by omega)
    have hc : L.crit (a (m + i + 1)) ≤ L.crit (a m) := hle (i + 1) le_rfl
    refine ⟨min δ (L.act (a (m + i + 1)) (L.crit (a m))),
      lt_min hδ (L.lt_act _ _ hc ht), L.op B (b (m + i + 1)), ?_⟩
    have h1 := L.op_right _ (a (m + i + 1)) _ _
      (L.symm _ _ _ (L.coherent _ (a m) (b (m + i + 1)) le_rfl))
    have h2 := L.op_left _ _ _ (L.op (a m) (b (m + i + 1))) hB
    rw [L.ld]
    have h3 := L.trans _ _ _ _ (L.mono _ _ _ _ (min_le_right δ _) h1)
      (L.mono _ _ _ _ (min_le_left _ _) h2)
    rw [← hab] at h3
    exact h3

/-- A maximum of a stretch of critical points does not occur at both ends. -/
theorem crit_ne_of_le (a b : ℕ → A) (hab : ∀ n, a (n + 1) = L.op (a n) (b n)) {m n : ℕ}
    (hmn : m < n) (ht : L.crit (a m) < ⊤)
    (hle : ∀ j, m ≤ j → j < n → L.crit (a j) ≤ L.crit (a m)) :
    L.crit (a n) ≠ L.crit (a m) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = m + i + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨δ, hδ, B, hB⟩ := L.agree_multiple a b hab m ht i
    fun j hj => hle (m + j) (by omega) (by omega)
  intro h
  have := L.agree_crit _ _ _ hB (h ▸ hδ)
  rw [L.crit_op, h] at this
  exact L.act_ne_crit _ _ ht this

/-- A stretch of `l` members with critical points in the finite set `S`, `⊤ ∉ S`, has
`l < 2 ^ S.card`. -/
theorem length_lt (a b : ℕ → A) (hab : ∀ n, a (n + 1) = L.op (a n) (b n)) (S : Finset K)
    (hS : ⊤ ∉ S) (m l : ℕ) (h : ∀ j, j < l → L.crit (a (m + j)) ∈ S) : l < 2 ^ S.card := by
  classical
  induction hk : S.card generalizing S m l with
  | zero =>
    rw [Finset.card_eq_zero] at hk
    subst hk
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp
    · exact absurd (h 0 h0) (by simp)
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set κ := S.max' hne with hκ
    have hκS : κ ∈ S := S.max'_mem hne
    have hcard : (S.erase κ).card = k := by rw [Finset.card_erase_of_mem hκS]; omega
    have htop : ⊤ ∉ S.erase κ := fun hh => hS (Finset.mem_of_mem_erase hh)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hex : ∃ p, p < l ∧ L.crit (a (m + p)) = κ
    · obtain ⟨p, hp, hpκ⟩ := hex
      have hother : ∀ q, q < l → q ≠ p → L.crit (a (m + q)) ≠ κ := by
        have key : ∀ q r, q < r → r < l → L.crit (a (m + q)) = κ →
            L.crit (a (m + r)) ≠ κ := by
          intro q r hqr hr hq
          have := L.crit_ne_of_le a b hab (m := m + q) (n := m + r) (by omega)
            (by rw [hq]; exact lt_of_le_of_ne le_top fun hh => hS (hh ▸ hκS))
            (by
              intro j hj hj'
              obtain ⟨t, rfl⟩ : ∃ t, j = m + t := ⟨j - m, by omega⟩
              rw [hq]
              exact S.le_max' _ (h t (by omega)))
          rwa [hq] at this
        intro q hq hqp hqκ
        rcases lt_or_gt_of_ne hqp with hlt | hlt
        · exact key q p hlt hp hqκ hpκ
        · exact key p q hlt hq hpκ hqκ
      have h1 := ih (S.erase κ) htop m p
        (fun j hj => Finset.mem_erase.mpr ⟨hother j (by omega) (by omega), h j (by omega)⟩) hcard
      have h2 := ih (S.erase κ) htop (m + p + 1) (l - p - 1)
        (fun j hj => by
          have e : m + p + 1 + j = m + (p + 1 + j) := by omega
          rw [e]
          exact Finset.mem_erase.mpr ⟨hother _ (by omega) (by omega), h _ (by omega)⟩) hcard
      omega
    · push Not at hex
      have h1 := ih (S.erase κ) htop m l
        (fun j hj => Finset.mem_erase.mpr ⟨hex j hj, h j hj⟩) hcard
      omega

/-- Finitely many critical points below each bound: a chain becomes trivial or is unbounded. -/
theorem trivial_or_unbounded (a b : ℕ → A) (hab : ∀ n, a (n + 1) = L.op (a n) (b n))
    (hfin : ∀ κ : K, κ < ⊤ → {γ | γ ≤ κ ∧ ∃ x, L.crit x = γ}.Finite) :
    (∃ n, L.crit (a n) = ⊤) ∨ ∀ κ, κ < ⊤ → ∃ n, κ < L.crit (a n) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, κ, hκ, hb⟩ := hcon
  have := L.length_lt a b hab (hfin κ hκ).toFinset
    (by simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact fun hh => absurd hh.1 (not_le.mpr hκ))
    0 (2 ^ (hfin κ hκ).toFinset.card)
    (by
      intro j _
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨hb _, _, rfl⟩)
  exact lt_irrefl _ this

end Laws

/-! ### Left distributivity cannot be left out -/

/-- Three elements, critical points `0 < 1 < 2 = ⊤`; `op` and `act` have the same table. -/
def tbl : Fin 3 → Fin 3 → Fin 3 := ![![1, 2, 2], ![0, 2, 2], ![0, 1, 2]]

/-- All laws except left distributivity. -/
def threeModel : Weak (Fin 3) (Fin 3) where
  op := tbl
  act := tbl
  crit := id
  agree γ x y := x = y ∨ γ = 0 ∨ (γ = 1 ∧ x ≠ 0 ∧ y ≠ 0)
  lt_act := by decide
  act_top := by decide
  crit_op := by decide
  refl := by decide
  symm := by decide
  trans := by decide
  mono := by decide
  op_left := by decide
  op_right := by decide
  coherent := by decide
  agree_crit := by decide

/-- In this model the chain `0, 1, 0, 1, …` goes on for ever below `⊤`. -/
theorem exists_periodic_chain :
    ∃ a b : ℕ → Fin 3, (∀ n, a (n + 1) = threeModel.op (a n) (b n)) ∧
      ∀ n, threeModel.crit (a n) < ⊤ := by
  refine ⟨fun n => if n % 2 = 0 then 0 else 1, fun _ => 0, fun n => ?_, fun n => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      simp only [h, h']; decide
    · have h' : (n + 1) % 2 = 0 := by omega
      simp only [h, h']; decide
  · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h] <;> decide

end LogicUnity.FoothillChain
