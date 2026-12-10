import LogicUnity.TrackA.Targets
import Mathlib.Tactic

/-!
# LogicUnity.TrackA.ProofsLIN

Lemma LIN (LU-A-L2, notes A-R04 §2) in an arbitrary Dougherty–Jech embedding algebra.

* `not_lined_succ` : the relation `Lined` of `Targets.lean` is **empty for `m ≥ 1`** — its
  step clause asks one embedding to send `c` to `t₀` and `t₀` to the previous endpoint,
  which for `m = 1` is `t₀` itself. So `Target_LIN` holds (`target_LIN`) but says nothing.
* `LinedC` : linedness as in A-R04 — the `i`-th embedding has critical point `c`, sends `c`
  to `t_{i-1}` and `t_{i-1}` to `t_i`.
* `lin_nat` : on `ℕ`, `LinedC E c m t₀ tₘ → c + 2 ^ m ≤ tₘ`.
* `lin_crit` : on any well-order, if `c` is a critical point then `[c, tₘ)` contains a
  strictly increasing list of `2 ^ m` critical points.
-/

namespace LogicUnity.TrackA

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- The relation `Lined` of `Targets.lean` has no instance with `m ≥ 1`. -/
theorem not_lined_succ (E : EmbeddingAlgebra α) (c : α) :
    ∀ (m : ℕ) (x y : α), ¬ Lined E c (m + 1) x y
  | 0, x, y => by
    rintro ⟨z, ⟨hcx, rfl⟩, a, _, hac, hax, _⟩
    have h := E.act_strictMono a hcx
    rw [hac, hax] at h
    exact lt_irrefl _ h
  | m + 1, x, y => by
    rintro ⟨z, hz, _⟩
    exact not_lined_succ E c m x z hz

/-- `Target_LIN` as stated holds, vacuously for `m ≥ 1`. -/
theorem target_LIN : Target_LIN := by
  intro E c t₀ tₘ m h
  cases m with
  | zero =>
    obtain ⟨hlt, rfl⟩ := h
    simpa using hlt
  | succ m => exact absurd h (not_lined_succ E c m t₀ tₘ)

/-- Linedness as in A-R04: `c < t₀`, and each further step is made by an embedding with
critical point `c` sending `c` to the current endpoint and the current endpoint to the
next one. -/
def LinedC (E : EmbeddingAlgebra α) (c : α) : ℕ → α → α → Prop
  | 0, x, y => c < x ∧ x = y
  | m + 1, x, y =>
      ∃ z, LinedC E c m x z ∧ ∃ a : E.A, E.crit a = c ∧ E.act a c = z ∧ E.act a z = y

theorem LinedC.lt (E : EmbeddingAlgebra α) {c : α} :
    ∀ {m : ℕ} {x y : α}, LinedC E c m x y → c < y
  | 0, _, _, ⟨h, rfl⟩ => h
  | _ + 1, _, _, ⟨z, hz, a, _, hac, haz⟩ => by
    have hcz := LinedC.lt E hz
    have := E.act_strictMono a hcz
    rw [hac, haz] at this
    exact hcz.trans this

/-- **Lemma LIN** on `ℕ`: an `m`-lined triple spans at least `2 ^ m`. -/
theorem lin_nat (E : EmbeddingAlgebra ℕ) {c : ℕ} :
    ∀ {m : ℕ} {t₀ tₘ : ℕ}, LinedC E c m t₀ tₘ → c + 2 ^ m ≤ tₘ
  | 0, _, _, ⟨h, rfl⟩ => by simpa using h
  | m + 1, t₀, y, ⟨z, hz, a, _, hac, haz⟩ => by
    have ih := lin_nat E hz
    have hcz : c ≤ z := le_trans (Nat.le_add_right _ _) ih
    have hmono := (E.act_strictMono a).add_le_nat (z - c) c
    rw [Nat.sub_add_cancel hcz, hac, haz] at hmono
    rw [pow_succ]
    omega

/-- **Lemma LIN** on any well-order: if `c` is a critical point, an `m`-lined triple has
`2 ^ m` critical points in `[c, tₘ)`. -/
theorem lin_crit (E : EmbeddingAlgebra α) {c : α} (hc : ∃ b : E.A, E.crit b = c) :
    ∀ {m : ℕ} {x y : α}, LinedC E c m x y →
      ∃ l : List α, l.length = 2 ^ m ∧ l.Pairwise (· < ·) ∧
        ∀ v ∈ l, c ≤ v ∧ v < y ∧ ∃ b : E.A, E.crit b = v
  | 0, x, y, h0 => by
    obtain ⟨h, rfl⟩ := h0
    refine ⟨[c], by simp, by simp, ?_⟩
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact ⟨le_refl _, h, hc⟩
  | m + 1, x, y, ⟨z, hz, a, _, hac, haz⟩ => by
    obtain ⟨l, hlen, hpw, hmem⟩ := lin_crit E hc hz
    have hcz := LinedC.lt E hz
    have hzy : z < y := by
      have := E.act_strictMono a hcz
      rwa [hac, haz] at this
    refine ⟨l ++ l.map (E.act a), ?_, ?_, ?_⟩
    · simp [hlen, pow_succ, mul_two]
    · rw [List.pairwise_append]
      refine ⟨hpw, ?_, ?_⟩
      · exact (List.pairwise_map).2 (hpw.imp fun h => E.act_strictMono a h)
      · intro u hu w hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        have h1 := (hmem u hu).2.1
        have h2 : z ≤ E.act a v := by
          rw [← hac]
          exact (E.act_strictMono a).monotone (hmem v hv).1
        exact lt_of_lt_of_le h1 h2
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨h1, h2, h3⟩ := hmem w hw
        exact ⟨h1, h2.trans hzy, h3⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        obtain ⟨h1, h2, b, hb⟩ := hmem v hv
        refine ⟨?_, ?_, a |> fun a => E.app a b, ?_⟩
        · have : z ≤ E.act a v := by
            rw [← hac]; exact (E.act_strictMono a).monotone h1
          exact hcz.le.trans this
        · rw [← haz]; exact E.act_strictMono a h2
        · rw [E.crit_app, hb]

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.not_lined_succ
#print axioms LogicUnity.TrackA.target_LIN
#print axioms LogicUnity.TrackA.lin_nat
#print axioms LogicUnity.TrackA.lin_crit
