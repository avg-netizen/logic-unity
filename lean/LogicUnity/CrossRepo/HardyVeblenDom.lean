import LogicUnity.CrossRepo.HardyVeblenSys

/-! # Hardy visibility to `φ(ω, 0)`, part V2: domination by the term rule, and the theorems

* `forest_form` — every limit-forest operator is `Hier g E` with `g` a *good* operator of some
  level `j`: `g = D j` on every `t` with `θ < ω^t`, and every value of `g` is past `θ`.
* Closed forms at a unit: with `y = g a` and `S j y = φ(j+1, σ)`,
  `Hier g 1 a = φ(j+1, σ)` and `Hier g (1 + e) a = φ(j+1, σ + ω^e)` (`e ≠ 0`).
* `dom_veblen` — `(t3 x)[m] ≤ t3 (E3 m x)` for every limit term below `φ(ω, 0)`, `m ≥ 2`.
* `hardy_visibility_phiOmega` — `H_(t3 x)(m) ≤ f(pat3 x, m)` for every whole-pattern `x` with
  `t3 x < φ(ω, 0)` and `m ≥ 2`.
* `hardy_F_of_rank_phiOmega` — under total Laver F, every `α < φ(ω, 0)` is the rank of a valid
  tape `P` with `2^(H_α(m)) ≤ F(m + |P|)` for all `m ≥ 2`.
* `dom_fails_at_one` (in `HardyVeblenCheck.lean`) — at `m = 1` domination fails for this
  system (`ε_(ω^ω)`).
-/

namespace LogicUnity.CrossRepo.HardyVisibility.Veblen

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.U3

noncomputable section

/-! ### Hierarchies: index bound and agreement above a threshold -/

theorem Hier_ge_index {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x) :
    ∀ c x, c ≤ Hier g c x := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => intro x; exact zero_le
  | add_one c ih =>
    intro x
    have h1 := Hier_iter_lt hg c x 1
    simp only [Function.iterate_one] at h1
    exact Order.add_one_le_of_lt (lt_of_le_of_lt (ih x) h1)
  | limit c hl ih =>
    intro x
    apply le_of_forall_lt
    intro μ hμ
    have h1 : μ + 1 < c := hl.add_one_lt hμ
    exact lt_of_lt_of_le ((lt_add_one μ).trans_le (ih _ h1 x)) (Hier_idx_mono hg x h1.le)

theorem Hier_congr_above {g h : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x) {θ : Ordinal.{0}}
    (heq : ∀ t, θ < ω ^ t → g t = h t) : ∀ c y, θ < ω ^ y → Hier g c y = Hier h c y := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => intro y hy; rw [Hier_zero, Hier_zero]; exact heq y hy
  | add_one c ih =>
    intro y hy
    rw [Hier_add_one, Hier_add_one]
    have key : ∀ n : ℕ, (Hier g c)^[n] y = (Hier h c)^[n] y ∧ y ≤ (Hier g c)^[n] y := by
      intro n
      induction n with
      | zero => exact ⟨rfl, le_rfl⟩
      | succ n ihn =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn.1]
        have hz : θ < ω ^ ((Hier g c)^[n] y) :=
          lt_of_lt_of_le hy (opow_le_opow_right omega0_pos ihn.2)
        exact ⟨ih _ hz, ihn.2.trans (lt_Hier hg c _).le⟩
    exact iSup_congr fun n => (key n).1
  | limit c hl ih =>
    intro y hy
    rw [Hier_limit g hl, Hier_limit h hl]
    exact iSup_congr fun μ => ih μ.1 μ.2 y hy

/-! ### Forest operators -/

/-- A good operator of level `j`: equal to `D j` above a threshold its values always pass. -/
def GoodOp (j : ℕ) (g : Ordinal.{0} → Ordinal.{0}) : Prop :=
  (∀ x, x < g x) ∧ ∃ θ : Ordinal.{0}, (∀ t, θ < ω ^ t → g t = D j t) ∧ ∀ t, θ < ω ^ g t

/-- **Every limit-forest operator is a hierarchy over a good operator.** -/
theorem forest_form : ∀ l : U3, OkF l →
    ∃ (j : ℕ) (g : Ordinal.{0} → Ordinal.{0}) (E : Ordinal.{0}), GoodOp j g ∧ op3 l = Hier g E
  | .nil, _ => ⟨0, D 0, 0, ⟨lt_D 0, 0, fun _ _ => rfl, fun _ => opow_pos _ omega0_pos⟩,
      by rw [Hier_zero]; rfl⟩
  | .child l k, h => by
    cases h with
    | root hl hk =>
      obtain ⟨j, g, E, hg, hop⟩ := forest_form l hl
      refine ⟨j, g, E + ω ^ t3 k, hg, ?_⟩
      funext x
      show Hier (op3 l) (ω ^ t3 k) x = _
      rw [hop, Hier_add hg.1]
  | .unit _ _, h => by cases h
  | .tr l, h => by
    cases h with
    | tr hl =>
      obtain ⟨j, g, E, ⟨hlt, θ, hθ, hθg⟩, hop⟩ := forest_form l hl
      refine ⟨j + 1, fun t => Hier g (E + ω ^ t) t, 0,
        ⟨fun x => lt_Hier hlt _ x, max θ E, ?_, ?_⟩, ?_⟩
      · intro t ht
        have hE : E < ω ^ t := lt_of_le_of_lt (le_max_right _ _) ht
        have hθt : θ < ω ^ t := lt_of_le_of_lt (le_max_left _ _) ht
        show Hier g (E + ω ^ t) t = Hier (D j) (ω ^ t) t
        rw [add_omega0_opow hE]
        exact Hier_congr_above hlt hθ _ t hθt
      · intro t
        apply max_lt
        · have h1 : g t ≤ Hier g (E + ω ^ t) t := by
            have := Hier_idx_mono hlt t (zero_le : (0 : Ordinal.{0}) ≤ E + ω ^ t)
            rwa [Hier_zero] at this
          exact lt_of_lt_of_le (hθg t) (opow_le_opow_right omega0_pos h1)
        · have h1 : E + ω ^ t ≤ Hier g (E + ω ^ t) t := Hier_ge_index hlt _ _
          exact lt_of_lt_of_le (lt_of_lt_of_le (lt_add_of_pos_right E (opow_pos t omega0_pos)) h1)
            (right_le_opow _ one_lt_omega0)
      · funext x
        show Hier (op3 l) (ω ^ x) x = Hier (fun t => Hier g (E + ω ^ t) t) 0 x
        rw [Hier_zero, hop, Hier_add hlt]

theorem D_ge_veblen : ∀ (j : ℕ) (x : Ordinal.{0}), 1 ≤ x → veblen (j : Ordinal.{0}) x ≤ D j x
  | 0, x, _ => by
    rw [Nat.cast_zero, veblen_zero_apply]
    change ω ^ x ≤ x + ω ^ x
    exact le_add_self
  | k + 1, x, hx => by
    obtain ⟨β, _, hD⟩ := D_succ_eq (S_isLeast k) hx
    rw [hD, Nat.cast_succ]
    refine veblen_le_veblen_iff_right.2 (le_trans ?_ le_add_self)
    exact (right_le_opow x one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

/-- Closed form of `D j` at a value of `φ(j+1, ·)`. -/
theorem hier_D_veblen (j : ℕ) (e ρ : Ordinal.{0}) :
    Hier (D j) (1 + e) (veblen ((j : Ordinal.{0}) + 1) ρ) = veblen ((j : Ordinal.{0}) + 1) (ρ + ω ^ e) := by
  rw [← Hier_add (lt_D j) 1 e]
  have hS : Hier (D j) 1 = S j := rfl
  rw [hS]
  exact Hier_closed (S j) (isNormal_veblen _) (S_veblen (S_isLeast j)) e ρ

theorem two_pow_ge (m : ℕ) (hm : 2 ≤ m) : m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp_all
    · have := ih h; rw [pow_succ]; omega

theorem one_add_le_add_one (E : Ordinal.{0}) : 1 + E ≤ E + 1 := by
  rcases lt_or_ge E ω with h | h
  · obtain ⟨k, rfl⟩ := lt_omega0.1 h
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]
  · rw [one_add_of_omega0_le h]; exact le_self_add

/-! ### Domination -/

/-- The claim for one term. -/
def DomAt (x : U3) : Prop :=
  Ok x → Lim3 x → t3 x < Φ → ∀ m, 2 ≤ m → fs (t3 x) m ≤ t3 (E3 m x)

theorem dom_aux : ∀ x : U3, DomAt x ∧ ∀ l' d, x = .child l' d → DomAt d := by
  intro x
  induction x with
  | nil => exact ⟨fun _ h => h.elim, fun _ _ h => by cases h⟩
  | child i k _ ihk =>
    refine ⟨?_, fun l' d h => by cases h; exact ihk.1⟩
    intro hok hL hB m hm
    cases hok with
    | child hi hk =>
      rcases leaf_or_lim3 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
      · have ho : t3 (.child i (.child c' .nil)) = t3 i + ω ^ (t3 c' + 1) := by
          show t3 i + ω ^ (t3 c' + ω ^ (0 : Ordinal.{0})) = _
          rw [opow_zero]
        have e : t3 (E3 m (.child i (.child c' .nil))) =
            t3 i + ω ^ t3 c' * ((2 ^ m : ℕ) : Ordinal.{0}) := t3_rep3 _ _ _
        rw [ho, e]
        refine (fs_add_le _ (add_one_ne_zero' _) m).trans ?_
        rw [prin_succ]
        exact add_le_add_right
          (mul_le_mul_left' (Std.natCast_succ_le_two_pow m) _) _
      · have ho : t3 (.child i k) = t3 i + ω ^ t3 k := rfl
        have e : t3 (E3 m (.child i k)) = t3 i + ω ^ t3 (E3 m k) := by
          rw [E3_child_of_lim m i hkL]; rfl
        have hkl := isSuccLimit_t3 hk hkL
        have hkB : t3 k < Φ :=
          lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans (by rw [ho]; exact le_add_self)) hB
        rw [ho, e]
        refine (fs_add_le _ hkl.ne_bot m).trans (add_le_add_right ?_ _)
        exact (prin_le_opow_fs hkl m).trans
          (opow_le_opow_right omega0_pos (ihk.1 hk hkL hkB m hm))
  | unit i l _ ihl =>
    refine ⟨?_, fun l' d h => by cases h⟩
    intro hok hL hB m hm
    cases hok with
    | unit hi hl =>
      cases l with
      | nil => exact absurd rfl hL.1
      | unit _ _ => cases hl
      | tr _ => exact absurd hL.2 (Nat.succ_ne_zero _)
      | child l' d =>
        cases hl with
        | root hl' hd =>
          have ihd : DomAt d := ihl.2 l' d rfl
          have hs : steps3 d = 0 := hL.2
          obtain ⟨j, g, E, ⟨hlt, θ, hθ, hθg⟩, hop⟩ := forest_form l' hl'
          set a := t3 i
          set K : Ordinal.{0} := (j : Ordinal.{0}) + 1 with hKdef
          have hK0 : K ≠ 0 := add_one_ne_zero' _
          have hval : ∀ c, Hier (op3 l') c a = Hier g (E + c) a := fun c => by
            rw [hop, Hier_add hlt]
          set y := g a
          have hy : θ < ω ^ y := hθg a
          have habove : ∀ c z, y ≤ z → Hier g c z = Hier (D j) c z := fun c z hz =>
            Hier_congr_above hlt hθ c z (lt_of_lt_of_le hy (opow_le_opow_right omega0_pos hz))
          obtain ⟨σ, hσ⟩ : ∃ σ, S j y = veblen K σ := by
            obtain ⟨σ, hσ⟩ := fp_range_succ ((S_isLeast j y).1.2)
            exact ⟨σ, hσ.symm⟩
          have toY : ∀ c, 1 ≤ c → Hier g c a = Hier (D j) c y := fun c hc => by
            rw [← habove c y le_rfl, Hier_absorb hlt c hc a]
          have cf1 : Hier g 1 a = veblen K σ := by
            rw [toY 1 le_rfl, ← hσ]; rfl
          have cf2 : ∀ e, e ≠ 0 → Hier g (1 + e) a = veblen K (σ + ω ^ e) := fun e he => by
            rw [toY (1 + e) le_self_add, ← Hier_add (lt_D j) 1 e]
            have hS : Hier (D j) 1 = S j := rfl
            rw [hS, ← Hier_absorb (lt_S j) e (Order.one_le_iff_ne_zero.2 he) y, hσ]
            exact Hier_closed (S j) (isNormal_veblen _) (S_veblen (S_isLeast j)) e σ
          have hx : t3 (.unit i (.child l' d)) = Hier g (E + ω ^ t3 d) a := by
            show Hier (op3 l') (ω ^ t3 d) (t3 i) = _; exact hval _
          -- the Veblen-limit bound shared by the cases with an index `≥ ω`
          have vlim : ∀ C, ω ≤ C → fs (veblen K (σ + ω ^ C)) m ≤ veblen K (σ + prin C m) :=
            fun C hC => by
              have hC0 : C ≠ 0 := fun h => by rw [h] at hC; exact absurd hC (not_le.2 omega0_pos)
              refine (fs_veblen_le hK0 (isSuccLimit_add σ (isSuccLimit_opow hC0)) m).trans ?_
              exact veblen_le_veblen_iff_right.2 (fs_add_le σ hC0 m)
          by_cases hd0 : d = .nil
          · subst hd0
            have hx1 : t3 (.unit i (.child l' .nil)) = Hier g (E + 1) a := by
              rw [hx]; show Hier g (E + ω ^ (0 : Ordinal.{0})) a = _; rw [opow_zero]
            have hE3 : t3 (E3 m (.unit i (.child l' .nil))) = (Hier g E)^[2 ^ m] a := by
              rw [← hop]; exact t3_repUnit3 _ _ _
            rw [hx1, hE3]
            obtain ⟨r, hr⟩ : ∃ r, 2 ^ m = r + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
            have hmr : m + 1 ≤ r := by have := two_pow_ge m hm; omega
            by_cases hE : E = 0
            · subst hE
              rw [zero_add, cf1, Hier_zero]
              -- `σ` is not a limit: `φ(j+1, σ)` is the least fixed point above `y`
              have hleast : ∀ X, y < X → veblen (j : Ordinal.{0}) X = X → veblen K σ ≤ X :=
                fun X h1 h2 => hσ ▸ (S_isLeast j y).2 ⟨h1, h2⟩
              have hyσ : y < veblen K σ := hσ ▸ lt_S j y
              have hfixK : ∀ b, veblen (j : Ordinal.{0}) (veblen K b) = veblen K b :=
                fun b => veblen_veblen_of_lt (lt_add_one _) b
              have hσl : ¬ IsSuccLimit σ := by
                intro hl
                obtain ⟨σ', hσ', hy'⟩ := (isNormal_veblen K).lt_iff_exists_lt hl |>.1 hyσ
                exact absurd (hleast _ hy' (hfixK σ'))
                  (not_le.2 (veblen_lt_veblen_iff_right.2 hσ'))
              have hσlt : σ < veblen K σ := by
                rcases (right_le_veblen K σ).lt_or_eq with h | h
                · exact h
                · exact absurd (h ▸ isSuccLimit_veblen (Or.inl hK0)) hσl
              have hp : prev K σ ≤ y := by
                rcases arg_cases σ with h0 | ⟨γ, hγ⟩ | h
                · rw [h0, prev_zero]; exact zero_le
                · rw [hγ, prev_succ]
                  by_contra hc
                  have := hleast _ (not_le.1 hc) (hfixK γ)
                  rw [hγ] at this
                  exact absurd this (not_le.2 (veblen_lt_veblen_iff_right.2 (lt_add_one γ)))
                · exact absurd h hσl
              rw [fs_fixed (opow_veblen hK0 σ), prin_of_nf (opow_veblen hK0 σ) hσlt,
                pv_tail hK0 hσl, hKdef, Ordinal.pred_add_one, ← hKdef]
              -- the iterates of `g` from `a` are those of `D j` from `y`
              have hiter : ∀ (n : ℕ) z, y ≤ z → g^[n] z = (D j)^[n] z := by
                intro n
                induction n with
                | zero => intro z _; rfl
                | succ n ih =>
                  intro z hz
                  rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
                    hθ z (lt_of_lt_of_le hy (opow_le_opow_right omega0_pos hz))]
                  exact ih _ (hz.trans (lt_D j z).le)
              have hlow : ∀ k : ℕ, (veblen (j : Ordinal.{0}))^[k] (prev K σ + 1) ≤ (D j)^[k + 1] y := by
                intro k
                induction k with
                | zero => exact Order.add_one_le_of_lt (lt_of_le_of_lt hp (lt_D j y))
                | succ k ih =>
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (D j) (k + 1)]
                  have h1 : (1 : Ordinal.{0}) ≤ (D j)^[k + 1] y := by
                    rw [Function.iterate_succ_apply']
                    exact Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (lt_D _ _))
                  exact (veblen_le_veblen_iff_right.2 ih).trans (D_ge_veblen j _ h1)
              rw [hr, Function.iterate_succ_apply, hiter r y le_rfl]
              exact (hlow m).trans (iter_D_mono j y hmr)
            · obtain ⟨E', hE'⟩ : ∃ E', E = 1 + E' :=
                ⟨E - 1, (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 hE)).symm⟩
              have hidx : E + 1 = 1 + (E' + 1) := by rw [hE', add_assoc]
              rw [hidx, cf2 _ (add_one_ne_zero' E')]
              -- the value side
              have hv : fs (veblen K (σ + ω ^ (E' + 1))) m ≤
                  veblen K (σ + ω ^ E' * ((m : Ordinal.{0}) + 1)) := by
                refine (fs_veblen_le hK0
                  (isSuccLimit_add σ (isSuccLimit_opow (add_one_ne_zero' E'))) m).trans ?_
                refine veblen_le_veblen_iff_right.2 ((fs_add_le σ (add_one_ne_zero' E') m).trans ?_)
                rw [prin_succ]
              refine hv.trans ?_
              -- the E3 side
              obtain ⟨ρ, hσρ, hρ⟩ : ∃ ρ, σ ≤ ρ ∧ Hier g E a = veblen K ρ := by
                rcases eq_or_ne E' 0 with h0 | h0
                · refine ⟨σ, le_rfl, ?_⟩; rw [hE', h0, add_zero, cf1]
                · exact ⟨σ + ω ^ E', le_self_add, by rw [hE', cf2 E' h0]⟩
              have hyρ : y ≤ veblen K ρ := by
                rw [← hρ]
                have := Hier_idx_mono hlt a (zero_le : (0 : Ordinal.{0}) ≤ E)
                rwa [Hier_zero] at this
              have hw : ∀ k : ℕ, (Hier g E)^[k + 1] a = veblen K (ρ + ω ^ E' * (k : Ordinal.{0})) := by
                intro k
                induction k with
                | zero => rw [Function.iterate_one, hρ, Nat.cast_zero, mul_zero, add_zero]
                | succ k ih =>
                  rw [Function.iterate_succ_apply', ih]
                  have hz : y ≤ veblen K (ρ + ω ^ E' * (k : Ordinal.{0})) :=
                    hyρ.trans (veblen_le_veblen_iff_right.2 le_self_add)
                  rw [habove E _ hz, hE', hier_D_veblen, Nat.cast_succ, mul_add_one, add_assoc]
              rw [hr, hw r]
              refine veblen_le_veblen_iff_right.2 (add_le_add hσρ ?_)
              refine mul_le_mul_left' ?_ _
              rw [← Nat.cast_succ]; exact_mod_cast hmr
          · rcases leaf_or_lim3 hd hd0 hs with ⟨c', rfl⟩ | hdL
            · -- a leaf row: index `E + ω^(e+1)`
              set e := t3 c'
              have hδ : t3 (.child c' .nil) = e + 1 := by
                show t3 c' + ω ^ (0 : Ordinal.{0}) = _; rw [opow_zero]
              set C := E + ω ^ (e + 1)
              have hωC : ω ≤ C := by
                refine le_trans ?_ le_add_self
                have := opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 (add_one_ne_zero' e))
                rwa [opow_one] at this
              have hC0 : C ≠ 0 := fun h => by rw [h] at hωC; exact absurd hωC (not_le.2 omega0_pos)
              have hxv : t3 (.unit i (.child l' (.child c' .nil))) = veblen K (σ + ω ^ C) := by
                rw [hx, hδ]
                calc Hier g C a = Hier g (1 + C) a := by rw [one_add_of_omega0_le hωC]
                  _ = _ := cf2 C hC0
              have hE3 : t3 (E3 m (.unit i (.child l' (.child c' .nil)))) =
                  Hier g (E + ω ^ e * ((2 ^ m : ℕ) : Ordinal.{0})) a := by
                rw [E3_unit_child m i l' hd0]
                show op3 (rep3 (2 ^ m) l' c') a = _
                rw [op3_rep3, hval]
              rw [hxv, hE3]
              set X := E + ω ^ e * ((m : Ordinal.{0}) + 1)
              have hX0 : X ≠ 0 := by
                refine ne_of_gt (lt_of_lt_of_le ?_ le_add_self)
                exact mul_pos (opow_pos _ omega0_pos) (lt_of_lt_of_le zero_lt_one le_add_self)
              have hCl : IsSuccLimit C := isSuccLimit_add E (isSuccLimit_opow (add_one_ne_zero' e))
              have hv : fs (veblen K (σ + ω ^ C)) m ≤ veblen K (σ + ω ^ X) := by
                refine (vlim C hωC).trans (veblen_le_veblen_iff_right.2 (add_le_add le_rfl ?_))
                refine (prin_le_opow_fs hCl m).trans (opow_le_opow_right omega0_pos ?_)
                refine (fs_add_le E (add_one_ne_zero' e) m).trans ?_
                rw [prin_succ]
              refine hv.trans ?_
              rw [← cf2 X hX0]
              apply Hier_idx_mono hlt a
              have hm2 : ((m : Ordinal.{0}) + 1) + 1 ≤ ((2 ^ m : ℕ) : Ordinal.{0}) := by
                rw [← Nat.cast_succ, ← Nat.cast_succ]; exact_mod_cast (by have := two_pow_ge m hm; omega)
              calc 1 + X = (1 + E) + ω ^ e * ((m : Ordinal.{0}) + 1) := (add_assoc _ _ _).symm
                _ ≤ (E + 1) + ω ^ e * ((m : Ordinal.{0}) + 1) := add_le_add (one_add_le_add_one E) le_rfl
                _ ≤ (E + ω ^ e) + ω ^ e * ((m : Ordinal.{0}) + 1) :=
                    add_le_add (add_le_add le_rfl (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))) le_rfl
                _ = E + ω ^ e * (1 + ((m : Ordinal.{0}) + 1)) := by rw [add_assoc, mul_add (ω ^ e) 1, mul_one]
                _ ≤ E + ω ^ e * (((m : Ordinal.{0}) + 1) + 1) :=
                    add_le_add le_rfl (mul_le_mul_left' (one_add_le_add_one _) _)
                _ ≤ E + ω ^ e * ((2 ^ m : ℕ) : Ordinal.{0}) :=
                    add_le_add le_rfl (mul_le_mul_left' hm2 _)
            · -- a limit row: index `E + ω^δ`
              set δ := t3 d
              have hδl : IsSuccLimit δ := isSuccLimit_t3 hd hdL
              set C := E + ω ^ δ
              have hωC : ω ≤ C := by
                refine le_trans ?_ le_add_self
                have := opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 hδl.ne_bot)
                rwa [opow_one] at this
              have hC0 : C ≠ 0 := fun h => by rw [h] at hωC; exact absurd hωC (not_le.2 omega0_pos)
              have hxv : t3 (.unit i (.child l' d)) = veblen K (σ + ω ^ C) := by
                rw [hx]
                calc Hier g C a = Hier g (1 + C) a := by rw [one_add_of_omega0_le hωC]
                  _ = _ := cf2 C hC0
              have hδB : δ < Φ := by
                refine lt_of_le_of_lt ?_ hB
                rw [hx]
                exact ((right_le_opow δ one_lt_omega0).trans le_add_self).trans (Hier_ge_index hlt _ _)
              have ih := ihd hd hdL hδB m hm
              set δ' := t3 (E3 m d)
              have hE3 : t3 (E3 m (.unit i (.child l' d))) = Hier g (E + ω ^ δ') a := by
                rw [E3_unit_child m i l' hd0, E3_child_of_lim m l' hdL]
                show Hier (op3 l') (ω ^ t3 (E3 m d)) a = _
                exact hval _
              rw [hxv, hE3]
              set X := E + ω ^ δ'
              have hωX : ω ≤ X := by
                refine le_trans ?_ le_add_self
                have := opow_le_opow_right omega0_pos
                  (Order.one_le_iff_pos.2 (lt_of_lt_of_le (fs_pos hδl m) ih))
                rwa [opow_one] at this
              have hX0 : X ≠ 0 := fun h => by rw [h] at hωX; exact absurd hωX (not_le.2 omega0_pos)
              have hEX : Hier g X a = veblen K (σ + ω ^ X) := by
                calc Hier g X a = Hier g (1 + X) a := by rw [one_add_of_omega0_le hωX]
                  _ = _ := cf2 X hX0
              rw [hEX]
              refine (vlim C hωC).trans (veblen_le_veblen_iff_right.2 (add_le_add le_rfl ?_))
              refine (prin_le_opow_fs (isSuccLimit_add E (isSuccLimit_opow hδl.ne_bot)) m).trans
                (opow_le_opow_right omega0_pos ?_)
              refine (fs_add_le E hδl.ne_bot m).trans (add_le_add le_rfl ?_)
              exact (prin_le_opow_fs hδl m).trans (opow_le_opow_right omega0_pos ih)
  | tr _ _ => exact ⟨fun hok => (by cases hok), fun _ _ h => (by cases h)⟩

/-- **Domination below `φ(ω, 0)`** (`m ≥ 2`). -/
theorem dom_veblen : ∀ x : U3, Ok x → Lim3 x → t3 x < Φ → ∀ m, 2 ≤ m → fs (t3 x) m ≤ t3 (E3 m x) :=
  fun x => (dom_aux x).1

theorem dom_sys : Dom sys := by
  intro x hx hL hB m _
  show fsC (t3 x) m ≤ _
  unfold fsC
  split_ifs with h
  · exact zero_le
  · exact dom_veblen x hx hL hB m (by omega)

/-! ### The theorems -/

/-- **Hardy visibility below `φ(ω, 0)`.** For every whole-pattern term of rank `< φ(ω, 0)`
and every input `m ≥ 2`, Qi's numeric `f` dominates the Veblen-system Hardy function. -/
theorem hardy_visibility_phiOmega {x : U3} (hx : Top x) (hB : t3 x < Φ) {m v : ℕ} (hm : 2 ≤ m)
    (run : QiEvaluator.Computes (Raw.pat3 x) m v) : hardy fs (t3 x) m ≤ v := by
  rw [← hardy_sys hm]
  exact hardy_le_output sys dom_sys run x hx rfl hB

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **Under total Laver F, every rank below `φ(ω, 0)` is visible**: there is a valid tape of
that rank with `2^(H_α(m)) ≤ F(m + |P|)` for all `m ≥ 2`. -/
theorem hardy_F_of_rank_phiOmega (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n) {α : Ordinal.{0}}
    (hα : α < Φ) :
    ∃ P : Raw.Pat, RawBLPWellFormed.Valid P ∧ Raw.HasRankRaw P α ∧
      ∀ m, 2 ≤ m → 2 ^ hardy fs α m ≤ sig (leveled_of_F h) (uL (m + P.length)) := by
  obtain ⟨P, hv, hr, hF⟩ := hardy_pow_le_F_of_rank sys dom_sys h hα hα
  exact ⟨P, hv, hr, fun m hm => by rw [← hardy_sys hm]; exact hF m (by omega)⟩

end

end LogicUnity.CrossRepo.HardyVisibility.Veblen

#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.bachmann
#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.dom_veblen
#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.hardy_visibility_phiOmega
#print axioms LogicUnity.CrossRepo.HardyVisibility.Veblen.hardy_F_of_rank_phiOmega
