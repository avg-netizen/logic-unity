import LogicUnity.Lanes.OpusA3.UpperPrincipal

/-!
# LogicUnity.Lanes.OpusA3.UpperBlock

The reach of `ω^β` below `φ(ω,0)`: if `ω^γ ∣ β`, `β ≠ 0`, `ω^β < φ(ω,0)`, then
`ω^β ≤₁ ω^β + γ` (rows restricted to `k ≤ 1`).  Instance `β = γ = ε₀`: `ε₀ ≤₁ ε₀·2`, so with
the lane-OpusA lower bound `ε₀` is the least `a > 0` with `a ≤₁ a + a`.

Method: induction on `γ`.  A Σ₁ witness tuple below `a + γ` (`a = ω^β`) uses finitely many
block points `a + δ` (`δ ≤ d < γ`) and small values below some `ω^η`, `η < β`.  Choose
`β'` with `η, d < β' < β` and `ω^d ∣ β'`; with `Q = ω^β'` move the block `a + δ ↦ Q + δ`,
fixing `[0, Q)`.  This preserves `=`, `≤`, `+`; it preserves row 1 because (i) no small point
is `≤₁` a principal point above it (below `φ(ω,0)`), (ii) `a + δ`, `Q + δ` (`δ > 0`) are not
principal, hence have no proper `≤₁`-successor, (iii) `a ≤₁ a + δ` and `Q ≤₁ Q + δ` for all
`δ ≤ d` by the induction hypothesis (at `β` and at `β'`).
-/

namespace LogicUnity.Lanes.OpusA3

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

/-- Move the block `[a, a + ·)` to `[Q, Q + ·)`. -/
noncomputable def bmap (a Q x : Ord) : Ord := if a ≤ x then Q + (x - a) else x

/-- Domain: below `Q`, or `a + δ` with `δ < D`. -/
def BDom (a Q D x : Ord) : Prop := x < Q ∨ ∃ δ < D, x = a + δ

section Block

variable {a Q D : Ord} (hQa : Q < a) (hDQ : D ≤ Q)
include hQa

theorem bmap_small {x : Ord} (hx : x < Q) : bmap a Q x = x := by
  simp [bmap, not_le.2 (hx.trans hQa)]

theorem bmap_big (δ : Ord) : bmap a Q (a + δ) = Q + δ := by
  simp [bmap, Ordinal.add_sub_cancel]

/-- Normal form of a domain point: small, or block. -/
theorem bdom_cases {x : Ord} (hx : BDom a Q D x) :
    (x < Q ∧ bmap a Q x = x) ∨ ∃ δ < D, x = a + δ ∧ bmap a Q x = Q + δ := by
  rcases hx with hx | ⟨δ, hδ, rfl⟩
  · exact Or.inl ⟨hx, bmap_small hQa hx⟩
  · exact Or.inr ⟨δ, hδ, rfl, bmap_big hQa δ⟩

include hDQ

theorem bmap_le_iff {x y : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    x ≤ y ↔ bmap a Q x ≤ bmap a Q y := by
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩ <;>
    rcases bdom_cases hQa hy with ⟨hy, ey⟩ | ⟨ε, hε, rfl, ey⟩ <;> rewrite [ex, ey]
  · exact Iff.rfl
  · exact ⟨fun _ => hx.le.trans le_self_add, fun _ => (hx.trans hQa).le.trans le_self_add⟩
  · exact ⟨fun h => absurd (le_self_add.trans h) (not_le.2 (hy.trans hQa)),
      fun h => absurd (le_self_add.trans h) (not_le.2 hy)⟩
  · rw [add_le_add_iff_left, add_le_add_iff_left]

theorem bmap_eq_iff {x y : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    x = y ↔ bmap a Q x = bmap a Q y := by
  rw [le_antisymm_iff, le_antisymm_iff, bmap_le_iff hQa hDQ hx hy, bmap_le_iff hQa hDQ hy hx]

theorem bmap_lt {x : Ord} (hP : IsPrincipal (· + ·) a) (hx : BDom a Q D x) : bmap a Q x < a := by
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩
  · rw [ex]; exact hx.trans hQa
  · rw [ex]; exact hP hQa ((hδ.trans_le hDQ).trans hQa)

theorem bmap_add_iff (hP : IsPrincipal (· + ·) a) (hQ : IsPrincipal (· + ·) Q) (hQ0 : 0 < Q)
    {x y z : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) (hz : BDom a Q D z) :
    x + y = z ↔ bmap a Q x + bmap a Q y = bmap a Q z := by
  have ha0 : 0 < a := hQ0.trans hQa
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩ <;>
    rcases bdom_cases hQa hy with ⟨hy, ey⟩ | ⟨ε, hε, rfl, ey⟩ <;>
    rcases bdom_cases hQa hz with ⟨hz, ez⟩ | ⟨ζ, hζ, rfl, ez⟩ <;> rewrite [ex, ey, ez]
  -- small + small
  · exact Iff.rfl
  · have hxy : x + y < Q := hQ hx hy
    exact ⟨fun h => absurd (h ▸ hxy.trans hQa) (not_lt.2 le_self_add),
      fun h => absurd (h ▸ hxy) (not_lt.2 le_self_add)⟩
  -- small + block
  · rw [← add_assoc, ← add_assoc, hP.add_eq_right (hx.trans hQa), hQ.add_eq_right hx]
    exact ⟨fun h => absurd (h ▸ hz.trans hQa) (not_lt.2 le_self_add),
      fun h => absurd (h ▸ hz) (not_lt.2 le_self_add)⟩
  · rw [← add_assoc, ← add_assoc, hP.add_eq_right (hx.trans hQa), hQ.add_eq_right hx,
      add_right_inj, add_right_inj]
  -- block + small
  · rw [add_assoc, add_assoc]
    exact ⟨fun h => absurd (h ▸ hz.trans hQa) (not_lt.2 le_self_add),
      fun h => absurd (h ▸ hz) (not_lt.2 le_self_add)⟩
  · rw [add_assoc, add_assoc, add_right_inj, add_right_inj]
  -- block + block
  · have h1 : a ≤ a + δ + (a + ε) := le_self_add.trans le_self_add
    have h2 : Q ≤ Q + δ + (Q + ε) := le_self_add.trans le_self_add
    exact ⟨fun h => absurd (h ▸ hz.trans hQa) (not_lt.2 h1),
      fun h => absurd (h ▸ hz) (not_lt.2 h2)⟩
  · have hδQ : δ < Q := hδ.trans_le hDQ
    have hζQ : ζ < Q := hζ.trans_le hDQ
    -- `a + δ + (a + ε) ≥ a + a > a + ζ`
    have h1 : a + ζ < a + δ + (a + ε) := calc
      a + ζ < a + a := (add_lt_add_iff_left a).2 (hζQ.trans hQa)
      _ ≤ a + (δ + (a + ε)) := (add_le_add_iff_left a).2
          ((Ordinal.le_add_left a δ).trans ((add_le_add_iff_left δ).2 le_self_add))
      _ = a + δ + (a + ε) := (add_assoc _ _ _).symm
    have h2 : Q + ζ < Q + δ + (Q + ε) := calc
      Q + ζ < Q + Q := (add_lt_add_iff_left Q).2 hζQ
      _ ≤ Q + (δ + (Q + ε)) := (add_le_add_iff_left Q).2
          ((Ordinal.le_add_left Q δ).trans ((add_le_add_iff_left δ).2 le_self_add))
      _ = Q + δ + (Q + ε) := (add_assoc _ _ _).symm
    exact ⟨fun h => absurd h h1.ne', fun h => absurd h h2.ne'⟩

end Block

/-- A block point `c + δ` (`0 < δ < c`, `c` principal) has no proper `≤₁`-successor. -/
theorem not_reach_block (hR : presents allowed true R) (h1 : allowed 1) {c δ y : Ord}
    (hc : IsPrincipal (· + ·) c) (hδ0 : 0 < δ) (hδ : δ < c) (hy : c + δ < y)
    (h : R 1 (c + δ) y) : False := by
  have hP := principal_of_reach hR h1 h hy
  have hlt : c < c + δ := lt_add_of_pos_right c hδ0
  have := hP.add_eq_right hlt
  -- `c + (c + δ) = c + δ`, but `c + δ < c + c ≤ c + (c + δ)`
  have h2 : c + δ < c + (c + δ) :=
    ((add_lt_add_iff_left c).2 hδ).trans_le ((add_le_add_iff_left c).2 le_self_add)
  exact absurd this h2.ne'

/-- Row 1 along the block map. -/
theorem bmap_row_iff (hR : presents allowed true R) (h1 : allowed 1) {a Q D : Ord}
    (hQa : Q < a) (hDQ : D ≤ Q) (hP : IsPrincipal (· + ·) a) (hQ : IsPrincipal (· + ·) Q)
    (ha : a < veblen ω 0) (hA : ∀ δ < D, R 1 a (a + δ)) (hB : ∀ δ < D, R 1 Q (Q + δ))
    {x y : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    R 1 x y ↔ R 1 (bmap a Q x) (bmap a Q y) := by
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩ <;>
    rcases bdom_cases hQa hy with ⟨hy, ey⟩ | ⟨ε, hε, rfl, ey⟩ <;> rewrite [ex, ey]
  · exact Iff.rfl
  · constructor
    · intro h
      exact absurd (row1_mono hR h1 h (hx.trans hQa).le le_self_add)
        (not_row_principal hR h1 one_pos h1 (hx.trans hQa) hP ((hx.trans hQa).trans ha))
    · intro h
      exact absurd (row1_mono hR h1 h hx.le le_self_add)
        (not_row_principal hR h1 one_pos h1 hx hQ ((hx.trans hQa).trans ha))
  · constructor
    · intro h; exact absurd ((row_le hR one_pos h1 h).trans_lt (hy.trans hQa)) (not_lt.2 le_self_add)
    · intro h; exact absurd ((row_le hR one_pos h1 h).trans_lt hy) (not_lt.2 le_self_add)
  · have hδQ : δ < Q := hδ.trans_le hDQ
    rcases eq_or_ne δ 0 with rfl | hδ0
    · simp only [add_zero]
      exact ⟨fun _ => hB ε hε, fun _ => hA ε hε⟩
    · have hδ0' : 0 < δ := pos_iff_ne_zero.2 hδ0
      rcases lt_trichotomy δ ε with hlt | rfl | hgt
      · constructor
        · intro h
          exact (not_reach_block hR h1 hP hδ0' (hδQ.trans hQa)
            ((add_lt_add_iff_left a).2 hlt) h).elim
        · intro h
          exact (not_reach_block hR h1 hQ hδ0' hδQ ((add_lt_add_iff_left Q).2 hlt) h).elim
      · exact ⟨fun _ => row_refl hR one_pos h1 _, fun _ => row_refl hR one_pos h1 _⟩
      · constructor
        · intro h
          exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left a).2 hgt))
        · intro h
          exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left Q).2 hgt))

/-- Finite data of a valuation below `ω^β + γ`. -/
theorem exists_data {β γ : Ord} (hβ : IsSuccLimit β) (hγ : 0 < γ) (w : ℕ → Ord) :
    ∀ m : ℕ, ∃ η < β, ∃ d < γ, ∀ i < m, w i < ω ^ β + γ →
      (w i < ω ^ β → w i < ω ^ η) ∧ (ω ^ β ≤ w i → w i - ω ^ β ≤ d)
  | 0 => ⟨0, hβ.bot_lt, 0, hγ, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => by
    obtain ⟨η, hη, d, hd, hM⟩ := exists_data hβ hγ w m
    by_cases hw : w m < ω ^ β
    · obtain ⟨c, hc', hwc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hβ).1 hw
      refine ⟨max η c, max_lt hη hc', d, hd, fun i hi hwi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨h1, h2⟩ := hM i hi hwi
        exact ⟨fun h => (h1 h).trans_le (opow_le_opow_right omega0_pos (le_max_left _ _)), h2⟩
      · exact ⟨fun _ => hwc.trans_le (opow_le_opow_right omega0_pos (le_max_right _ _)),
          fun h => absurd h (not_le.2 hw)⟩
    · by_cases hw2 : w m < ω ^ β + γ
      · have hs : w m - ω ^ β < γ := sub_lt_of_lt_add hw2 hγ
        refine ⟨η, hη, max d (w m - ω ^ β), max_lt hd hs, fun i hi hwi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · obtain ⟨h1, h2⟩ := hM i hi hwi
          exact ⟨h1, fun h => (h2 h).trans (le_max_left _ _)⟩
        · exact ⟨fun h => absurd h hw, fun _ => le_max_right _ _⟩
      · exact ⟨η, hη, d, hd, fun i hi hwi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact hM i hi hwi
          · exact absurd hwi hw2⟩

/-- Between `η < β` and `β` there is a multiple of `ω^d` when `ω^(d+1) ∣ β`. -/
theorem exists_mid {β η d : Ord} (hη : η < β) (hdiv : ω ^ (d + 1) ∣ β) :
    ∃ β', η < β' ∧ β' < β ∧ ω ^ d ∣ β' := by
  have hd0 : ω ^ d ≠ 0 := (opow_pos _ omega0_pos).ne'
  refine ⟨ω ^ d * succ (η / ω ^ d), lt_mul_succ_div η hd0, ?_, dvd_mul_right _ _⟩
  obtain ⟨e, he⟩ := hdiv
  rw [opow_add, opow_one, mul_assoc] at he
  have hq : η / ω ^ d < ω * e := by
    rw [div_lt hd0, ← he]; exact hη
  have he0 : e ≠ 0 := by rintro rfl; simp at hq
  have hlim : IsSuccLimit (ω * e) :=
    isSuccLimit_iff_omega0_dvd.2 ⟨mul_ne_zero omega0_ne_zero he0, dvd_mul_right _ _⟩
  rw [he]
  exact mul_lt_mul_of_pos_left (hlim.succ_lt hq) (opow_pos _ omega0_pos)

/-- **The reach of `ω^β`**: `ω^γ ∣ β`, `β ≠ 0`, `ω^β < φ(ω,0)` give `ω^β ≤₁ ω^β + γ`,
for row systems with only rows `0, 1` allowed. -/
theorem reach_block (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (γ : Ord) :
    ∀ β : Ord, ω ^ γ ∣ β → β ≠ 0 → ω ^ β < veblen ω 0 → R 1 (ω ^ β) (ω ^ β + γ) := by
  induction γ using Ordinal.induction with
  | h γ IH =>
  intro β hdiv hβ0 ha
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simpa using row_refl hR one_pos h1 (ω ^ β)
  have hγ : 0 < γ := pos_iff_ne_zero.2 hγ0
  have h1γ : ω ∣ ω ^ γ := by simpa using opow_dvd_opow ω (Order.one_le_iff_pos.2 hγ)
  have hωβ : ω ∣ β := h1γ.trans hdiv
  have hβ : IsSuccLimit β := isSuccLimit_iff_omega0_dvd.2 ⟨hβ0, hωβ⟩
  have hP := isPrincipal_add_omega0_opow β
  rw [hR.2 1 one_pos h1]
  refine ⟨le_self_add, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans_le le_self_add, hn⟩
    · rintro ⟨t, ht, hn⟩
      have hs' : p.inScope (k + n) := by simpa using hs
      have hwlt : ∀ i < k + n, env k t v i < ω ^ β + γ := by
        intro i hi
        unfold env
        split_ifs with h
        · exact ht _
        · exact (hv _ (by omega)).trans_le le_self_add
      obtain ⟨η, hη, d, hd, hM⟩ := exists_data hβ hγ (env k t v) (k + n)
      have hdiv1 : ω ^ (d + 1) ∣ β :=
        (opow_dvd_opow ω (Order.add_one_le_of_lt hd)).trans hdiv
      obtain ⟨β', hβ'1, hβ'2, hβ'3⟩ := exists_mid (max_lt hη (hd.trans_le
        ((right_le_opow γ one_lt_omega0).trans (Ordinal.le_of_dvd hβ0 hdiv)))) hdiv1
      have hβ'0 : β' ≠ 0 := fun h0 => not_lt_zero (h0 ▸ hβ'1)
      have hQa : ω ^ β' < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 hβ'2
      have hQ := isPrincipal_add_omega0_opow β'
      have hQ0 : (0 : Ord) < ω ^ β' := opow_pos _ omega0_pos
      have hdβ' : d < β' := (le_max_right _ _).trans_lt hβ'1
      have hDQ : d + 1 ≤ ω ^ β' :=
        Order.add_one_le_of_lt (hdβ'.trans_le (right_le_opow β' one_lt_omega0))
      -- reach of `a` and of `Q` up to `d`
      have hA : ∀ δ < d + 1, R 1 (ω ^ β) (ω ^ β + δ) := by
        intro δ hδ
        have hr := IH d hd β ((opow_dvd_opow ω hd.le).trans hdiv) hβ0 ha
        exact row1_mono hR h1 hr le_self_add
          ((add_le_add_iff_left _).2 (Order.lt_add_one_iff.1 hδ))
      have hB : ∀ δ < d + 1, R 1 (ω ^ β') (ω ^ β' + δ) := by
        intro δ hδ
        have hr := IH d hd β' hβ'3 hβ'0 (hQa.trans ha)
        exact row1_mono hR h1 hr le_self_add
          ((add_le_add_iff_left _).2 (Order.lt_add_one_iff.1 hδ))
      have hdom : ∀ i < k + n, BDom (ω ^ β) (ω ^ β') (d + 1) (env k t v i) := by
        intro i hi
        obtain ⟨h1', h2'⟩ := hM i hi (hwlt i hi)
        by_cases hw : env k t v i < ω ^ β
        · exact Or.inl ((h1' hw).trans_le
            (opow_le_opow_right omega0_pos ((le_max_left _ _).trans hβ'1.le)))
        · have hle := not_lt.1 hw
          exact Or.inr ⟨env k t v i - ω ^ β, Order.lt_add_one_iff.2 (h2' hle),
            (Ordinal.add_sub_cancel_of_le hle).symm⟩
      set w' := env k (fun j => bmap (ω ^ β) (ω ^ β') (t j)) v with hw'def
      have hw' : ∀ i < k + n, w' i = bmap (ω ^ β) (ω ^ β') (env k t v i) := by
        intro i hi
        rw [hw'def]
        unfold env
        split_ifs with h
        · rfl
        · have hvi := hv (i - k) (by omega)
          simp only [bmap, if_neg (not_le.2 hvi)]
      refine ⟨fun j => bmap (ω ^ β) (ω ^ β') (t j), fun j => ?_, fun hp => hn ?_⟩
      · have := bmap_lt hQa hDQ hP (hdom j (by omega))
        simpa [env] using this
      · refine (eval_transfer (w := env k t v) (w' := w') (fun k' i j hi hj => ?_)
          (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i j l hi hj hl => ?_) p hs').2 hp
        · rw [hw' i hi, hw' j hj]
          refine and_congr_right fun hk' => ?_
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hal k' hk') with rfl | rfl
          · rw [hR.1, hR.1]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
          · exact bmap_row_iff hR h1 hQa hDQ hP hQ ha hA hB (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_eq_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj, hw' l hl]
          exact bmap_add_iff hQa hDQ hP hQ hQ0 (hdom i hi) (hdom j hj) (hdom l hl)
  | _ :: _ :: _, h => simp at h

/-- **`ε₀ ≤₁ ε₀ · 2`** (rows `0, 1`). -/
theorem reach_epsilon_zero_double (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) : R 1 (veblen 1 0) (veblen 1 0 + veblen 1 0) := by
  have hfix : ω ^ veblen 1 0 = veblen 1 0 := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one 0
  have h := reach_block hR h1 hal (veblen 1 0) (veblen 1 0) (by rw [hfix])
    veblen_pos.ne' (by rw [hfix]; exact veblen_zero_lt_veblen_zero.2 one_lt_omega0)
  rwa [hfix] at h

/-- `ε₀` is the least positive point with `a ≤₁ a + a`. -/
theorem isLeast_reach_double (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    IsLeast {a : Ord | 0 < a ∧ R 1 a (a + a)} (veblen 1 0) :=
  ⟨⟨veblen_pos, reach_epsilon_zero_double hR h1 hal⟩,
    fun _ ⟨ha, hr⟩ => epsilon_zero_le_of_reach_double hR h1 ha hr⟩

/-- The canonical relation of N27, unconditionally. -/
theorem canon_reach_epsilon_zero_double :
    Proofs.N27.canon (· ≤ 1) true 1 (veblen 1 0) (veblen 1 0 + veblen 1 0) :=
  reach_epsilon_zero_double (Proofs.N27.presents_canon _ _) (by decide) (fun _ h => h)

end LogicUnity.Lanes.OpusA3

#print axioms LogicUnity.Lanes.OpusA3.bmap_add_iff
#print axioms LogicUnity.Lanes.OpusA3.bmap_row_iff
#print axioms LogicUnity.Lanes.OpusA3.reach_block
#print axioms LogicUnity.Lanes.OpusA3.reach_epsilon_zero_double
#print axioms LogicUnity.Lanes.OpusA3.isLeast_reach_double
#print axioms LogicUnity.Lanes.OpusA3.canon_reach_epsilon_zero_double
