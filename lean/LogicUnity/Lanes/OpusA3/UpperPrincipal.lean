import LogicUnity.Lanes.OpusA3.UpperOmegaOmega
import LogicUnity.Lanes.OpusA.ReachVeblen

/-!
# LogicUnity.Lanes.OpusA3.UpperPrincipal

The upper half for the successor pattern `a ≤₁ a + 1`, below `φ(ω, 0)`: for `0 < a < φ(ω,0)`,
`R 1 a (a + 1)` holds iff `a = ω^β` with `β` a limit.  Also: the `≤₁`-successors of `ω^ω`
are exactly `ω^ω` and `ω^ω + 1`.

Method.  Below `φ(ω, 0)` no point is `≤₁` an additively principal point above it
(`veblen_omega_le_of_reach_principal`, lane OpusA).  So, for `a = ω^β` (`β` limit) and
`Q = ω^β'` (`β' < β` large enough), the shift `a ↦ Q` (everything below `Q` fixed) preserves
`=`, `≤`, `+` and every allowed row on `{a} ∪ [0, Q)`; a Σ₁ witness `≤ a` is moved below `a`.
-/

namespace LogicUnity.Lanes.OpusA3

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

/-- Below `φ(ω,0)` no point is `≤ₖ` (`k ≥ 1`) an additively principal point above it. -/
theorem not_row_principal (hR : presents allowed true R) (h1 : allowed 1) {k : ℕ}
    (hk : 0 < k) (hal : allowed k) {x c : Ord} (hxc : x < c) (hc : IsPrincipal (· + ·) c)
    (hx : x < veblen ω 0) : ¬ R k x c := by
  intro h
  have h' := row_one_of_row hR h1 hk hal h
  rcases eq_or_ne x 0 with h0 | h0
  · subst h0; exact not_reach_zero hR h1 hxc h'
  · exact absurd hx (not_lt.2
      (veblen_omega_le_of_reach_principal hR h1 (pos_iff_ne_zero.2 h0) hxc hc h'))

/-- Send `a` to `Q`, fix everything else. -/
noncomputable def gshift (a Q x : Ord) : Ord := if x = a then Q else x

/-- Domain: `a` itself or below `Q`. -/
def GDom (a Q x : Ord) : Prop := x = a ∨ x < Q

section Shift

variable {a Q : Ord} (hQa : Q < a) (hP : IsPrincipal (· + ·) a) (hQ : IsPrincipal (· + ·) Q)
  (hQ0 : 0 < Q)
include hQa

theorem gshift_lt {x : Ord} (h : GDom a Q x) : gshift a Q x < a := by
  unfold gshift
  rcases h with h | h
  · simp only [h, if_true]; exact hQa
  · have : x ≠ a := (h.trans hQa).ne
    simp only [this, if_false]; exact h.trans hQa

theorem gdom_le {x : Ord} (h : GDom a Q x) : x ≤ a := by
  rcases h with h | h
  · exact h.le
  · exact (h.trans hQa).le

theorem gshift_le_iff {x y : Ord} (hx : GDom a Q x) (hy : GDom a Q y) :
    x ≤ y ↔ gshift a Q x ≤ gshift a Q y := by
  unfold gshift
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simp [hx, hy]
  · have hy' : y ≠ a := (hy.trans hQa).ne
    simp only [hx, hy', if_true, if_false]
    exact ⟨fun h => absurd (h.trans_lt (hy.trans hQa)) (lt_irrefl _),
      fun h => absurd (h.trans_lt hy) (lt_irrefl _)⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    simp only [hy, hx', if_true, if_false]
    exact ⟨fun _ => hx.le, fun _ => (hx.trans hQa).le⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    have hy' : y ≠ a := (hy.trans hQa).ne
    simp only [hx', hy', if_false]

theorem gshift_eq_iff {x y : Ord} (hx : GDom a Q x) (hy : GDom a Q y) :
    x = y ↔ gshift a Q x = gshift a Q y := by
  rw [le_antisymm_iff, le_antisymm_iff, gshift_le_iff hQa hx hy, gshift_le_iff hQa hy hx]

include hP hQ hQ0 in
theorem gshift_add_iff {x y z : Ord} (hx : GDom a Q x) (hy : GDom a Q y) (hz : GDom a Q z) :
    x + y = z ↔ gshift a Q x + gshift a Q y = gshift a Q z := by
  have hPpos : 0 < a := hQ0.trans hQa
  unfold gshift
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · simp only [hx, hy, hz, if_true]
    constructor
    · intro h; exact absurd h (lt_add_of_pos_right _ hPpos).ne'
    · intro h; exact absurd h (lt_add_of_pos_right _ hQ0).ne'
  · have hz' : z ≠ a := (hz.trans hQa).ne
    simp only [hx, hy, hz', if_true, if_false]
    constructor
    · intro h; rw [← h] at hz
      exact absurd (hz.trans hQa) (not_lt.2 le_self_add)
    · intro h; rw [← h] at hz
      exact absurd hz (not_lt.2 le_self_add)
  · have hy' : y ≠ a := (hy.trans hQa).ne
    simp only [hx, hy', hz, if_true, if_false]
    constructor
    · intro h
      have : y = 0 := by
        have h' : a + y = a + 0 := by rw [h, add_zero]
        exact (add_left_cancel_iff).1 h'
      simp [this]
    · intro h
      have : y = 0 := by
        have h' : Q + y = Q + 0 := by rw [h, add_zero]
        exact (add_left_cancel_iff).1 h'
      simp [this]
  · have hy' : y ≠ a := (hy.trans hQa).ne
    have hz' : z ≠ a := (hz.trans hQa).ne
    simp only [hx, hy', hz', if_true, if_false]
    constructor
    · intro h; rw [← h] at hz
      exact absurd (hz.trans hQa) (not_lt.2 le_self_add)
    · intro h; rw [← h] at hz
      exact absurd hz (not_lt.2 le_self_add)
  · have hx' : x ≠ a := (hx.trans hQa).ne
    simp only [hx', hy, hz, if_true, if_false]
    exact ⟨fun _ => hQ.add_eq_right hx, fun _ => hP.add_eq_right (hx.trans hQa)⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    have hz' : z ≠ a := (hz.trans hQa).ne
    simp only [hx', hy, hz', if_true, if_false]
    rw [hP.add_eq_right (hx.trans hQa), hQ.add_eq_right hx]
    exact ⟨fun h => absurd h.symm hz', fun h => absurd (h ▸ hz) (lt_irrefl _)⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    have hy' : y ≠ a := (hy.trans hQa).ne
    simp only [hx', hy', hz, if_true, if_false]
    have hxy : x + y < Q := hQ hx hy
    exact ⟨fun h => absurd (h ▸ hxy.trans hQa) (lt_irrefl _),
      fun h => absurd (h ▸ hxy) (lt_irrefl _)⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    have hy' : y ≠ a := (hy.trans hQa).ne
    have hz' : z ≠ a := (hz.trans hQa).ne
    simp only [hx', hy', hz', if_false]

include hP hQ in
/-- Row atoms along the shift, for `a < φ(ω,0)`. -/
theorem gshift_row_iff (hR : presents allowed true R) (h1 : allowed 1) (ha : a < veblen ω 0)
    (k : ℕ) {x y : Ord} (hx : GDom a Q x) (hy : GDom a Q y) :
    (allowed k ∧ R k x y) ↔ (allowed k ∧ R k (gshift a Q x) (gshift a Q y)) := by
  refine and_congr_right fun hal => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hR.1, hR.1]; exact gshift_le_iff hQa hx hy
  unfold gshift
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simp only [hx, hy, if_true]
    exact ⟨fun _ => row_refl hR hk hal Q, fun _ => row_refl hR hk hal a⟩
  · have hy' : y ≠ a := (hy.trans hQa).ne
    simp only [hx, hy', if_true, if_false]
    exact ⟨fun h => absurd ((row_le hR hk hal h).trans_lt (hy.trans hQa)) (lt_irrefl _),
      fun h => absurd ((row_le hR hk hal h).trans_lt hy) (lt_irrefl _)⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    simp only [hx', hy, if_true, if_false]
    exact ⟨fun h => absurd h (not_row_principal hR h1 hk hal (hx.trans hQa) hP
        ((hx.trans hQa).trans ha)),
      fun h => absurd h (not_row_principal hR h1 hk hal hx hQ
        ((hx.trans hQa).trans ha))⟩
  · have hx' : x ≠ a := (hx.trans hQa).ne
    have hy' : y ≠ a := (hy.trans hQa).ne
    simp only [hx', hy', if_false]

end Shift

/-- Finitely many values below `ω^β` (`β` limit) lie below some `ω^β'`, `β' < β`. -/
theorem exists_bound_limit {β : Ord} (hβ : IsSuccLimit β) (w : ℕ → Ord) :
    ∀ m : ℕ, ∃ β' < β, ∀ i < m, w i < ω ^ β → w i < ω ^ β'
  | 0 => ⟨0, hβ.bot_lt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => by
    obtain ⟨β', hβ', hM⟩ := exists_bound_limit hβ w m
    by_cases hw : w m < ω ^ β
    · obtain ⟨c, hc', hwc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hβ).1 hw
      refine ⟨max β' c, max_lt hβ' hc', fun i hi hwi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hM i hi hwi).trans_le (opow_le_opow_right omega0_pos (le_max_left _ _))
      · exact hwc.trans_le (opow_le_opow_right omega0_pos (le_max_right _ _))
    · exact ⟨β', hβ', fun i hi hwi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hM i hi hwi
        · exact absurd hwi hw⟩

/-- **Upper half for the successor pattern below `φ(ω,0)`**: `ω^β ≤₁ ω^β + 1` for every
limit `β` with `ω^β < φ(ω, 0)`. -/
theorem reach_succ_of_limit (hR : presents allowed true R) (h1 : allowed 1) {β : Ord}
    (hβ : IsSuccLimit β) (ha : ω ^ β < veblen ω 0) : R 1 (ω ^ β) (ω ^ β + 1) := by
  rw [hR.2 1 one_pos h1]
  refine ⟨le_self_add, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans (lt_add_one _), hn⟩
    · rintro ⟨t, ht, hn⟩
      have hs' : p.inScope (k + n) := by simpa using hs
      obtain ⟨β', hβ', hM⟩ := exists_bound_limit hβ (env k t v) (k + n)
      have hQa : ω ^ β' < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 hβ'
      have hP := isPrincipal_add_omega0_opow β
      have hQ := isPrincipal_add_omega0_opow β'
      have hQ0 : (0 : Ord) < ω ^ β' := opow_pos _ omega0_pos
      have hle : ∀ i < k + n, env k t v i ≤ ω ^ β := by
        intro i hi
        unfold env
        split_ifs with h
        · exact Order.lt_add_one_iff.1 (ht _)
        · exact (hv _ (by omega)).le
      have hd : ∀ i < k + n, GDom (ω ^ β) (ω ^ β') (env k t v i) := by
        intro i hi
        rcases lt_or_eq_of_le (hle i hi) with h | h
        · exact Or.inr (hM i hi h)
        · exact Or.inl h
      set w' := env k (fun j => gshift (ω ^ β) (ω ^ β') (t j)) v with hw'def
      have hw' : ∀ i < k + n, w' i = gshift (ω ^ β) (ω ^ β') (env k t v i) := by
        intro i hi
        rw [hw'def]
        unfold env
        split_ifs with h
        · rfl
        · have hvi := hv (i - k) (by omega)
          simp only [gshift, if_neg hvi.ne]
      refine ⟨fun j => gshift (ω ^ β) (ω ^ β') (t j), fun j => ?_, fun hp => hn ?_⟩
      · have := gshift_lt hQa (hd j (by omega))
        simpa [env] using this
      · refine (eval_transfer (w := env k t v) (w' := w') (fun k' i j hi hj => ?_)
          (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i j l hi hj hl => ?_) p hs').2 hp
        · rw [hw' i hi, hw' j hj]
          exact gshift_row_iff hQa hP hQ hR h1 ha k' (hd i hi) (hd j hj)
        · rw [hw' i hi, hw' j hj]; exact gshift_eq_iff hQa (hd i hi) (hd j hj)
        · rw [hw' i hi, hw' j hj]; exact gshift_le_iff hQa (hd i hi) (hd j hj)
        · rw [hw' i hi, hw' j hj, hw' l hl]
          exact gshift_add_iff hQa hP hQ hQ0 (hd i hi) (hd j hj) (hd l hl)
  | _ :: _ :: _, h => simp at h

/-- The lower half in the same form: a positive point reaching its successor is `ω^β`
with `β` a limit. -/
theorem limit_exponent_of_reach_succ (hR : presents allowed true R) (h1 : allowed 1)
    {a : Ord} (ha : 0 < a) (hr : R 1 a (a + 1)) : ∃ β : Ord, IsSuccLimit β ∧ a = ω ^ β := by
  have hlt : a < a + 1 := lt_add_one a
  have hP := principal_of_reach hR h1 hr hlt
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hP with h0 | ⟨β, rfl⟩
  · exact absurd h0 ha.ne'
  refine ⟨β, ?_, rfl⟩
  rcases zero_or_succ_or_isSuccLimit β with h | ⟨δ, rfl⟩ | h
  · subst h
    exact absurd (by simp) (not_succ_of_reach hR h1 hr hlt 0)
  · have h2 := mul_omega0_lt_of_reach hR h1 hr hlt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_succ δ))
    rw [← opow_succ] at h2
    exact absurd h2 (lt_irrefl _)
  · exact h

/-- **Characterization below `φ(ω,0)`**: for `0 < a < φ(ω,0)`,
`a ≤₁ a + 1 ↔ a = ω^β` with `β` a limit. -/
theorem reach_succ_iff (hR : presents allowed true R) (h1 : allowed 1) {a : Ord}
    (ha : 0 < a) (ha' : a < veblen ω 0) :
    R 1 a (a + 1) ↔ ∃ β : Ord, IsSuccLimit β ∧ a = ω ^ β := by
  constructor
  · exact limit_exponent_of_reach_succ hR h1 ha
  · rintro ⟨β, hβ, rfl⟩
    exact reach_succ_of_limit hR h1 hβ ha'

/-- The `≤₁`-successors of `ω^ω` are exactly `ω^ω` and `ω^ω + 1`. -/
theorem reach_omega_pow_omega_iff (hR : presents allowed true R) (h1 : allowed 1) (c : Ord) :
    R 1 (ω ^ ω) c ↔ ω ^ ω ≤ c ∧ c ≤ ω ^ ω + 1 := by
  constructor
  · intro h
    refine ⟨row_le hR one_pos h1 h, not_lt.1 fun hc => ?_⟩
    -- `∃ x y, x + 1 = y ∧ R 1 x y` (parameter `1`), witnessed by `ω^ω, ω^ω + 1 < c`.
    have h1w : (1 : Ord) < ω ^ ω := by
      simp
    obtain ⟨t', ht', he⟩ := pull hR h1 h 2 1 (.conj (.add 0 2 1) (.row 1 0 1))
      (by simp [Matrix.inScope]) (fun _ => 1) (by intro i hi; exact h1w)
      (fun i => if i.val = 0 then ω ^ ω else ω ^ ω + 1)
      (by
        intro i
        by_cases hi : (i : ℕ) = 0
        · simp only [hi, if_true]; exact (lt_add_one _).trans hc
        · simp only [hi, if_false]; exact hc)
      (by
        simp only [Matrix.eval, env]
        refine ⟨⟨trivial, by simp⟩, h1, ?_⟩
        simpa using reach_omega_pow_omega_succ hR h1)
    simp only [Matrix.eval, env] at he
    obtain ⟨⟨_, hadd⟩, _, hrow⟩ := he
    simp at hadd hrow
    have := eq_of_reach_small hR h1 (ht' _) hrow
    rw [← hadd] at this
    exact absurd this (lt_add_one _).ne
  · rintro ⟨h1', h2'⟩
    rcases lt_or_eq_of_le h2' with h | h
    · have : c = ω ^ ω := le_antisymm (Order.lt_add_one_iff.1 h) h1'
      subst this; exact row_refl hR one_pos h1 _
    · subst h; exact reach_omega_pow_omega_succ hR h1

end LogicUnity.Lanes.OpusA3

#print axioms LogicUnity.Lanes.OpusA3.not_row_principal
#print axioms LogicUnity.Lanes.OpusA3.reach_succ_of_limit
#print axioms LogicUnity.Lanes.OpusA3.limit_exponent_of_reach_succ
#print axioms LogicUnity.Lanes.OpusA3.reach_succ_iff
#print axioms LogicUnity.Lanes.OpusA3.reach_omega_pow_omega_iff
