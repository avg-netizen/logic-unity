import LogicUnity.Lanes.OpusA.ReachGamma
import LogicUnity.Lanes.OpusA.ReachOmega

/-!
# LogicUnity.Lanes.OpusA.ReachGammaJ

The gadget row `top = b + a·j` of notes A-R36 §5 for every `j`, generically over a normal
base `f`: write `V o = veblenWith f o`.  If every point `u` with a partner (`u < v`,
`v ≤₁ v + u`, `v + u ≤ W`, `u ≤₁ W`) lies in the range of `V 1` (`LevelJ R f 1`), then
for every `j ≥ 1`, a point with a partner and `v + u·j ≤ W`, `u ≤₁ W`, lies in the range of
`V j` (`levelJ_all`).  For `f = f₁` (`V 1 = Γ`) the hypothesis is `ReachGamma`'s
`mem_range_gamma_of_partner`; see `BridgeGamma.bridge_gadget_row`.
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order

variable {allowed : ℕ → Prop} {R : Rows}

/-- The reflection step with a partner and `m + 1` copies of the point. -/
theorem pull_gammaJ (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    {x c v W L ν : Ord} (hxc : R 1 x c) (hxv : x < v) (hv : R 1 v (v + x))
    (hvW : v + x * ((m + 1 : ℕ) : Ord) ≤ W) (hc : W + ν < c) (hL : L < x) (hν : ν < x) :
    ∃ u v' w', u < x ∧ L < u ∧ ν ≤ u ∧ u < v' ∧ R 1 v' (v' + u) ∧
      v' + u * ((m + 1 : ℕ) : Ord) ≤ w' ∧ R 1 u (w' + ν) := by
  have hww : W ≤ W + ν := le_self_add
  have hvle : v ≤ W := le_self_add.trans hvW
  have hxW : x ≤ W + ν := hxv.le.trans (hvle.trans hww)
  have hxx : R 1 x (W + ν) := row1_mono hR h1 hxc hxW hc.le
  set K := m + 5 with hK
  let p : Matrix := .conj (.neg (.le 0 K)) (.conj (.le (K + 1) 0) (.conj (.neg (.le 1 0))
    (.conj (.add 1 0 2) (.conj (.row 1 1 2) (.conj (chainN 2 0 m) (.conj (.le (m + 2) (m + 3))
      (.conj (.add (m + 3) (K + 1) (m + 4)) (.row 1 0 (m + 4)))))))))
  have hs : p.inScope (K + 2) := by
    simp only [p, Matrix.inScope]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩,
      chainN_inScope 2 0 m _ (by omega) (by omega) (by omega),
      ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  let pv : ℕ → Ord := fun i => if i = 0 then L else ν
  let Wf : ℕ → Ord := fun n =>
    if n = 0 then x else if n = 1 then v else if n ≤ m + 2 then v + x * ((n - 1 : ℕ) : Ord) else
    if n = m + 3 then W else W + ν
  let t : Fin K → Ord := fun i => Wf i.val
  have henv : ∀ n (hn : n < K), env K t pv n = Wf n := fun n hn => by rw [env_lt hn]
  have hv0 : ∀ t : Fin K → Ord, env K t pv K = L := fun t => by
    have := env_add K t pv 0; simpa [pv] using this
  have hv1 : ∀ t : Fin K → Ord, env K t pv (K + 1) = ν := fun t => by
    have := env_add K t pv 1; simpa [pv] using this
  have hs_le : ∀ n, n ≤ m + 1 → v + x * ((n : ℕ) : Ord) ≤ W := fun n hn =>
    (add_le_add_iff_left v).2 (mul_le_mul_left' (by exact_mod_cast hn) x) |>.trans hvW
  have ht : ∀ i, t i < c := by
    intro i
    simp only [t, Wf]
    split_ifs with h0 h1' h2 h3
    · exact lt_of_le_of_lt hxW hc
    · exact lt_of_le_of_lt (hvle.trans hww) hc
    · exact lt_of_le_of_lt ((hs_le _ (by omega)).trans hww) hc
    · exact lt_of_le_of_lt hww hc
    · exact hc
  have h0 : env K t pv 0 = x := by rw [henv 0 (by omega)]; simp [Wf]
  have h1v : env K t pv 1 = v := by rw [henv 1 (by omega)]; simp [Wf]
  have hsv : ∀ i, i ≤ m → env K t pv (2 + i) = v + x * ((i + 1 : ℕ) : Ord) := by
    intro i hi
    rw [henv _ (by omega)]
    simp only [Wf]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 3; omega
  have hw3 : env K t pv (m + 3) = W := by
    rw [henv _ (by omega)]; simp only [Wf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have hw4 : env K t pv (m + 4) = W + ν := by
    rw [henv _ (by omega)]; simp only [Wf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hp : p.eval R allowed true (env K t pv) := by
    simp only [p, Matrix.eval]
    have hs2 := hsv 0 (by omega)
    simp only [add_zero, zero_add, Nat.cast_one, mul_one] at hs2
    refine ⟨?_, ?_, ?_, ⟨trivial, ?_⟩, ⟨h1, ?_⟩, ?_, ?_, ⟨trivial, ?_⟩, h1, ?_⟩
    · rw [h0, hv0]; exact not_le.2 hL
    · rw [h0, hv1]; exact hν.le
    · rw [h0, h1v]; exact not_le.2 hxv
    · rw [h1v, h0, hs2]
    · rw [h1v, hs2]; exact hv
    · rw [chainN_eval]
      intro i hi
      rw [hsv i hi.le, h0, show 2 + i + 1 = 2 + (i + 1) by omega, hsv (i + 1) hi, add_assoc,
        ← mul_add_one, ← Nat.cast_succ]
    · rw [show m + 2 = 2 + m by omega, hsv m le_rfl, hw3]; exact hvW
    · rw [hw3, hv1, hw4]
    · rw [h0, hw4]; exact hxx
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc K 2 p hs pv
    (by intro i hi; rcases i with _ | _ | i <;> simp_all [pv]) t ht hp
  simp only [p, Matrix.eval] at he
  obtain ⟨hg, hl, huv, ⟨-, hs'⟩, ⟨-, hrv⟩, hch, hsw, ⟨-, ht4⟩, -, hr⟩ := he
  rw [chainN_eval] at hch
  have hmul := chainN_mul 2 0 _ m hch m le_rfl
  rw [hv0] at hg
  rw [hv1] at hl ht4
  refine ⟨env K t' pv 0, env K t' pv 1, env K t' pv (m + 3), ?_, not_le.1 hg, hl, not_le.1 huv,
    ?_, ?_, ?_⟩
  · rw [env_lt (by omega)]; exact ht' _
  · rw [hs']; exact hrv
  · rw [show m + 2 = 2 + m by omega, hmul, ← hs', add_assoc] at hsw
    convert hsw using 2
    rw [← mul_one_add]; congr 1; exact_mod_cast (Nat.add_comm m 1)
  · rw [ht4]; exact hr

/-- The statement at level `j` over the base `f`. -/
def LevelJ (R : Rows) (f : Ord → Ord) (j : ℕ) : Prop :=
  ∀ u v W : Ord, 0 < u → u < v → R 1 v (v + u) → v + u * ((j : ℕ) : Ord) ≤ W → R 1 u W →
    ∃ ζ, veblenWith f ((j : ℕ) : Ord) ζ = u

theorem levelJ_closure (hR : presents allowed true R) (h1 : allowed 1) {f : Ord → Ord}
    (hf : IsNormal f) (m : ℕ) (hIH : LevelJ R f (m + 1)) :
    ∀ ν x W : Ord, (∃ v, x < v ∧ R 1 v (v + x) ∧ v + x * ((m + 1 : ℕ) : Ord) ≤ W) →
      R 1 x (W + ν) → ν ≤ x →
      ∀ ν' < ν, ∀ η, veblenWith f ((m + 1 : ℕ) : Ord) η < x →
        veblenWith f ((m + 1 : ℕ) : Ord) (η + ω ^ ν') < x := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro x W ⟨v, hxv, hv, hvW⟩ hx hνx ν' hν' η hη
  obtain ⟨u, v', w', hux, hLu, hνu, huv', hv', hv'w', hu⟩ := pull_gammaJ hR h1 m hx hxv hv hvW
    ((add_lt_add_iff_left _).2 hν') hη (lt_of_lt_of_le hν' hνx)
  have hu0 : 0 < u := lt_of_le_of_lt (by simp) hLu
  obtain ⟨ζ, rfl⟩ := hIH _ v' w' hu0 huv' hv' hv'w'
    (row1_mono hR h1 hu (huv'.le.trans (le_self_add.trans hv'w')) le_self_add)
  by_cases h0 : ν' = 0
  · subst h0
    rw [opow_zero]
    have : η < ζ := (veblenWith_lt_veblenWith_iff_right hf).1 hLu
    exact lt_of_le_of_lt ((veblenWith_le_veblenWith_iff_right hf).2
      (Order.add_one_le_of_lt this)) hux
  · exact lt_of_le_of_lt (normal_closure_le (isNormal_veblenWith hf _) h0
      (ih ν' hν' _ w' ⟨v', huv', hv', hv'w'⟩ hu hνu) hLu) hux

theorem levelJ_succ (hR : presents allowed true R) (h1 : allowed 1) {f : Ord → Ord}
    (hf : IsNormal f) (m : ℕ) (hIH : LevelJ R f (m + 1)) : LevelJ R f (m + 2) := by
  intro u v W hu huv hv hvW h
  set W0 := v + u * ((m + 1 : ℕ) : Ord) with hW0
  have hW0u : W0 + u = v + u * ((m + 2 : ℕ) : Ord) := by
    rw [hW0, add_assoc, ← mul_add_one, show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_succ]
    push_cast; rfl
  have huW0 : u < W0 := lt_of_lt_of_le huv le_self_add
  have hr : R 1 u (W0 + u) :=
    row1_mono hR h1 h (huW0.le.trans le_self_add) (by rw [hW0u]; exact hvW)
  have hlim := isSuccLimit_of_reach hR h1 hr (lt_of_lt_of_le huW0 le_self_add) hu
  have hQ : ∃ v', u < v' ∧ R 1 v' (v' + u) ∧ v' + u * ((m + 1 : ℕ) : Ord) ≤ W0 :=
    ⟨v, huv, hv, le_rfl⟩
  have hstart : veblenWith f ((m + 1 : ℕ) : Ord) 0 < u := by
    obtain ⟨u', v', w', hu'u, hu'0, -, hu'v', hv', hv'w', hu'⟩ :=
      pull_gammaJ hR h1 m (ν := 0) (L := 0) hr huv hv le_rfl
        (by rw [add_zero]; exact lt_add_of_pos_right _ hu) hu hu
    rw [add_zero] at hu'
    obtain ⟨ζ, rfl⟩ := hIH _ v' w' hu'0 hu'v' hv' hv'w' hu'
    exact lt_of_le_of_lt ((veblenWith_le_veblenWith_iff_right hf).2 (by simp)) hu'u
  have hfix : veblenWith f ((m + 1 : ℕ) : Ord) u = u := by
    refine le_antisymm ?_ (right_le_veblenWith hf _ _)
    rw [(isNormal_veblenWith hf _).le_iff_forall_le hlim]
    intro ξ hξ
    have hξ1 : ξ + 1 < u := hlim.add_one_lt hξ
    have hr' : R 1 u (W0 + (ξ + 1)) :=
      row1_mono hR h1 hr (huW0.le.trans le_self_add) ((add_le_add_iff_left _).2 hξ1.le)
    have := levelJ_closure hR h1 hf m hIH (ξ + 1) u W0 hQ hr' hξ1.le ξ (lt_add_one ξ) 0 hstart
    rw [zero_add] at this
    exact ((veblenWith_le_veblenWith_iff_right hf).2 (right_le_opow ξ one_lt_omega0)).trans
      this.le
  have hne : ((m + 2 : ℕ) : Ord) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have : u ∈ Set.range (veblenWith f ((m + 2 : ℕ) : Ord)) := by
    rw [mem_range_veblenWith hf hne]
    intro b hb
    rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_succ, Order.lt_add_one_iff] at hb
    exact veblenWith_eq_self_of_le hf hb hfix
  exact this

theorem levelJ_all (hR : presents allowed true R) (h1 : allowed 1) {f : Ord → Ord}
    (hf : IsNormal f) (hbase : LevelJ R f 1) : ∀ m : ℕ, LevelJ R f (m + 1)
  | 0 => hbase
  | m + 1 => levelJ_succ hR h1 hf m (levelJ_all hR h1 hf hbase m)

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.pull_gammaJ
#print axioms LogicUnity.Lanes.OpusA.levelJ_all
