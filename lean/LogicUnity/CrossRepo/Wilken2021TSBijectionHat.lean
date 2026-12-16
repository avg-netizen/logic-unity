import LogicUnity.CrossRepo.Wilken2021TSBijectionMono
/-!
# W17 — Lemma 3.31 of Wilken 2021 (`β̂ ≤ α̂` and `λτ_α < α̂`)

`α̂ = hatOp τ α = min {γ ∈ M_{>α} | ts_α(γ) = (γ), µτ_α < γ}` (Def. 3.30, W15's `hatOp`).

* `single_above_mu`: if `γ ∈ M` has `ts_α(γ) = (γ)` then `γ > µ^α_π` for every epsilon `π ∈ (α, γ)`
  (else W16's laminarity lemma `tsBase_prefix_of_mu` makes `ts_α(π)` a proper prefix of `ts_α(γ)`).
* `lemma_3_31_1`: for `β ∈ E ∩ (α, µτ_α]`, `α̂` itself lies in the defining set of `β̂` (base `α`), so
  `β̂ ≤ α̂`. W14's `muBase_between` makes the base of `β̂` irrelevant (`hatOp_base_indep`).
* `lemma_3_31_2`: `λτ_α = α·(x+k) + ζ` with `x + k ≤ µτ_α < α̂` (W8's `mu_normal`) and `ζ < α`, so
  multiplicative closure of `α̂ ∈ M` gives `λτ_α < α̂`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b g p : TSOrd}

private theorem epsP₄ (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

private theorem multP₄ (ha : IsEps a) (m : IsMultPrincipal g) (ag : a < g) : IsAddPrincipal g := by
  refine ⟨isPrincipal_add_of_isPrincipal_mul m.1 (ne_of_gt ?_), m.2.ne_bot⟩
  simpa [one_add_one_eq_two] using (Order.succ_le_of_lt (one_lt_of_eps ha)).trans_lt ag

/-- A multiplicative principal with trivial `ts_α` lies above `µ^α_π` for each epsilon `π` between. -/
theorem single_above_mu (ha : IsE1 a) (pg : IsAddPrincipal g) (mg : IsMultPrincipal g)
    (gu : g < infOp a) (s : tsBase a g = [g]) (ep : IsEps p) (ap : a < p) (pg' : p < g) :
    muBase a p < g := by
  by_contra k
  rw [not_lt] at k
  obtain ⟨v, vn, ve, _⟩ := tsBase_prefix_of_mu ha ep ap g pg' pg mg gu k
  obtain ⟨y, w, E, _⟩ := tsBase_head_ge ha (epsP₄ ep) ap.le (pg'.trans gu)
  rw [s, E, List.cons_append] at ve
  have h3 : ([] : List TSOrd) = w ++ v := (List.cons.inj ve).2
  exact vn (List.append_eq_nil_iff.mp h3.symm).2

/-- `β̂` does not depend on the base below `α` (`muBase_between`). -/
theorem hatOp_base_indep (ht : IsE1 t) (ha : IsEps a) (hb : IsEps b) (lo : t < a) (ab : a < b)
    (bu : b < infOp t) : hatOp t b = hatOp a b := by
  unfold hatOp hatSet
  rw [muBase_between ht ha hb lo ab bu]

/-- **Lemma 3.31(1)** (3.17 of [17]): `β̂ ≤ α̂` for `β ∈ E ∩ (α, µτ_α]`, `β̂` taken in base `α`. -/
theorem lemma_3_31_1 (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t)
    (hb : IsEps b) (ab : a < b) (bm : b ≤ muBase t a) : hatOp a b ≤ hatOp t a := by
  obtain ⟨⟨M, aH, sH, mH⟩, Hle⟩ := hatOp_spec ht ha lo hi
  have hA : IsE1 a := .inr ha
  have hB : IsE1 b := .inr hb
  have bH : b < hatOp t a := bm.trans_lt mH
  have bu : b < infOp a := bm.trans_lt (evalMuBounds ht ha lo hi).2
  have inf : infOp b = infOp a := infOp_eq_of_mem_Ico hA hB ab.le bu
  have pH := multP₄ ha M aH
  apply csInf_le' (s := hatSet a b)
  rcases Hle.eq_or_lt with E | Hu
  · refine ⟨M, bH, ?_, ?_⟩
    · rw [E, ← inf]; exact tsBase_inf _ hB
    · rw [E, ← inf]; exact (evalMuBounds hA hb ab bu).2
  · have Hu' : hatOp t a < infOp b := inf ▸ Hu
    refine ⟨M, bH, ?_, single_above_mu hA pH M Hu sH hb ab bH⟩
    rw [tsBase_mult hB M bH Hu', tsMult]
    rw [dif_neg]
    intro k
    obtain ⟨_, c, lt, ep, gt⟩ := tsIndex_parent hB pH bH Hu' k.1
    have pu : loc (baseΩ b) (hatOp t a) (tsIndex b (hatOp t a)) < infOp a := lt.trans Hu
    rw [← muBase_between hA hb ep ab gt pu] at c
    exact absurd c (not_le.mpr (single_above_mu hA pH M Hu sH ep (ab.trans gt) lt))

/-- **Lemma 3.31(2)** (3.17 of [17]): `λτ_α < α̂`. -/
theorem lemma_3_31_2 (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t) :
    lambdaOp (baseΩ t) (baseΩ a) a < hatOp t a := by
  obtain ⟨⟨M, aH, _, mH⟩, _⟩ := hatOp_spec ht ha lo hi
  have L := baseLadder ht
  have hA : IsE1 a := .inr ha
  have MA := baseLadder hA
  have h := evalTheta ht (epsP₄ ha) lo.le hi
  obtain ⟨hs, _, eq⟩ := h.spec L
  have d : argD (baseΩ t) a ≠ 0 := by
    have bound := (thetaLim_epsilon_iff L (m := 0) hs).mp (by rw [eq]; exact ⟨ha, lo⟩)
    intro hd
    have e := lvl_add_mod0 (Ω := baseΩ t) (arg0 (baseΩ t) a)
    unfold argD at hd
    rw [hd, zero_add] at e
    exact bound.not_gt (e ▸ mod_lt _ (L.pos 1).ne')
  obtain ⟨x, k, _, _, hι, hμ⟩ := mu_normal L MA (baseΩ_zero a) h d
  rw [lambdaOp_of_eps d, hι]
  have xk : x + ↑k < hatOp t a := by
    have le : x + ↑k ≤ muBase t a := by
      unfold muBase
      rw [hμ]
      exact (add_le_add le_rfl (by exact_mod_cast Nat.le_add_right k _)).trans
        (right_le_opow _ one_lt_omega0)
    exact le.trans_lt mH
  have m1 : a * (x + ↑k) < hatOp t a := M.1 aH xk
  have z : zetaDeg (baseΩ t) a < hatOp t a :=
    ((zetaDeg_le_argE (Ω := baseΩ t) a).trans_lt (argE_lt_self L h)).trans aH
  exact (multP₄ ha M aH).1 m1 z

/-- **Lemma 3.31** (3.17 of [17]), both clauses. -/
theorem lemma_3_31 (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t) :
    (∀ b, IsEps b → a < b → b ≤ muBase t a → hatOp a b ≤ hatOp t a ∧ hatOp t b ≤ hatOp t a) ∧
    lambdaOp (baseΩ t) (baseΩ a) a < hatOp t a := by
  refine ⟨fun b hb ab bm => ?_, lemma_3_31_2 ht ha lo hi⟩
  have k := lemma_3_31_1 ht ha lo hi hb ab bm
  have bu : b < infOp t := bm.trans_lt ((evalMuBounds ht ha lo hi).2.trans_le
    (infOp_eq_of_mem_Ico ht (.inr ha) lo.le hi).le)
  exact ⟨k, by rw [hatOp_base_indep ht ha hb lo ab bu]; exact k⟩

#print axioms single_above_mu
#print axioms hatOp_base_indep
#print axioms lemma_3_31_1
#print axioms lemma_3_31_2
#print axioms lemma_3_31
end LogicUnity.CrossRepo.Wilken2021
