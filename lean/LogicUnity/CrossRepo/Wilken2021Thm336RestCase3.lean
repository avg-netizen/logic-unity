import LogicUnity.CrossRepo.Wilken2021Thm336RestSk
/-!
# W19 — Def. 3.35 case 3 is inverted by `ts` (Thm. 3.20 case 3 of [59])

Let `α⌢β ∈ λ-TS`, `β =MNF β₁·β₂·…·β_k`, `k > 1`, `β₁ ∈ E_{>αₙ}`, `β₂ ≤ µ_{β₁}`. Then
`o(α⌢β) = o(h_{β₂}(α⌢β₁))·β'` with `h_{β₂}(α⌢β₁) = α⌢sk_{β₂}(β₁)`. Here:

* `core_case3_ts`: `α⌢sk_{β₂}(β₁) ∈ λ-TS` (from `skAt_tracking` and `lift_tracking`).
* `case3_join_base` (the `tsτ` level): if `tsτ(x) = c⌢sk_{β₂}(β₁)` then `tsτ(x·β') = c⌢(β)`.
  - `β₂` is the last factor of `x` (`case3_dvd`, from Lemma 3.21(2) and the truncation).
  - Def. 3.20.2.1 is excluded by the maximality of `sk` (`skAt_last`).
  - In the scan of Def. 3.20.2.2 every `δ_{j+1}` rejects (`skAt_reject`), and `β₁` accepts with
    candidate `β₁·β₂ ≤ β ≤ µ_{αₙ}`.
  - The later factors `β₃,…` merge into the last entry, as in case 2.
* `ts_main_branch_long`: branch identification when the tail has length `≥ 2`.
* `core_case3`: the case-3 component of `CoreRest`, on all of `λ-TS`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t x : TSOrd}

private theorem powlog₁₉ {y : TSOrd} (p : IsAddPrincipal y) : ω ^ log ω y = y := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem endDvd₁₉ {q a x y : TSOrd} (p : IsAddPrincipal q) (d : q ∣ a)
    (g : IsLastSplit x y a) : q ∣ y := by
  apply principal_dvd_of_le p.1 p.2 g.2.1 g.2.2.1
  by_contra! l
  have X : x < a := by rw [g.1]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr g.2.2.1)
  have h : q * (x/q) < a := (le_self_add.trans (div_add_mod x q).le).trans_lt X
  have k := dvd_add_le (show q ∣ q * (x/q) from dvd_mul_right _ _) d h
  have v := add_lt_add_right (p.1 (Ordinal.mod_lt x p.2) l) (q * (x/q))
  rw [← add_assoc, div_add_mod, ← g.1] at v
  exact not_lt_of_ge k v

private theorem mul_lt_mult {I u v : TSOrd} (m : IsMultPrincipal I) (hu : u < I) (hv : v < I) :
    u * v < I := by
  have k : u * v < I := m.1 hu hv
  exact k

private theorem le_mul_of_principal {u v : TSOrd} (pv : IsAddPrincipal v) : u ≤ u * v := by
  have k : u * 1 ≤ u * v := mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr pv.2) zero_le
  rwa [mul_one] at k

/-! ### The `tsτ` level -/

/-- **`β` is a last factor of `x`** when `tsτ(x)` ends in a truncation `µ_P·β`. -/
theorem case3_dvd (ht : IsE1 t) (px : IsAddPrincipal x) (tx : t ≤ x) (xu : x < infOp t)
    (x1 : 1 < x) {b P : TSOrd} {r : List TSOrd} (E : tsBase t x = r ++ [skimNext t b P])
    (mb : IsMultPrincipal b) (pb : IsAddPrincipal b) : log ω b ∣ log ω x := by
  have L0 : log ω x ≠ 0 := by
    intro z; have Y := powlog₁₉ px; rw [z, opow_zero] at Y; exact x1.ne Y
  obtain ⟨⟨w, q⟩, S⟩ := exists_lastSplit _ L0
  obtain ⟨r', z, Ez, _, _, _, w', S'⟩ := (lemma_3_21_full ht px tx xu).2.2.1 w q S
  rw [E] at Ez
  obtain ⟨_, hz⟩ := List.append_singleton_inj.mp Ez
  subst hz
  obtain ⟨pq, q0⟩ := log_factor_principal mb pb
  have dz : log ω b ∣ log ω (skimNext t b P) := by
    unfold skimNext
    rw [truncMNF_eq]
    exact dvd_log_prod pq q0 _ (truncList_mnf _ _)
      (fun y hy => by rw [powlog₁₉ pb]; exact truncList_ge _ _ y hy)
  have dq := endDvd₁₉ ⟨pq, q0⟩ dz S'
  rw [S.1]
  exact dvd_add (dvd_trans dq S.2.2.2) dq

/-- The bottom of the scan of Def. 3.20.2.2: the candidate `[v·y]` at `v` is accepted. -/
theorem tsInsertRev_accept {c : List TSOrd} {v y : TSOrd} (h : y ≤ v)
    (hc : c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ v * y ≤ muBase t a) :
    tsInsertRev t y (v :: c.reverse) = c ++ [v * y] := by
  rcases hc with rfl | ⟨c', a, rfl, hm⟩
  · show tsCandidate v y = [] ++ [v * y]
    rw [tsCandidate_ge h]; rfl
  · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      tsInsertRev_cons_cons, tsCandidate_ge h, if_pos (by simpa using hm)]
    simp

/-- The first factor `β₂` after `sk_{β₂}(β₁)`: `tsτ(x·β₂) = c⌢(β₁·β₂)`. -/
theorem case3_step1 (ht : IsE1 t) (px : IsAddPrincipal x) (tx : t < x) {c : List TSOrd}
    {b1 b2 : TSOrd} (E : tsBase t x = c ++ skAt t b2 b1) (G : SkGuard t b2 b1)
    (m2 : IsMultPrincipal b2) (p2 : IsAddPrincipal b2) (h21 : b2 ≤ b1)
    (dx : log ω b2 ∣ log ω x) (u : x * b2 < infOp t)
    (hc : c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ b1 * b2 ≤ muBase t a) :
    tsBase t (x * b2) = c ++ [b1 * b2] := by
  obtain ⟨L, P, r, eS, _, _, nm⟩ := skAt_last m2 b1 G
  obtain ⟨pq, q0⟩ := log_factor_principal m2 p2
  have F := tsBase_mul_factor ht px tx pq q0 dx (by rw [powlog₁₉ p2]; exact u)
  rw [powlog₁₉ p2] at F
  rw [F, E]
  have rev : (c ++ skAt t b2 b1).reverse = L :: P :: (r ++ c.reverse) := by
    rw [List.reverse_append, eS]; rfl
  rw [tsJoin_neg rev (by simp only [List.headD_cons]; exact nm)]
  have e2 : L :: P :: (r ++ c.reverse) = (skAt t b2 b1).reverse ++ c.reverse := by
    rw [eS]; rfl
  rw [e2, skAt_reject m2]
  exact tsInsertRev_accept h21 hc

/-- A later factor `y ≤ π` merges into a non-epsilon last entry `π`: `tsτ(ξ·y) = c⌢(π·y)`. -/
theorem case3_later (ht : IsE1 t) {ξ : TSOrd} (pξ : IsAddPrincipal ξ) (tξ : t < ξ)
    {c : List TSOrd} {π y : TSOrd} (E : tsBase t ξ = c ++ [π]) (nπ : ¬ IsEps π) (yπ : y ≤ π)
    (my : IsMultPrincipal y) (py : IsAddPrincipal y) (d : log ω y ∣ log ω ξ)
    (u : ξ * y < infOp t) (hc : c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ π * y ≤ muBase t a) :
    tsBase t (ξ * y) = c ++ [π * y] := by
  obtain ⟨pq, q0⟩ := log_factor_principal my py
  have F := tsBase_mul_factor ht pξ tξ pq q0 d (by rw [powlog₁₉ py]; exact u)
  rw [powlog₁₉ py] at F
  rw [F, E]
  have rev : (c ++ [π]).reverse = π :: c.reverse := by simp
  rw [tsJoin_neg rev (fun h => nπ h.1)]
  exact tsInsertRev_accept yπ hc

/-- **Def. 3.35 case 3 inverted at the level of `tsτ`**: if `tsτ(x) = c⌢sk_{β₂}(β₁)`, then
`tsτ(x·β₂⋯β_k) = c⌢(β₁·β₂⋯β_k)`, provided `β₁·β₂⋯β_k ≤ µ_{c_last}` (or `c = ()`). -/
theorem case3_join_base (ht : IsE1 t) (px : IsAddPrincipal x) (tx : t < x) (xu : x < infOp t)
    {c : List TSOrd} {b1 b2 : TSOrd} (E : tsBase t x = c ++ skAt t b2 b1)
    (G : SkGuard t b2 b1) :
    ∀ g : List TSOrd, InMNF (b1 :: b2 :: g) → b1 * (b2 :: g).prod < infOp t →
      (c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ b1 * (b2 :: g).prod ≤ muBase t a) →
      tsBase t (x * (b2 :: g).prod) = c ++ [b1 * (b2 :: g).prod] := by
  have x1 : 1 < x := lt_of_le_of_lt (ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)) tx
  have mI : IsMultPrincipal (infOp t) := epsMult₁₉ (opow_infOp ht)
  intro g
  induction g using List.reverseRecOn with
  | nil =>
    intro hg u hc
    obtain ⟨m2, p2⟩ := hg.2 b2 (by simp)
    have h21 : b2 ≤ b1 := (List.pairwise_cons.mp hg.1).1 b2 (by simp)
    obtain ⟨L, P, r, eS, hL, _, _⟩ := skAt_last m2 b1 G
    have E' : tsBase t x = (c ++ r.reverse ++ [P]) ++ [skimNext t b2 P] := by
      rw [E, ← hL, ← List.reverse_reverse (skAt t b2 b1), eS]; simp
    have dx := case3_dvd ht px tx.le xu x1 E' m2 p2
    simp only [List.prod_cons, List.prod_nil, mul_one] at u hc ⊢
    have b2u : b2 < infOp t := (h21.trans (le_mul_of_principal p2)).trans_lt u
    exact case3_step1 ht px tx E G m2 p2 h21 dx (mul_lt_mult mI xu b2u) hc
  | append_singleton g y ih =>
    intro hg u hc
    have sub : (b1 :: b2 :: g).Sublist (b1 :: b2 :: (g ++ [y])) := by
      simp only [List.cons_sublist_cons]; exact List.sublist_append_left _ _
    have hg' := inMNF_sublist hg sub
    set Q := (b2 :: g).prod with hQ
    have eprod : (b2 :: (g ++ [y])).prod = Q * y := by
      rw [hQ]; simp [List.prod_append, mul_assoc]
    obtain ⟨my, py⟩ := hg.2 y (by simp)
    have pQ' : IsAddPrincipal Q := by
      rw [hQ]; exact mnf_prod_principal (inMNF_sublist hg' (List.sublist_cons_self b1 _))
    rw [eprod] at u hc ⊢
    have le1 : b1 * Q ≤ b1 * Q * y := le_mul_of_principal py
    have IH := ih hg' (le1.trans_lt (by rwa [mul_assoc])) (hc.imp id (fun ⟨c', a, e, h⟩ =>
      ⟨c', a, e, le1.trans (by rwa [mul_assoc])⟩))
    have pξ : IsAddPrincipal (x * Q) := eval_mul_principal px pQ'
    have tξ : t < x * Q := tx.trans_le (le_mul_of_principal pQ')
    have pb1 := (hg.2 b1 (by simp)).2
    have yb2 : y ≤ b2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hg.1).2).1 y (by simp)
    have h21 : b2 ≤ b1 := (List.pairwise_cons.mp hg.1).1 b2 (by simp)
    -- `β₁·Q` is not an epsilon (MNF uniqueness)
    have nπ : ¬ IsEps (b1 * Q) := by
      intro eπ
      have e := mnf_unique hg' (show InMNF [b1 * Q] from
        ⟨List.pairwise_singleton _ _, by simpa using And.intro (epsMult₁₉ eπ) (epsP₁₉ eπ)⟩)
        (by simp [hQ])
      simp at e
    have yπ : y ≤ b1 * Q :=
      yb2.trans (h21.trans (le_mul_of_principal pQ'))
    -- divisibility
    obtain ⟨m2, p2⟩ := hg.2 b2 (by simp)
    obtain ⟨L, P, r, eS, hL, _, _⟩ := skAt_last m2 b1 G
    have E' : tsBase t x = (c ++ r.reverse ++ [P]) ++ [skimNext t b2 P] := by
      rw [E, ← hL, ← List.reverse_reverse (skAt t b2 b1), eS]; simp
    have dx := case3_dvd ht px tx.le xu x1 E' m2 p2
    obtain ⟨pq, q0⟩ := log_factor_principal my py
    obtain ⟨pq2, q02⟩ := log_factor_principal m2 p2
    have dy2 : log ω y ∣ log ω b2 :=
      principal_dvd_of_le pq q0 pq2 q02 (log_mono_right _ yb2)
    have dQ : log ω y ∣ log ω Q := by
      rw [hQ]
      refine dvd_log_prod pq q0 _ (inMNF_sublist hg' (List.sublist_cons_self b1 _)) ?_
      intro z hz
      rw [powlog₁₉ py]
      have k := (List.pairwise_cons.mp hg.1).2
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact yb2
      · exact (List.pairwise_append.mp (List.pairwise_cons.mp k).2).2.2 z h y (by simp)
    have d : log ω y ∣ log ω (x * Q) := by
      rw [← powlog₁₉ px, ← powlog₁₉ pQ', ← opow_add, log_opow one_lt_omega0]
      exact dvd_add (dvd_trans dy2 dx) dQ
    have bound : b1 * Q * y < infOp t := by rwa [mul_assoc]
    have Qb : Q ≤ b1 * Q := by
      simpa using mul_le_mul_of_nonneg_right (Order.one_le_iff_ne_zero.mpr pb1.2) (zero_le (a := Q))
    have uξ : x * Q * y < infOp t :=
      mul_lt_mult mI (mul_lt_mult mI xu ((Qb.trans le1).trans_lt bound))
        ((yπ.trans le1).trans_lt bound)
    have K := case3_later ht pξ tξ IH nπ yπ my py d uξ (hc.imp id (fun ⟨c', a, e, h⟩ =>
      ⟨c', a, e, by rwa [mul_assoc]⟩))
    rw [mul_assoc, mul_assoc] at K
    exact K

#print axioms case3_dvd
#print axioms tsInsertRev_accept
#print axioms case3_step1
#print axioms case3_later
#print axioms case3_join_base
end LogicUnity.CrossRepo.Wilken2021
