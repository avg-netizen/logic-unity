import LogicUnity.CrossRepo.Wilken2021Thm336FinalReach
/-!
# W20 — Def. 3.35 case 4.2: TS-membership and the lift, modulo the rejection at `γ₂,…,γ_m`

Notation as in `Wilken2021Thm336FinalReach`: `h = α↾_{n₀-1}⌢(γ₁,…,γ_{m-1})⌢sk_{β₁}(γ_m)` where
`mts_γ(β₁) = (γ₁ = γ, …, γ_m, β₁)`.

* `MtsReject t γ β₁`: every `γᵢ` with `2 ≤ i ≤ m` rejects `β₁` in the scan of Def. 3.20.2.2,
  i.e. `head ts^{γᵢ}(β₁) > µ_{γ_{i-1}}`. This is the claim of [59] Thm. 3.20 case 4.2
  ("Firstly, …"), which the paper derives from Lemma 3.7(3) (= Lemma 3.29(3) of [Wilken 2021]).
  `Wilken2021Thm336FinalLexMax` derives it from that lemma.
* `reject_scan`: the scan runs through `γ_m, …, γ₂` down to `γ₁`.
* `ts42`: `α↾_{n₀-1}⌢(γ₁,…,γ_{m-1})⌢sk_{β₁}(γ_m)` is a tracking sequence (W19 `skAt_tracking`).
* `lift42_base`: if `tsτ(x) = h`, then `tsτ(x·β₁) = α↾_{n₀-1}⌢ts_γ(β₁)`.
  - the `δ`-part rejects (`skAt_reject`);
  - Def. 3.20.2.1 is excluded by the maximality of `sk` (`skAt_last`);
  - `γ₂..γ_m` reject (`MtsReject`);
  - `γ₁` accepts.
* `join_after`: the later MNF factors `β₂,…,β_k` merge (W19 `join_tail`).
* `core42_of_data`: the `tsExt` level, on segment `(λ, m)`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

private theorem powlog₂₁ {y : TSOrd} (p : IsAddPrincipal y) : ω ^ log ω y = y := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem mul_lt_mult₂₁ {I u v : TSOrd} (m : IsMultPrincipal I) (hu : u < I) (hv : v < I) :
    u * v < I := by
  have k : u * v < I := m.1 hu hv
  exact k

private theorem le_mul_of_principal₂₁ {u v : TSOrd} (pv : IsAddPrincipal v) : u ≤ u * v := by
  have k : u * 1 ≤ u * v := mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr pv.2) zero_le
  rwa [mul_one] at k

/-- **The rejection at `γ₂,…,γ_m`** ([59] Thm. 3.20 case 4.2): for every pair of consecutive
entries `γ_{i-1}, γᵢ` of `mts_γ(β₁)` with `γᵢ ≠ β₁`, the first entry of `ts^{γᵢ}(β₁)`
exceeds `µ_{γ_{i-1}}`. -/
def MtsReject (t g b : TSOrd) : Prop :=
  ∀ P c y Q, mts t g b = P ++ c :: y :: Q → Q ≠ [] → muBase t c < (tsMult y b).headD 0

/-- The scan of Def. 3.20.2.2 runs through a rejecting chain down to its first entry. -/
theorem reject_scan (t b : TSOrd) (drev : List TSOrd) : ∀ (M : List TSOrd) (g : TSOrd),
    M.head? = some g →
    (∀ P c y Q, M = P ++ c :: y :: Q → ¬ (tsCandidate y b).headD 0 ≤ muBase t c) →
    tsInsertRev t b (M.reverse ++ drev) = tsInsertRev t b (g :: drev) := by
  intro M
  induction M using List.reverseRecOn with
  | nil => intro g h; simp at h
  | append_singleton M y ih =>
    intro g hg H
    rcases List.eq_nil_or_concat M with h0 | ⟨M', c, hM⟩
    · subst h0
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hg
      subst hg
      simp
    · rw [List.concat_eq_append] at hM
      subst hM
      have hg' : (M' ++ [c]).head? = some g := by
        cases M' with
        | nil => simpa using hg
        | cons z w => simpa using hg
      have rej := H M' c y [] (by simp)
      have e : (M' ++ [c] ++ [y]).reverse ++ drev = y :: c :: (M'.reverse ++ drev) := by simp
      rw [e, tsInsertRev_cons_cons, if_neg rej]
      have e2 : c :: (M'.reverse ++ drev) = (M' ++ [c]).reverse ++ drev := by simp
      rw [e2]
      exact ih g hg' (fun P c' y' Q h => H P c' y' (Q ++ [y]) (by rw [h]; simp))

/-! ### The tracking sequence `h` and its lift -/

/-- **TS-membership** of `α↾_{n₀-1}⌢(γ₁,…,γ_{m-1})⌢sk_{β₁}(γ_m)`, given that `mts_γ(β₁)`
reaches `β₁`. -/
theorem ts42 {T g b : TSOrd} {d : List TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g)
    (gb : g < b) (pb : IsAddPrincipal b) (mb : IsMultPrincipal b) (bu : b < infOp T)
    (hcov : CovPath T g b (mts T g b)) (Rd : RefEnd T (d ++ [g]) g) :
    Tracking T (d ++ (mts T g b).dropLast.dropLast ++
      skAt T b ((mts T g b).dropLast.getLast?.getD g)) := by
  obtain ⟨M, y, eM, _, hy, _, _, _, _, _, _, hR⟩ := mts_split ht eg Tg gb pb bu hcov
  obtain ⟨M0, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  have dl : (mts T g b).dropLast = M0 ++ [y] := by rw [eM, List.dropLast_concat]
  rw [dl, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
  have R := hR d Rd
  rw [← List.append_assoc] at R
  exact skAt_tracking mb y (d ++ M0) R

/-- **The lift at the `tsτ` level**: `tsτ(x) = h` gives `tsτ(x·β₁) = α↾_{n₀-1}⌢ts_γ(β₁)`,
and `β₁` is a last factor of `x`. -/
theorem lift42_base {T g b x : TSOrd} {d cT : List TSOrd} (ht : IsE1 T)
    (eg : IsEps g) (Tg : T < g) (gb : g < b) (pb : IsAddPrincipal b) (mb : IsMultPrincipal b)
    (bu : b < infOp T) (hcov : CovPath T g b (mts T g b))
    (hts : tsMult g b = cT ++ [b])
    (hacc : d = [] ∨ ∃ d' σ, d = d' ++ [σ] ∧ (cT ++ [b]).headD 0 ≤ muBase T σ)
    (rej : MtsReject T g b)
    (px : IsAddPrincipal x) (tx : T < x) (xu : x < infOp T)
    (E : tsBase T x = d ++ (mts T g b).dropLast.dropLast ++
      skAt T b ((mts T g b).dropLast.getLast?.getD g)) :
    tsBase T (x * b) = d ++ cT ++ [b] ∧ log ω b ∣ log ω x := by
  obtain ⟨M, y, eM, hM, hy, _, bm, ey, Ty, yu, Mb, _⟩ := mts_split ht eg Tg gb pb bu hcov
  obtain ⟨M0, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  have dl : (mts T g b).dropLast = M0 ++ [y] := by rw [eM, List.dropLast_concat]
  rw [dl, List.dropLast_concat, List.getLast?_concat, Option.getD_some] at E
  have G : SkGuard T b y := ⟨ht, ey, Ty, yu, bm⟩
  obtain ⟨L, P, rr, eS, hL, _, nm⟩ := skAt_last mb y G
  have E' : tsBase T x = (d ++ M0 ++ rr.reverse ++ [P]) ++ [skimNext T b P] := by
    rw [E, ← hL, ← List.reverse_reverse (skAt T b y), eS]; simp
  have x1 : 1 < x := lt_of_le_of_lt (ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)) tx
  have dx := case3_dvd ht px tx.le xu x1 E' mb pb
  refine ⟨?_, dx⟩
  have mI : IsMultPrincipal (infOp T) := epsMult₁₉ (opow_infOp ht)
  obtain ⟨pq, q0⟩ := log_factor_principal mb pb
  have F := tsBase_mul_factor ht px tx pq q0 dx
    (by rw [powlog₂₁ pb]; exact mul_lt_mult₂₁ mI xu bu)
  rw [powlog₂₁ pb] at F
  rw [F, E]
  have rev : (d ++ M0 ++ skAt T b y).reverse = L :: P :: (rr ++ (d ++ M0).reverse) := by
    rw [List.reverse_append, eS]; rfl
  rw [tsJoin_neg rev (by simp only [List.headD_cons]; exact nm)]
  have e2 : L :: P :: (rr ++ (d ++ M0).reverse) = (skAt T b y).reverse ++ (d ++ M0).reverse := by
    rw [eS]; rfl
  rw [e2, skAt_reject mb]
  have e3 : y :: (d ++ M0).reverse = (M0 ++ [y]).reverse ++ d.reverse := by simp
  rw [e3, reject_scan T b d.reverse (M0 ++ [y]) g hM]
  · rcases hacc with rfl | ⟨d', σ, rfl, hσ⟩
    · show tsCandidate g b = [] ++ cT ++ [b]
      unfold tsCandidate
      rw [if_pos gb, hts]; simp
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        tsInsertRev_cons_cons]
      have hc : tsCandidate g b = cT ++ [b] := by unfold tsCandidate; rw [if_pos gb, hts]
      rw [hc, if_pos hσ]
      simp
  · intro P c y' Q h
    have k := rej P c y' (Q ++ [b]) (by rw [eM, h]; simp) (by simp)
    have yb : y' < b := Mb y' (by rw [h]; simp)
    unfold tsCandidate
    rw [if_pos yb]
    exact not_le.mpr k

/-- The later MNF factors merge once `tsτ(ξ)` ends in `β₁` (W19's `case4_join`, with `ξ` in
place of `β₁`). -/
theorem join_after {t ξ b : TSOrd} (ht : IsE1 t) (pξ : IsAddPrincipal ξ) (tξ : t < ξ)
    (ξu : ξ < infOp t) (pb : IsAddPrincipal b) (b1 : 1 < b) {c : List TSOrd}
    (E1 : tsBase t ξ = c ++ [mnfHead b]) (dξ : log ω (mnfHead b) ∣ log ω ξ) (bI : b < infOp t)
    (hc : c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ b ≤ muBase t a)
    (n3 : 1 < (mnfFactors b).length →
      ¬ (IsEps (mnfHead b) ∧ c.reverse.headD t < mnfHead b ∧
        evalSecond b ≤ muBase t (mnfHead b))) :
    tsBase t (ξ * mnfTail b) = c ++ [b] := by
  have mI : IsMultPrincipal (infOp t) := epsMult₁₉ (opow_infOp ht)
  by_cases k1 : 1 < (mnfFactors b).length
  · obtain ⟨b2, g, ef, e2, et⟩ := mnf_two k1
    have hn := mnf_normal b
    rw [ef] at hn
    obtain ⟨m1, p1⟩ := hn.2 (mnfHead b) (by simp)
    obtain ⟨m2, p2⟩ := hn.2 b2 (by simp)
    have h21 : b2 ≤ mnfHead b := (List.pairwise_cons.mp hn.1).1 b2 (by simp)
    have eprod : mnfHead b * (b2 :: g).prod = b := by
      rw [← List.prod_cons, ← ef, mnf_prod pb]
    obtain ⟨pq2, q02⟩ := log_factor_principal m2 p2
    obtain ⟨pq1, q01⟩ := log_factor_principal m1 p1
    have d21 : log ω b2 ∣ log ω (mnfHead b) :=
      principal_dvd_of_le pq2 q02 pq1 q01 (log_mono_right _ h21)
    have dx := dvd_trans d21 dξ
    have b2u : b2 < infOp t := (h21.trans (mnfHead_le_self pb)).trans_lt bI
    have base : (c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ mnfHead b * b2 ≤ muBase t a) →
        mnfHead b * b2 < infOp t → tsBase t (ξ * b2) = c ++ [mnfHead b * b2] := by
      intro hc0 _
      have F := tsBase_mul_factor ht pξ tξ pq2 q02 dx
        (by rw [powlog₂₁ p2]; exact mul_lt_mult₂₁ mI ξu b2u)
      rw [powlog₂₁ p2] at F
      rw [F, E1]
      have rev : (c ++ [mnfHead b]).reverse = mnfHead b :: c.reverse := by simp
      rw [tsJoin_neg rev (fun h => n3 k1 ⟨h.1, h.2.1, by rw [e2]; exact h.2.2⟩)]
      exact tsInsertRev_accept h21 hc0
    have J := join_tail ht pξ tξ ξu dx base g (by rw [← ef]; exact mnf_normal b)
      (by rw [eprod]; exact bI)
      (hc.imp id (fun ⟨c', a, e, h⟩ => ⟨c', a, e, by rw [eprod]; exact h⟩))
    rwa [eprod, ← et] at J
  · have ne := mnf_nonempty pb b1
    obtain ⟨y, hy⟩ : ∃ y, mnfFactors b = [y] := by
      cases h : mnfFactors b with
      | nil => exact absurd h ne
      | cons y r =>
        cases r with
        | nil => exact ⟨y, rfl⟩
        | cons z r => rw [h] at k1; simp at k1
    have eb : mnfHead b = b := by
      have k := mnf_prod pb
      rw [hy, List.prod_singleton] at k
      simp [mnfHead, hy, k]
    have et : mnfTail b = 1 := by simp [mnfTail, hy]
    rw [et, mul_one, E1, eb]

/-- The first MNF factor of `β > 1` is a multiplicative principal number. -/
theorem mnfHead_facts {b : TSOrd} (pb : IsAddPrincipal b) (b1 : 1 < b) :
    IsMultPrincipal (mnfHead b) ∧ IsAddPrincipal (mnfHead b) := by
  have ne := mnf_nonempty pb b1
  cases h : mnfFactors b with
  | nil => exact absurd h ne
  | cons y r =>
    have k := (mnf_normal b).2 y (by rw [h]; simp)
    simp only [mnfHead, h, List.headD_cons]
    exact k

/-! ### The `tsExt` level -/

/-- **Def. 3.35 case 4.2 on segment `(λ, m)`, from its data**: the pivot base chain
`α↾_{n₀-1} = d`, the entry `γ`, the chain `cT = (α_{n₀},…,αₙ)` with
`ts_γ(β₁) = cT⌢(β₁)`. Then `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS` (unconditionally), and, given the
rejection at `γ₂,…,γ_m`, `ts(x) = h` gives `ts(x·β) = α⌢β`. -/
theorem core42_of_data {l T : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (hT : T = max (upsilon (l + m)) 1) {d cT : List TSOrd} {g b : TSOrd}
    (eg : IsEps g) (Tg : T < g) (gb : g < mnfHead b) (pb : IsAddPrincipal b) (bI : b < infOp T)
    (Rd : RefEnd T (d ++ [g]) g)
    (hts : tsMult g (mnfHead b) = cT ++ [mnfHead b])
    (hacc : d = [] ∨ ∃ d' σ, d = d' ++ [σ] ∧ (cT ++ [mnfHead b]).headD 0 ≤ muBase T σ)
    (W : MuWalk T g (mnfHead b) (g :: tsMult g (mnfHead b)))
    (hc : d ++ cT = [] ∨ ∃ c' a, d ++ cT = c' ++ [a] ∧ b ≤ muBase T a)
    (n3 : 1 < (mnfFactors b).length →
      ¬ (IsEps (mnfHead b) ∧ (d ++ cT).reverse.headD T < mnfHead b ∧
        evalSecond b ≤ muBase T (mnfHead b))) :
    IsLamTS l (hOp (mnfHead b) (segPrefix l m ++ d) g) ∧
    (MtsReject T g (mnfHead b) →
      ∀ x, IsAddPrincipal x → tsExt x = hOp (mnfHead b) (segPrefix l m ++ d) g →
        tsExt (x * b) = segPrefix l m ++ (d ++ cT) ++ [b]) := by
  have ht : IsE1 T := hT ▸ isE1_max (upsilon_zero_or_eps _)
  have mI : IsMultPrincipal (infOp T) := epsMult₁₉ (opow_infOp ht)
  have b1u : mnfHead b < infOp T := (mnfHead_le_self pb).trans_lt bI
  have gu : g < infOp T := gb.trans b1u
  have b1 : 1 < b := ((one_lt_of_eps eg).trans gb).trans_le (mnfHead_le_self pb)
  obtain ⟨m1, p1⟩ := mnfHead_facts pb b1
  have hcov := reach_cov ht eg Tg gb p1 b1u W
  have evb : ∀ z, T < z → z < infOp T → evalBase z = T := by
    intro z lo hi
    subst hT
    exact evalBase_of_between L lo hi
  obtain ⟨M, y, eM, hM, hy, _, bm, ey, Ty, yu, _, _⟩ := mts_split ht eg Tg gb p1 b1u hcov
  have gl : (mts T g (mnfHead b)).dropLast.getLast?.getD g = y := by
    rw [eM, List.dropLast_concat, hy]; rfl
  have hO : hOp (mnfHead b) (segPrefix l m ++ d) g =
      segPrefix l m ++ (d ++ (mts T g (mnfHead b)).dropLast.dropLast ++
        skAt T (mnfHead b) ((mts T g (mnfHead b)).dropLast.getLast?.getD g)) := by
    unfold hOp
    rw [if_pos gb]
    dsimp only
    rw [evb g Tg gu, sk, gl, evb y Ty yu]
    simp only [List.append_assoc]
  have TS := ts42 ht eg Tg gb p1 m1 b1u hcov Rd
  refine ⟨by rw [hO]; subst hT; exact lift_tracking L TS, ?_⟩
  intro rej x px hx
  rw [hO] at hx
  -- the tail `u` has length `≥ 2` and starts inside the segment
  set u := d ++ (mts T g (mnfHead b)).dropLast.dropLast ++
    skAt T (mnfHead b) ((mts T g (mnfHead b)).dropLast.getLast?.getD g) with hu_def
  obtain ⟨y0, y1, w', hu, ylo, yhi⟩ : ∃ y0 y1 w', u = y0 :: y1 :: w' ∧ T < y0 ∧ y0 < infOp T := by
    obtain ⟨M0, hM0⟩ := List.getLast?_eq_some_iff.mp hy
    have dl : (mts T g (mnfHead b)).dropLast = M0 ++ [y] := by
      rw [eM, List.dropLast_concat, hM0]
    obtain ⟨w, hw, wne⟩ := skAt_ne_single m1 (⟨ht, ey, Ty, yu, bm⟩ : SkGuard T (mnfHead b) y)
    have hu2 : u = (d ++ M0) ++ y :: w := by
      rw [hu_def, dl, List.dropLast_concat, List.getLast?_concat, Option.getD_some, hw]
    have Rfacts := Rd.facts.2.2.2.2
    have dg : d ++ M0 ++ [y] = (d ++ [g]) ++ (M0 ++ [y]).tail := by
      rw [← hM0]
      obtain ⟨M', hM'⟩ : ∃ M', M = g :: M' := by
        cases M with
        | nil => simp at hM
        | cons z M' => simp at hM; exact ⟨M', by rw [hM]⟩
      rw [hM']
      have k : d ++ M0 ++ [y] = d ++ M := by rw [hM0, List.append_assoc]
      rw [k, hM']; simp
    obtain ⟨y0, rest, hdg⟩ := List.exists_cons_of_ne_nil (show d ++ [g] ≠ [] by simp)
    have y0mem : y0 ∈ d ++ [g] := by rw [hdg]; simp
    obtain ⟨z1, w1, hw1⟩ := List.exists_cons_of_ne_nil wne
    have hu3 : u = y0 :: (rest ++ (M0 ++ [y]).tail ++ w) := by
      rw [hu2]
      have k : d ++ M0 ++ y :: w = (d ++ M0 ++ [y]) ++ w := by simp
      rw [k, dg, hdg]; simp
    obtain ⟨y1, w', hw'⟩ := List.exists_cons_of_ne_nil
      (show rest ++ (M0 ++ [y]).tail ++ w ≠ [] by rw [hw1]; simp)
    exact ⟨y0, y1, w', by rw [hu3, hw'], (Rfacts y0 y0mem).1, (Rfacts y0 y0mem).2⟩
  have yhi' : y0 < upsilon (l + m + 1) := by rw [upsilon_add_one, ← hT]; exact yhi
  have ylo' : max (upsilon (l + m)) 1 < y0 := hT ▸ ylo
  obtain ⟨l', es, hτ', br, E, P⟩ := ts_main_branch_long L hu ylo' yhi' px hx
  have spec := upsilonSeg_spec x
  rw [es] at spec
  obtain ⟨L', lox, hix⟩ := spec
  dsimp only at L' lox hix
  rw [← hT] at hτ'
  have xu : x < infOp T := by rw [← hτ', ← upsilon_add_one]; exact hix
  rw [hτ'] at E
  have τx : T ≤ x := by rw [← hτ']; exact max_le lox (Order.one_le_iff_ne_zero.mpr px.2)
  have tx : T < x := by
    obtain ⟨r1, z1, E1, B1, z1x⟩ := tsBase_bounded ht px τx xu
    have mem : y0 ∈ tsBase T x := by rw [E, hu]; simp
    rw [E1] at mem
    rcases List.mem_append.mp mem with k | k
    · exact ylo.trans (B1 _ k)
    · rw [List.mem_singleton.mp k] at ylo; exact ylo.trans_le z1x
  obtain ⟨J1, dx⟩ := lift42_base ht eg Tg gb p1 m1 b1u hcov hts hacc rej px tx xu (by rw [E])
  -- the remaining factors
  have pξ : IsAddPrincipal (x * mnfHead b) := eval_mul_principal px p1
  have tξ : T < x * mnfHead b := tx.trans_le (le_mul_of_principal₂₁ p1)
  have ξu : x * mnfHead b < infOp T := mul_lt_mult₂₁ mI xu b1u
  have dξ : log ω (mnfHead b) ∣ log ω (x * mnfHead b) := by
    have e : x * mnfHead b = ω ^ (log ω x + log ω (mnfHead b)) := by
      rw [opow_add, powlog₂₁ px, powlog₂₁ p1]
    rw [e, log_opow one_lt_omega0]
    exact dvd_add dx (dvd_refl _)
  have J := join_after ht pξ tξ ξu pb b1 (by rw [J1, List.append_assoc]) dξ bI hc n3
  rw [mul_assoc, mnf_split pb] at J
  have xb : x ≤ x * b := le_mul_of_principal₂₁ pb
  have xbu : x * b < upsilon (l' + m + 1) := by
    rw [upsilon_add_one, hτ']
    exact mul_lt_mult₂₁ mI xu bI
  have es' : upsilonSeg (x * b) = (l', m) := upsilonSeg_unique L' (lox.trans xb) xbu
  rw [tsExt_eq_base es' (br.imp id (fun k => k.trans xb)), hτ', J, P]
  simp only [List.append_assoc]

#print axioms reject_scan
#print axioms ts42
#print axioms lift42_base
#print axioms join_after
#print axioms mnfHead_facts
#print axioms core42_of_data
end LogicUnity.CrossRepo.Wilken2021
