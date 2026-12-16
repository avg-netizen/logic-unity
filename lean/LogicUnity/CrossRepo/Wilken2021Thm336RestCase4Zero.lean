import LogicUnity.CrossRepo.Wilken2021Thm336RestCase4Lex
/-!
# W19 — Def. 3.35 case 4 with `n₀ = 0` is inverted by `ts` (Thm. 3.20 case 4.1 of [59])

If every block `γ^i = ts^{α_{i-1}}(αᵢ)` and `γ^{n+1} = ts^{αₙ}(β₁)` is a singleton, then
`o(α⌢β) = β`, and we show `ts(β) = α⌢β`.

* `tsBase_step_of_single` (**base change, converse of W17's `tsBase_step_single`**): for
  `x ∈ E ∩ (τ, τ^∞)`, `y ∈ M ∩ (x, µτ_x]` with `ts_x(y) = (y)`, we have
  `tsτ(y) = tsτ(x)⌢(y)`. Here `x` is a `τ`-localization point of `y` (W16
  `muEdgeLoc_holds`), so the `µ`-parent `π` of `y` is `≥ x`. If `π > x`, then `π` is also an
  `x`-localization point of `y` with `y ≤ µ^x_π = µτ_π` (W16 `muBase_between`). That makes
  `ts_x(y)` longer than `(y)`.
* `chain_of_single`: along a reference chain with singleton blocks, `tsτ(αₙ) = (α₁,…,αₙ)`.
* `join_tail`: the MNF factors `β₂,…,β_k` merge into the last entry (Def. 3.20.2.2), given the
  first merge. Def. 3.20.2.1 is excluded exactly by `¬` case 3.
* `core_case4_zero`: the `n₀ = 0` component of `CoreRest`, on all of `λ-TS`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t x y : TSOrd}

private theorem powlog₂₀ {y : TSOrd} (p : IsAddPrincipal y) : ω ^ log ω y = y := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem mul_lt_mult₃ {I u v : TSOrd} (m : IsMultPrincipal I) (hu : u < I) (hv : v < I) :
    u * v < I := by
  have k : u * v < I := m.1 hu hv
  exact k

private theorem le_mul_of_principal₃ {u v : TSOrd} (pv : IsAddPrincipal v) : u ≤ u * v := by
  have k : u * 1 ≤ u * v := mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr pv.2) zero_le
  rwa [mul_one] at k

private theorem cast_succ_add₂₀ (l : TSOrd) (k : ℕ) : l + ((k+1 : ℕ) : TSOrd) = l + ↑k + 1 := by
  rw [Nat.cast_succ, add_assoc]

theorem tsMult_ne_nil (t a : TSOrd) : tsMult t a ≠ [] := by
  rw [tsMult.eq_def]; dsimp only; split <;> simp

/-! ### Base change, converse direction -/

/-- **Converse of W17's `tsBase_step_single`**: `ts_x(y) = (y)` and `y ≤ µτ_x` give
`tsτ(y) = tsτ(x)⌢(y)`. -/
theorem tsBase_step_of_single (ht : IsE1 t) (ex : IsEps x) (tx : t < x) (py : IsAddPrincipal y)
    (my : IsMultPrincipal y) (xy : x < y) (yu : y < infOp t) (ym : y ≤ muBase t x)
    (S : tsBase x y = [y]) : tsBase t y = tsBase t x ++ [y] := by
  have L := baseLadder ht
  have A := isTheta0_of_lt_oneInf L py.1 (by rw [baseΩ_zero]; exact (tx.trans xy).le) yu
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (muEdgeLoc_holds ht x y tx ex xy py yu ym)
  have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have ne : i ≠ locLen (baseΩ t) y := by
    intro F; rw [F, loc_locLen L A] at eq; exact xy.ne eq.symm
  have hil := hi'.lt_of_ne ne
  have i0 : i ≠ 0 := by intro z; rw [z, loc_zero, baseΩ_zero] at eq; exact tx.ne eq
  have le : i ≤ tsIndex t y := by
    unfold tsIndex; exact Nat.le_findGreatest hi' (.inr ⟨hil, by rw [eq]; exact ym⟩)
  have pos : tsIndex t y ≠ 0 := by omega
  obtain ⟨hl, c, lt, e', gt⟩ := tsIndex_parent ht py (tx.trans xy) yu pos
  have E : tsBase t y = tsBase t (loc (baseΩ t) y (tsIndex t y)) ++ [y] := by
    rw [tsBase_mult ht my (tx.trans xy) yu, tsMult, dif_pos ⟨pos, lt⟩,
      tsBase_mult ht (epsMult₁₉ e') gt (lt.trans yu)]
  rcases le.eq_or_lt with h | h
  · rw [E, ← h, eq]
  · exfalso
    have xπ : x < loc (baseΩ t) y (tsIndex t y) := by
      rw [← eq]; exact loc_strictMono L A h hl.le
    have hx1 : IsE1 x := .inr ex
    have mb := muBase_between ht ex e' tx xπ (lt.trans yu)
    have yu' : y < infOp x := by rw [infOp_eq_of_mem_Ico ht hx1 tx.le (xy.trans yu)]; exact yu
    have mem := muEdgeLoc_holds hx1 _ y xπ e' lt py yu' (by rw [← mb]; exact c)
    obtain ⟨j, hj, eqj⟩ := List.mem_map.mp mem
    have Ax := isTheta0_of_lt_oneInf (baseLadder hx1) py.1 (by rw [baseΩ_zero]; exact xy.le) yu'
    have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have nej : j ≠ locLen (baseΩ x) y := by
      intro F; rw [F, loc_locLen (baseLadder hx1) Ax] at eqj; exact lt.ne eqj.symm
    have j0 : j ≠ 0 := by intro z; rw [z, loc_zero, baseΩ_zero] at eqj; exact xπ.ne eqj
    have lej : j ≤ tsIndex x y := by
      unfold tsIndex
      exact Nat.le_findGreatest hj' (.inr ⟨hj'.lt_of_ne nej, by rw [eqj, ← mb]; exact c⟩)
    have posx : tsIndex x y ≠ 0 := by omega
    obtain ⟨_, _, ltx, _, _⟩ := tsIndex_parent hx1 py xy yu' posx
    rw [tsBase_mult hx1 my xy yu', tsMult, dif_pos ⟨posx, ltx⟩] at S
    have k := congrArg List.length S
    rw [List.length_append, List.length_singleton] at k
    have z : (tsMult x (loc (baseΩ x) y (tsIndex x y))).length = 0 := by omega
    exact tsMult_ne_nil _ _ (List.length_eq_zero_iff.mp z)

/-- A singleton relative tracking sequence of a multiplicative principal is `(a)`. -/
theorem tsBase_single_eq {a : TSOrd} (ht : IsE1 t) (pa : IsAddPrincipal a) (ma : IsMultPrincipal a)
    (ta : t < a) (au : a < infOp t) (h : (tsBase t a).length ≤ 1) : tsBase t a = [a] := by
  obtain ⟨s', hs'⟩ := List.getLast?_eq_some_iff.mp ((lemma_3_21_full ht pa ta.le au).2.1 ma).1
  rw [hs'] at h ⊢
  rw [List.length_append, List.length_singleton] at h
  have z : s' = [] := List.length_eq_zero_iff.mp (by omega)
  rw [z, List.nil_append]

/-! ### Chains with singleton blocks -/

/-- Every block `ts^{α_{i-1}}(αᵢ)` (with `α₀ = τ`) has length `≤ 1`. -/
def SingleChain (t : TSOrd) (c : List TSOrd) : Prop :=
  ∀ i (hi : i < c.length), (tsBase ((t :: c)[i]'(by simp; omega)) c[i]).length ≤ 1

/-- Along a reference chain with singleton blocks, `tsτ(αₙ) = (α₁,…,αₙ)`. -/
theorem chain_of_single (ht : IsE1 t) {c : List TSOrd} {a : TSOrd} (R : RefEnd t c a) :
    SingleChain t c → tsBase t a = c := by
  induction R with
  | @first a ta ea au =>
    intro S
    have k := S 0 (by simp)
    simp only [List.getElem_cons_zero] at k
    exact tsBase_single_eq ht (epsP₁₉ ea) (epsMult₁₉ ea) ta au k
  | @step s a b R ab eb bu bm ih =>
    intro S
    have S' : SingleChain t s := by
      intro i hi
      have k := S i (by simp; omega)
      have e1 : (t :: (s ++ [b]))[i]'(by simp; omega) = (t :: s)[i]'(by simp; omega) := by
        simp only [← List.cons_append]; exact List.getElem_append_left _
      have e2 : (s ++ [b])[i]'(by simp; omega) = s[i] := List.getElem_append_left hi
      rw [e1, e2] at k
      exact k
    have IH := ih S'
    obtain ⟨_, ta, ea, au, _⟩ := R.facts
    obtain ⟨s0, hs0⟩ := List.getLast?_eq_some_iff.mp R.facts.1
    have k := S s.length (by simp)
    have e1 : (t :: (s ++ [b]))[s.length]'(by simp) = a := by subst hs0; simp
    have e2 : (s ++ [b])[s.length]'(by simp) = b := by simp
    rw [e1, e2] at k
    have ha : IsE1 a := .inr ea
    have bu' : b < infOp a := by rw [infOp_eq_of_mem_Ico ht ha ta.le au]; exact bu
    have Sb := tsBase_single_eq ha (epsP₁₉ eb) (epsMult₁₉ eb) ab bu' k
    rw [tsBase_step_of_single ht ea ta (epsP₁₉ eb) (epsMult₁₉ eb) ab bu bm Sb, IH]

/-! ### The blocks of `evalBlocks` -/

theorem evalRoot_of_between {l y : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (lo : max (upsilon (l + m)) 1 < y) (hi : y < infOp (max (upsilon (l + m)) 1)) :
    evalRoot y = upsilon (l + m) := by
  rw [← upsilon_add_one] at hi
  rw [evalRoot, upsilonSeg_unique L ((le_max_left _ _).trans lo.le) hi]

private theorem dropWhile_roots₂₀ {R s : List TSOrd} (hR : ∀ x ∈ R, x = evalRoot x)
    (hs : ∀ x ∈ s.head?, x ≠ evalRoot x) :
    (R ++ s).dropWhile (fun a => decide (a = evalRoot a)) = s := by
  induction R with
  | nil =>
    cases s with
    | nil => rfl
    | cons y s => exact List.dropWhile_cons_of_neg (by simpa using hs y (by simp))
  | cons x R ih =>
    rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using hR x (by simp))]
    exact ih (fun y hy => hR y (by simp [hy]))

private theorem seg_root₂₀ {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    upsilonSeg (upsilon (l + ↑n + 1)) = (l, n+1) := by
  apply upsilonSeg_unique L (by rw [cast_succ_add₂₀])
  rw [cast_succ_add₂₀]
  exact upsilon_strictMono (Order.lt_add_one_iff.2 le_rfl)

theorem segPrefix_evalRoots {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    ∀ x ∈ segPrefix l n, x = evalRoot x := by
  induction n with
  | zero => simp [segPrefix]
  | succ n ih =>
    intro x hx
    rw [segPrefix.eq_2] at hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · rw [List.mem_singleton.mp h, evalRoot, seg_root₂₀ L n]
      simp only
      rw [cast_succ_add₂₀]

theorem blocks_of_none {p : List TSOrd} {b : TSOrd} (h : evalFourth p b = none) :
    ∀ z ∈ evalBlocks p b, z.2.length ≤ 1 := by
  unfold evalFourth at h
  have h2 := Option.map_eq_none_iff.mp h
  unfold evalPivot at h2
  have h3 := List.getLast?_eq_none_iff.mp h2
  intro z hz
  have k := List.filter_eq_nil_iff.mp h3 z hz
  simpa using k

theorem final_mem (p : List TSOrd) (b : TSOrd) : (p, evalFinalBlock p b) ∈ evalBlocks p b := by
  unfold evalBlocks
  dsimp only
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- `n₀ = 0` gives singleton blocks along the reference chain. -/
theorem single_of_blocks {l : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l) {c : List TSOrd}
    {b τ : TSOrd} (hs : ∀ x ∈ c.head?, x ≠ evalRoot x)
    (τ0 : (segPrefix l m).getLast?.getD (evalBase (c.headD 1)) = τ)
    (hb : ∀ z ∈ evalBlocks (segPrefix l m ++ c) b, z.2.length ≤ 1) : SingleChain τ c := by
  intro i hi
  have Rl : (segPrefix l m).length = m := segPrefix_length l m
  have hl : (segPrefix l m ++ c).length - c.length = m := by
    rw [List.length_append, Rl]; omega
  have mem : ((segPrefix l m ++ c).take (m + i),
      tsBase (evalPrev ((segPrefix l m ++ c).take (m + i)) c[i]) c[i]) ∈
      evalBlocks (segPrefix l m ++ c) b := by
    simp only [evalBlocks, dropWhile_roots₂₀ (segPrefix_evalRoots L m) hs]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hl, List.getElem?_eq_getElem hi, Option.getD_some]
  have k := hb _ mem
  dsimp only at k
  have ht : (segPrefix l m ++ c).take (m + i) = segPrefix l m ++ c.take i := by
    rw [List.take_append, List.take_of_length_le (by rw [Rl]; omega), Rl, Nat.add_sub_cancel_left]
  rw [ht, evalPrev_take (segPrefix l m) c i hi] at k
  simp only [τ0] at k
  exact k

/-! ### Merging the later MNF factors -/

/-- **The later factors merge into the last entry**, given the first merge. -/
theorem join_tail (ht : IsE1 t) (px : IsAddPrincipal x) (tx : t < x) (xu : x < infOp t)
    {c : List TSOrd} {b1 b2 : TSOrd} (dx : log ω b2 ∣ log ω x)
    (base : (c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ b1 * b2 ≤ muBase t a) → b1 * b2 < infOp t →
      tsBase t (x * b2) = c ++ [b1 * b2]) :
    ∀ g : List TSOrd, InMNF (b1 :: b2 :: g) → b1 * (b2 :: g).prod < infOp t →
      (c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ b1 * (b2 :: g).prod ≤ muBase t a) →
      tsBase t (x * (b2 :: g).prod) = c ++ [b1 * (b2 :: g).prod] := by
  have mI : IsMultPrincipal (infOp t) := epsMult₁₉ (opow_infOp ht)
  intro g
  induction g using List.reverseRecOn with
  | nil =>
    intro _ u hc
    simp only [List.prod_cons, List.prod_nil, mul_one] at u hc ⊢
    exact base hc u
  | append_singleton g y ih =>
    intro hg u hc
    have sub : (b1 :: b2 :: g).Sublist (b1 :: b2 :: (g ++ [y])) := by
      simp only [List.cons_sublist_cons]; exact List.sublist_append_left _ _
    have hg' := inMNF_sublist hg sub
    set Q := (b2 :: g).prod with hQ
    have eprod : (b2 :: (g ++ [y])).prod = Q * y := by
      rw [hQ]; simp [List.prod_append, mul_assoc]
    obtain ⟨my, py⟩ := hg.2 y (by simp)
    have pQ : IsAddPrincipal Q := by
      rw [hQ]; exact mnf_prod_principal (inMNF_sublist hg' (List.sublist_cons_self b1 _))
    rw [eprod] at u hc ⊢
    have le1 : b1 * Q ≤ b1 * Q * y := le_mul_of_principal₃ py
    have IH := ih hg' (le1.trans_lt (by rwa [mul_assoc])) (hc.imp id (fun ⟨c', a, e, h⟩ =>
      ⟨c', a, e, le1.trans (by rwa [mul_assoc])⟩))
    have pξ : IsAddPrincipal (x * Q) := eval_mul_principal px pQ
    have tξ : t < x * Q := tx.trans_le (le_mul_of_principal₃ pQ)
    have pb1 := (hg.2 b1 (by simp)).2
    have yb2 : y ≤ b2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hg.1).2).1 y (by simp)
    have h21 : b2 ≤ b1 := (List.pairwise_cons.mp hg.1).1 b2 (by simp)
    have nπ : ¬ IsEps (b1 * Q) := by
      intro eπ
      have e := mnf_unique hg' (show InMNF [b1 * Q] from
        ⟨List.pairwise_singleton _ _, by simpa using And.intro (epsMult₁₉ eπ) (epsP₁₉ eπ)⟩)
        (by simp [hQ])
      simp at e
    have yπ : y ≤ b1 * Q := yb2.trans (h21.trans (le_mul_of_principal₃ pQ))
    obtain ⟨m2, p2⟩ := hg.2 b2 (by simp)
    obtain ⟨pq, q0⟩ := log_factor_principal my py
    obtain ⟨pq2, q02⟩ := log_factor_principal m2 p2
    have dy2 : log ω y ∣ log ω b2 :=
      principal_dvd_of_le pq q0 pq2 q02 (log_mono_right _ yb2)
    have dQ : log ω y ∣ log ω Q := by
      rw [hQ]
      refine dvd_log_prod pq q0 _ (inMNF_sublist hg' (List.sublist_cons_self b1 _)) ?_
      intro z hz
      rw [powlog₂₀ py]
      have k := (List.pairwise_cons.mp hg.1).2
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact yb2
      · exact (List.pairwise_append.mp (List.pairwise_cons.mp k).2).2.2 z h y (by simp)
    have d : log ω y ∣ log ω (x * Q) := by
      rw [← powlog₂₀ px, ← powlog₂₀ pQ, ← opow_add, log_opow one_lt_omega0]
      exact dvd_add (dvd_trans dy2 dx) dQ
    have bound : b1 * Q * y < infOp t := by rwa [mul_assoc]
    have Qb : Q ≤ b1 * Q := by
      simpa using mul_le_mul_of_nonneg_right (Order.one_le_iff_ne_zero.mpr pb1.2) (zero_le (a := Q))
    have uξ : x * Q * y < infOp t :=
      mul_lt_mult₃ mI (mul_lt_mult₃ mI xu ((Qb.trans le1).trans_lt bound))
        ((yπ.trans le1).trans_lt bound)
    have K := case3_later ht pξ tξ IH nπ yπ my py d uξ (hc.imp id (fun ⟨c', a, e, h⟩ =>
      ⟨c', a, e, by rwa [mul_assoc]⟩))
    rw [mul_assoc, mul_assoc] at K
    exact K

/-- From `tsτ(β₁) = c⌢(β₁)` to `tsτ(β) = c⌢(β)`, when Def. 3.20.2.1 does not fire at `β₁`. -/
theorem case4_join (ht : IsE1 t) {b : TSOrd} (pb : IsAddPrincipal b) {c : List TSOrd}
    (lo : t < mnfHead b) (bI : b < infOp t)
    (E1 : tsBase t (mnfHead b) = c ++ [mnfHead b])
    (hc : c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ b ≤ muBase t a)
    (n3 : 1 < (mnfFactors b).length →
      ¬ (IsEps (mnfHead b) ∧ c.reverse.headD t < mnfHead b ∧
        evalSecond b ≤ muBase t (mnfHead b))) :
    tsBase t b = c ++ [b] := by
  have mI : IsMultPrincipal (infOp t) := epsMult₁₉ (opow_infOp ht)
  have b1 : 1 < b := (ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)).trans_lt
    (lo.trans_le (mnfHead_le_self pb))
  by_cases k1 : 1 < (mnfFactors b).length
  · obtain ⟨b2, g, ef, e2, _⟩ := mnf_two k1
    have hn := mnf_normal b
    rw [ef] at hn
    obtain ⟨m1, p1⟩ := hn.2 (mnfHead b) (by simp)
    obtain ⟨m2, p2⟩ := hn.2 b2 (by simp)
    have h21 : b2 ≤ mnfHead b := (List.pairwise_cons.mp hn.1).1 b2 (by simp)
    have eprod : mnfHead b * (b2 :: g).prod = b := by
      rw [← List.prod_cons, ← ef, mnf_prod pb]
    have x1u : mnfHead b < infOp t := (mnfHead_le_self pb).trans_lt bI
    obtain ⟨pq2, q02⟩ := log_factor_principal m2 p2
    obtain ⟨pq1, q01⟩ := log_factor_principal m1 p1
    have dx : log ω b2 ∣ log ω (mnfHead b) :=
      principal_dvd_of_le pq2 q02 pq1 q01 (log_mono_right _ h21)
    have base : (c = [] ∨ ∃ c' a, c = c' ++ [a] ∧ mnfHead b * b2 ≤ muBase t a) →
        mnfHead b * b2 < infOp t → tsBase t (mnfHead b * b2) = c ++ [mnfHead b * b2] := by
      intro hc0 u
      have F := tsBase_mul_factor ht p1 lo pq2 q02 dx (by rw [powlog₂₀ p2]; exact u)
      rw [powlog₂₀ p2] at F
      rw [F, E1]
      have rev : (c ++ [mnfHead b]).reverse = mnfHead b :: c.reverse := by simp
      rw [tsJoin_neg rev (fun h => n3 k1 ⟨h.1, h.2.1, by rw [e2]; exact h.2.2⟩)]
      exact tsInsertRev_accept h21 hc0
    have J := join_tail ht p1 lo x1u dx base g (by rw [← ef]; exact mnf_normal b)
      (by rw [eprod]; exact bI) (hc.imp id (fun ⟨c', a, e, h⟩ => ⟨c', a, e, by rw [eprod]; exact h⟩))
    rwa [eprod] at J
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
    rw [eb] at E1
    exact E1

/-! ### Case 4, `n₀ = 0` -/

/-- The common finish: `tsτ(β) = c⌢(β)` on the main branch of segment `(λ, m)`. -/
theorem case4_finish {l : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l) {c : List TSOrd}
    {b : TSOrd} (hT : tsBase (max (upsilon (l + m)) 1) b = c ++ [b])
    (lo : max (upsilon (l + m)) 1 < b) (bI : b < infOp (max (upsilon (l + m)) 1))
    (br : m = 0 ∨ (max (upsilon (l + m)) 1) ^ ω ≤ b) :
    tsExt b = segPrefix l m ++ c ++ [b] := by
  have es : upsilonSeg b = (l, m) := upsilonSeg_unique L ((le_max_left _ _).trans lo.le)
    (by rw [upsilon_add_one]; exact bI)
  rw [tsExt_eq_base es br, hT, List.append_assoc]

/-- **Def. 3.35 case 4 with `n₀ = 0` is inverted by `ts`** (Thm. 3.20 case 4.1 of [59]), on all
of `λ-TS`: if every block is a singleton, then `ts(β) = α⌢β`. -/
theorem core_case4_zero {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c2 : ¬ EvalC2 p b) (c3 : ¬ EvalC3 p b) (hF : evalFourth p b = none) :
    tsExt b = p ++ [b] := by
  have L := hs.1
  have pb := lamTS_last_principal hs
  have blocks := blocks_of_none hF
  have hfin := blocks _ (final_mem p b)
  dsimp only at hfin
  have hb1 := mnfHead_le_self pb
  -- the first factor is a multiplicative principal, unless `β = 1`
  have mfac : 1 < b → IsMultPrincipal (mnfHead b) ∧ IsAddPrincipal (mnfHead b) := by
    intro b1
    have ne := mnf_nonempty pb b1
    cases h : mnfFactors b with
    | nil => exact absurd h ne
    | cons y r =>
      have k := (mnf_normal b).2 y (by rw [h]; simp)
      simp only [mnfHead, h, List.headD_cons]
      exact k
  -- the final block is `tsτ(β₁)` once `β > αₙ`
  have finB : ¬ b ≤ evalPrev p b →
      (tsBase (evalPrev p b) (mnfHead b)).length ≤ 1 := by
    intro h
    unfold evalFinalBlock at hfin
    rwa [if_neg h, if_neg c3] at hfin
  have n3 : ∀ τ, evalBase (mnfHead b) = τ → evalPrev p b < mnfHead b →
      1 < (mnfFactors b).length → ¬ (IsEps (mnfHead b) ∧ evalSecond b ≤ muBase τ (mnfHead b)) := by
    rintro τ eτ pv k ⟨e, h⟩
    exact c3 ⟨pv, e, k, by rw [eτ]; exact h⟩
  obtain ⟨_, b0, _, h⟩ := hs
  rcases h with ⟨e, lo, hi⟩ | ⟨r, a, e, ⟨_, m, c, e2, hc⟩, b1, bmu⟩
  · -- `α = ()`
    have k : p ++ [b] = [] ++ [b0] := e
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp k
    rw [List.nil_append]
    have ht : IsE1 (max (upsilon l) 1) := isE1_max (upsilon_zero_or_eps _)
    rcases hi.lt_or_eq with hi' | hroot
    · have es : upsilonSeg b = (l, 0) :=
        upsilonSeg_unique L (by simpa using lo) (by simpa using hi')
      have T0 : tsExt b = tsBase (max (upsilon l) 1) b := by
        rw [tsExt_eq_seg es, if_pos rfl]; simp only [tsBase, max_assoc, max_self]
      have pv : evalPrev [] b = max (upsilon l) 1 := by
        simp only [evalPrev, List.getLast?_nil, Option.getD_none, List.headD_nil, evalBase,
          evalRoot, es, Nat.cast_zero, add_zero]
      have τb : max (upsilon l) 1 ≤ b := max_le lo (Order.one_le_iff_ne_zero.mpr pb.2)
      have bI : b < infOp (max (upsilon l) 1) := by rw [← upsilon_add_one]; exact hi'
      rw [T0]
      rcases τb.lt_or_eq with τb' | τb'
      · have b1' : 1 < b := (le_max_right _ _).trans_lt τb'
        obtain ⟨m1, p1⟩ := mfac b1'
        by_cases lo1 : max (upsilon l) 1 < mnfHead b
        · -- `β₁ > τ`: the final block is `tsτ(β₁) = (β₁)`
          have F := finB (by rw [pv]; exact not_le.mpr τb')
          rw [pv] at F
          have E1 := tsBase_single_eq ht p1 m1 lo1 (hb1.trans_lt bI) F
          have eb : evalBase (mnfHead b) = max (upsilon l) 1 := by
            have k := evalBase_of_between (m := 0) L (by simpa using lo1)
              (by simpa using hb1.trans_lt bI)
            simpa using k
          exact case4_join ht pb lo1 bI (by simpa using E1) (.inl rfl)
            (fun k ⟨e', _, h'⟩ => n3 _ eb (by rw [pv]; exact lo1) k ⟨e', h'⟩)
        · -- all MNF factors `≤ τ`: `β < τ^ω` and `tsτ(β) = (β)`
          have lo1' := le_of_not_gt lo1
          have g1 : 1 < max (upsilon l) 1 := by
            rcases (le_max_right (upsilon l) 1).lt_or_eq with h | h
            · exact h
            · exfalso
              rw [← h] at lo1'
              exact absurd (lo1'.trans_lt m1.2) (lt_irrefl _)
          have bτ : b ≤ max (upsilon l) 1 * b := by
            simpa using mul_le_mul_of_nonneg_right g1.le (zero_le (a := b))
          have bw : b ≤ (max (upsilon l) 1) ^ ω := bτ.trans (mul_lt_powOmega g1 pb lo1').le
          refine tsBase_small ht bw (fun ⟨mb, _⟩ => ?_)
          have e := mnf_single mb pb
          have : mnfHead b = b := by simp [mnfHead, e]
          rw [this] at lo1'
          exact absurd lo1' (not_le.mpr τb')
      · rw [← τb']; exact tsBase_self ht
    · -- `β = υ_{λ+1}`, a segment root
      subst hroot
      have T := (thm_3_36_root L 0).1
      simp only [Nat.cast_zero, add_zero, zero_add] at T
      rw [T]
      simp [segPrefix]
  · have hk0 : p ++ [b] = (r ++ [a]) ++ [b0] := by rw [e]; simp
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hk0
    have pv : evalPrev (r ++ [a]) b = a := by simp [evalPrev]
    have aβ : a < mnfHead b := by
      have k : ¬ mnfHead b ≤ evalPrev (r ++ [a]) b := fun k => c2 ⟨by simp, k⟩
      rw [pv] at k; exact lt_of_not_ge k
    have ab : ¬ b ≤ evalPrev (r ++ [a]) b := by rw [pv]; exact not_le.mpr (aβ.trans_le hb1)
    have F := finB ab
    rw [pv] at F
    obtain ⟨m1, p1⟩ := mfac (b1)
    rcases hc with rfl | ⟨a', R⟩
    · -- `α = (υ_{λ+1},…,υ_{λ+m})`
      rw [List.append_nil] at e2
      cases m with
      | zero => simp [segPrefix] at e2
      | succ k =>
        have last := congrArg List.getLast? e2
        rw [List.getLast?_concat, segPrefix_last₁₉] at last
        obtain rfl := Option.some.inj last
        have eA : upsilon (l + ↑(k+1)) = upsilon (l + ↑k + 1) := by rw [cast_succ_add₂₀]
        have eG : IsEps (upsilon (l + ↑(k+1))) := by rw [eA]; exact upsilon_succ_eps _
        have mx : max (upsilon (l + ↑(k+1))) 1 = upsilon (l + ↑(k+1)) :=
          max_eq_left (one_lt_of_eps eG).le
        rw [eA, segmentMu_endpoint] at bmu
        have top : infOp (max (upsilon (l + ↑(k+1))) 1) = upsilon (l + ↑k + 1 + 1) := by
          rw [← upsilon_add_one, cast_succ_add₂₀]
        have ht : IsE1 (max (upsilon (l + ↑(k+1))) 1) := isE1_max (upsilon_zero_or_eps _)
        rw [e2]
        rcases bmu.lt_or_eq with bI | broot
        · have bI' : b < infOp (max (upsilon (l + ↑(k+1))) 1) := by rw [top]; exact bI
          have lo1 : max (upsilon (l + ↑(k+1))) 1 < mnfHead b := by rw [mx]; exact aβ
          have E1 := tsBase_single_eq ht p1 m1 lo1 (hb1.trans_lt bI') (by rw [mx]; exact F)
          have eb := evalBase_of_between L lo1 (hb1.trans_lt bI')
          have hT := case4_join ht pb lo1 bI' (by simpa using E1) (.inl rfl)
            (fun k ⟨e', _, h'⟩ => n3 _ eb (by rw [pv]; exact aβ) k ⟨e', h'⟩)
          have br : (k+1 = 0) ∨ (max (upsilon (l + ↑(k+1))) 1) ^ ω ≤ b := by
            right; rw [mx]; exact (mult_ge_powOmega eG m1 aβ).trans hb1
          simpa using case4_finish L hT (lo1.trans_le hb1) bI' br
        · -- `β = υ_{λ+m+1}`
          subst broot
          rw [← cast_succ_add₂₀]
          exact (thm_3_36_root L (k+1)).1
    · -- `α` ends in a reference chain
      have ea : a' = a := by
        have k3 := congrArg List.getLast? e2
        rw [List.getLast?_concat, List.getLast?_append, R.facts.1] at k3
        exact (Option.some.inj (by simpa using k3)).symm
      subst ea
      obtain ⟨_, ta, ea, au, Fc⟩ := R.facts
      rw [segmentMu_interior L ta au] at bmu
      have ht : IsE1 (max (upsilon (l + m)) 1) := isE1_max (upsilon_zero_or_eps _)
      have μI : muBase (max (upsilon (l + m)) 1) a' < infOp (max (upsilon (l + m)) 1) := by
        have k := (evalMuBounds ht ea ta au).2
        rwa [infOp_eq_of_mem_Ico ht (.inr ea) ta.le au] at k
      have bI := bmu.trans_lt μI
      -- singleton blocks along the chain
      obtain ⟨c0, c', hc0⟩ := List.exists_cons_of_ne_nil R.ne_nil
      have hhead : ∀ x ∈ c.head?, x ≠ evalRoot x := by
        intro x hx
        rw [hc0] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have k := Fc c0 (by rw [hc0]; simp)
        rw [evalRoot_of_between L k.1 k.2]
        exact ne_of_gt ((le_max_left _ _).trans_lt k.1)
      have τ0 : (segPrefix l m).getLast?.getD (evalBase (c.headD 1)) =
          max (upsilon (l + m)) 1 := by
        cases m with
        | zero =>
          rw [hc0]
          have k := Fc c0 (by rw [hc0]; simp)
          simp only [segPrefix, List.getLast?_nil, Option.getD_none, List.headD_cons]
          exact evalBase_of_between L k.1 k.2
        | succ n =>
          rw [segPrefix_last₁₉, Option.getD_some]
          have eG : IsEps (upsilon (l + ↑(n+1))) := by
            rw [cast_succ_add₂₀]; exact upsilon_succ_eps _
          exact (max_eq_left (one_lt_of_eps eG).le).symm
      rw [e2] at blocks
      have S := single_of_blocks L hhead τ0 blocks
      have Ea := chain_of_single ht R S
      -- the final block, and base change to `τ`
      have ha : IsE1 a' := .inr ea
      have bI' : mnfHead b < infOp a' := by
        rw [infOp_eq_of_mem_Ico ht ha ta.le au]; exact hb1.trans_lt bI
      have Sb := tsBase_single_eq ha p1 m1 aβ bI' F
      have E1 := tsBase_step_of_single ht ea ta p1 m1 aβ (hb1.trans_lt bI) (hb1.trans bmu) Sb
      rw [Ea] at E1
      have lo1 := ta.trans aβ
      have eb := evalBase_of_between L lo1 (hb1.trans_lt bI)
      obtain ⟨cc, hcc⟩ := List.getLast?_eq_some_iff.mp R.facts.1
      have hT := case4_join ht pb lo1 bI E1 (.inr ⟨cc, a', hcc, bmu⟩)
        (fun k ⟨e', _, h'⟩ => n3 _ eb (by rw [pv]; exact aβ) k ⟨e', h'⟩)
      have br : m = 0 ∨ (max (upsilon (l + m)) 1) ^ ω ≤ b :=
        .inr ((pow_omega_lt_eps ht ea ta).le.trans (aβ.le.trans hb1))
      rw [e2]
      exact case4_finish L hT (lo1.trans_le hb1) bI br

#print axioms tsMult_ne_nil
#print axioms tsBase_step_of_single
#print axioms tsBase_single_eq
#print axioms chain_of_single
#print axioms evalRoot_of_between
#print axioms segPrefix_evalRoots
#print axioms blocks_of_none
#print axioms final_mem
#print axioms single_of_blocks
#print axioms join_tail
#print axioms case4_join
#print axioms case4_finish
#print axioms core_case4_zero
end LogicUnity.CrossRepo.Wilken2021
