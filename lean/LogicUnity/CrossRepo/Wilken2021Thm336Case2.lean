import LogicUnity.CrossRepo.Wilken2021Thm336Core
/-!
# W18 — Def. 3.35 case 2 is inverted by Def. 3.20 (the case-2 lift, at the level of `tsτ`)

Thm. 3.20, case 2 of [59]: if `α⌢β ∈ TS` with `β =MNF β₁·…·β_k`, `β₁ ≤ αₙ`, and `ts(ᾱ) = α`,
then `ts(ᾱ·β) = α⌢β`. Here this is proved for `tsτ` whenever `αₙ` is an epsilon of the
reference part (`case2_join_base`), by induction on the MNF factor list of `β`:
* the first factor attaches by Def. 3.20.2.1 (`tsJoin_pos`): `αₙ ∈ E_{>αₙ₋₁}`, `β₁ ≤ µτ_{αₙ}`;
* each later factor `β_{j+1}` merges into the last entry: Def. 3.20.2.2 with candidate
  `[π·β_{j+1}]` (`π = β₁⋯β_j`) accepted at `αₙ`, because `π·β_{j+1} ≤ β ≤ µτ_{αₙ}`. By MNF
  uniqueness `π` is never an epsilon above `αₙ`, so 2.1 never fires.
The required divisibility `log(β_{j+1}) ∣ log(ᾱ·π)` comes from Lemma 3.21(2): the last factor
of `ᾱ` is `αₙ` (`dvd_log_of_last_eps`).

`case2_lift_main` lifts this to `ts` (Def. 3.24) on the main branch of a υ-segment.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a x : TSOrd}

private theorem powlog₈ {y : TSOrd} (p : IsAddPrincipal y) : ω ^ log ω y = y := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem epsMult₈ {y : TSOrd} (e : IsEps y) : IsMultPrincipal y := by
  have p := isPrincipal_mul_omega0_opow_opow y
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

private theorem epsP₈ {y : TSOrd} (e : IsEps y) : IsAddPrincipal y :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

/-- An MNF factor is `ω^q` with `q` additively principal. -/
theorem log_factor_principal {y : TSOrd} (m : IsMultPrincipal y) (p : IsAddPrincipal y) :
    IsPrincipal (· + ·) (log ω y) ∧ log ω y ≠ 0 := by
  rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp m.1 with h | ⟨e, he⟩
  · exfalso
    have k : (1 : TSOrd) + 1 < y := p.1 m.2 m.2
    rw [one_add_one_eq_two] at k
    exact absurd h (not_le.mpr k)
  · simp only at he
    rw [← he, log_opow one_lt_omega0]
    exact ⟨isPrincipal_add_omega0_opow e, (opow_pos _ omega0_pos).ne'⟩

private theorem dvd_of_le_principal {q q' : TSOrd} (pq : IsPrincipal (· + ·) q) (q0 : q ≠ 0)
    (pq' : IsPrincipal (· + ·) q') (q0' : q' ≠ 0) (h : q ≤ q') : q ∣ q' := by
  obtain ⟨e, rfl⟩ := principal_eq_opow pq q0
  obtain ⟨e', rfl⟩ := principal_eq_opow pq' q0'
  exact opow_dvd_opow _ ((opow_le_opow_iff_right one_lt_omega0).mp h)

/-- `q` divides the exponent of an MNF product all of whose factors are `≥ ω^q`. -/
theorem dvd_log_prod {q : TSOrd} (pq : IsPrincipal (· + ·) q) (q0 : q ≠ 0) :
    ∀ g : List TSOrd, InMNF g → (∀ y ∈ g, ω ^ q ≤ y) → q ∣ log ω g.prod := by
  intro g
  induction g with
  | nil => intro _ _; simp
  | cons y g ih =>
    intro hg hy
    have hg' : InMNF g := ⟨(List.pairwise_cons.mp hg.1).2, fun z hz => hg.2 z (by simp [hz])⟩
    obtain ⟨my, py⟩ := hg.2 y (by simp)
    have pg := mnf_prod_principal hg'
    rw [List.prod_cons, ← powlog₈ py, ← powlog₈ pg, ← opow_add, log_opow one_lt_omega0]
    refine dvd_add ?_ (ih hg' fun z hz => hy z (by simp [hz]))
    obtain ⟨pl, l0⟩ := log_factor_principal my py
    refine dvd_of_le_principal pq q0 pl l0 ?_
    have k := hy y (by simp)
    rw [← powlog₈ py] at k
    exact (opow_le_opow_iff_right one_lt_omega0).mp k

/-- **Lemma 3.21(2) consequence**: if `tsτ(x)` ends in an epsilon `a`, the last factor of `x`
is `a`, so every `q` with `ω^q ≤ a` divides `log x`. -/
theorem dvd_log_of_last_eps (ht : IsE1 t) (px : IsAddPrincipal x) (tx : t ≤ x)
    (xu : x < infOp t) (x1 : 1 < x) {c : List TSOrd} (E : tsBase t x = c ++ [a])
    (ea : IsEps a) {q : TSOrd} (pq : IsPrincipal (· + ·) q) (q0 : q ≠ 0) (qa : ω ^ q ≤ a) :
    q ∣ log ω x := by
  have L0 : log ω x ≠ 0 := by
    intro z; have Y := powlog₈ px; rw [z, opow_zero] at Y; exact x1.ne Y
  obtain ⟨⟨w, q1⟩, S⟩ := exists_lastSplit _ L0
  obtain ⟨r, z, Ez, _, _, _, w', S'⟩ := (lemma_3_21_full ht px tx xu).2.2.1 w q1 S
  rw [E] at Ez
  obtain ⟨_, hz⟩ := List.append_singleton_inj.mp Ez
  subst hz
  have la : log ω a = a := by
    have e := ea; unfold IsEps at e
    conv_lhs => rw [← e]
    exact log_opow one_lt_omega0 a
  rw [la] at S'
  obtain ⟨e1, p1, n1, d1⟩ := S'
  -- the last split of an additive principal `a` is trivial: `q1 = a`
  have q1z : q1 = a := by
    have le1 : q1 ≤ a := by rw [e1]; exact le_add_self
    rcases le1.lt_or_eq with h | h
    · exfalso
      have wz : w' < a := by
        rcases (show w' ≤ a by rw [e1]; exact le_self_add).lt_or_eq with k | k
        · exact k
        · exfalso
          have k2 : a + q1 = a + 0 := by rw [add_zero]; nth_rewrite 2 [e1]; rw [k]
          exact n1 (add_left_cancel k2)
      have k : w' + q1 < a := (principal_of_eps ea) wz h
      exact (lt_irrefl a) (by nth_rewrite 1 [e1]; exact k)
    · exact h
  subst q1z
  obtain ⟨pz, z0⟩ := (show IsPrincipal (· + ·) q1 ∧ q1 ≠ 0 from ⟨p1, n1⟩)
  have qz : q ≤ q1 := by
    have k := qa
    unfold IsEps at ea
    rw [← ea] at k
    exact (opow_le_opow_iff_right one_lt_omega0).mp k
  have dq := dvd_of_le_principal pq q0 pz z0 qz
  rw [S.1]
  exact dvd_add (dvd_trans dq S.2.2.2) dq

private theorem mul_lt_inf {I u v : TSOrd} (m : IsMultPrincipal I) (hu : u < I) (hv : v < I) :
    u * v < I := by
  have k : u * v < I := m.1 hu hv
  exact k

/-- **Def. 3.35 case 2 inverted at the level of `tsτ`**: if `tsτ(x) = c⌢a` with `a ∈ E_{>c}`,
and `g` is an MNF list with entries `≤ a` and product `≤ µτ_a`, then
`tsτ(x·∏g) = tsτ(x)⌢∏g`. -/
theorem case2_join_base (ht : IsE1 t) (px : IsAddPrincipal x) (tx : t < x) (xu : x < infOp t)
    {c : List TSOrd} (E : tsBase t x = c ++ [a]) (ea : IsEps a)
    (prev : c.reverse.headD t < a) (ta : t < a) (au : a < infOp t) :
    ∀ g : List TSOrd, g ≠ [] → InMNF g → (∀ y ∈ g, y ≤ a) → g.prod ≤ muBase t a →
      tsBase t (x * g.prod) = tsBase t x ++ [g.prod] := by
  have x1 : 1 < x := lt_of_le_of_lt (ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)) tx
  have dx := fun {q : TSOrd} (pq : IsPrincipal (· + ·) q) (q0 : q ≠ 0) (qa : ω ^ q ≤ a) =>
    dvd_log_of_last_eps ht px tx.le xu x1 E ea pq q0 qa
  have mI : IsMultPrincipal (infOp t) := epsMult₈ (opow_infOp ht)
  have μI : muBase t a < infOp t := by
    have k := (evalMuBounds ht ea ta au).2
    rwa [infOp_eq_of_mem_Ico ht (.inr ea) ta.le au] at k
  have rev : (c ++ [a]).reverse = a :: c.reverse := by simp
  intro g
  induction g using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton g y ih =>
    intro _ hg hle hμ
    have hg' : InMNF g := ⟨(List.pairwise_append.mp hg.1).1,
      fun z hz => hg.2 z (List.mem_append_left _ hz)⟩
    obtain ⟨my, py⟩ := hg.2 y (by simp)
    obtain ⟨pq, q0⟩ := log_factor_principal my py
    have ya : y ≤ a := hle y (by simp)
    have yI : y < infOp t := ya.trans_lt au
    have prodI : (g ++ [y]).prod < infOp t := hμ.trans_lt μI
    rw [List.prod_append, List.prod_singleton] at hμ prodI ⊢
    have pg := mnf_prod_principal hg'
    -- `ω^q = y` with `q ∣ log x`
    have dqx : log ω y ∣ log ω x := dx pq q0 (by rw [powlog₈ py]; exact ya)
    rcases List.eq_nil_or_concat g with rfl | ⟨g0, y0, hg0⟩
    · -- first factor: Def. 3.20.2.1
      simp only [List.prod_nil, one_mul] at hμ ⊢
      have u : x * ω ^ log ω y < infOp t := by rw [powlog₈ py]; exact mul_lt_inf mI xu yI
      have F := tsBase_mul_factor ht px tx pq q0 dqx u
      rw [powlog₈ py] at F
      rw [F, E]
      exact tsJoin_pos rev ⟨ea, prev, hμ⟩
    · -- later factors: Def. 3.20.2.2, candidate `[π·y]` accepted at `a`
      have gne : g ≠ [] := by rw [hg0]; simp
      have gle : ∀ z ∈ g, z ≤ a := fun z hz => hle z (List.mem_append_left _ hz)
      have yz : ∀ z ∈ g, y ≤ z := by
        intro z hz
        exact (List.pairwise_append.mp hg.1).2.2 z hz y (by simp)
      have πle : g.prod ≤ muBase t a := by
        have k : g.prod * 1 ≤ g.prod * y :=
          mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr py.2) zero_le
        rw [mul_one] at k
        exact k.trans hμ
      have IH := ih gne hg' gle πle
      set π := g.prod with hπ
      have pξ : IsAddPrincipal (x * π) := eval_mul_principal px pg
      have tξ : t < x * π := tx.trans_le (by
        have k : x * 1 ≤ x * π :=
          mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr pg.2) zero_le
        rwa [mul_one] at k)
      have ξI : x * π < infOp t := mul_lt_inf mI xu (πle.trans_lt μI)
      have dq : log ω y ∣ log ω (x * π) := by
        rw [← powlog₈ px, ← powlog₈ pg, ← opow_add, log_opow one_lt_omega0]
        exact dvd_add dqx (dvd_log_prod pq q0 g hg' fun z hz => by rw [powlog₈ py]; exact yz z hz)
      have u : x * π * ω ^ log ω y < infOp t := by
        rw [powlog₈ py]; exact mul_lt_inf mI ξI yI
      have F := tsBase_mul_factor ht pξ tξ pq q0 dq u
      rw [powlog₈ py] at F
      rw [mul_assoc] at F
      rw [F, IH, E]
      have rev2 : (c ++ [a] ++ [π]).reverse = π :: a :: c.reverse := by simp
      -- `π` is not an epsilon above `a`: otherwise MNF uniqueness gives `g = [π]`
      have notJ : ¬ (IsEps π ∧ (a :: c.reverse).headD t < π ∧ y ≤ muBase t π) := by
        rintro ⟨eπ, aπ, _⟩
        have e := mnf_unique hg' (show InMNF [π] from
          ⟨List.pairwise_singleton _ _, by simpa using And.intro (epsMult₈ eπ) (epsP₈ eπ)⟩)
          (by simp [hπ])
        have πa := gle π (by rw [e]; simp)
        exact absurd aπ (not_lt.mpr πa)
      rw [tsJoin_neg rev2 notJ]
      have yπ : y ≤ π := by
        obtain ⟨h0, g', hgc⟩ := List.exists_cons_of_ne_nil gne
        have hg'' : InMNF g' := by
          rw [hgc] at hg'
          exact ⟨(List.pairwise_cons.mp hg'.1).2, fun w hw => hg'.2 w (by simp [hw])⟩
        have p' := mnf_prod_principal hg''
        have k : h0 * 1 ≤ h0 * g'.prod :=
          mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr p'.2) zero_le
        rw [mul_one] at k
        rw [hπ, hgc, List.prod_cons]
        exact (yz h0 (by rw [hgc]; simp)).trans k
      have cand : tsCandidate π y = [π * y] := by
        unfold tsCandidate; rw [if_neg (not_lt.mpr yπ)]
      rw [tsInsertRev, cand]
      simp only [List.headD_cons]
      rw [if_pos hμ]
      simp

/-- **Def. 3.35 case 2 inverted by `ts`** (Def. 3.24), on the main branch of a υ-segment:
if `ts(x) = (υ_{λ+1},…,υ_{λ+m})⌢c⌢a` with `a ∈ E_{>c}` an entry of `tsτ(x)`, `β₁ ≤ a`, and
`β ≤ µτ_a`, then `ts(x·β) = ts(x)⌢β`. -/
theorem case2_lift_main {l : TSOrd} {m : ℕ} (e : upsilonSeg x = (l, m))
    (px : IsAddPrincipal x) (br : m = 0 ∨ (max (upsilon (l + m)) 1) ^ ω ≤ x)
    (tx : max (upsilon (l + m)) 1 < x)
    {c : List TSOrd} (E : tsBase (max (upsilon (l + m)) 1) x = c ++ [a]) (ea : IsEps a)
    (prev : c.reverse.headD (max (upsilon (l + m)) 1) < a)
    (ta : max (upsilon (l + m)) 1 < a)
    {b : TSOrd} (pb : IsAddPrincipal b) (b1 : 1 < b) (hb : mnfHead b ≤ a)
    (bm : b ≤ muBase (max (upsilon (l + m)) 1) a) :
    tsExt (x * b) = tsExt x ++ [b] := by
  have spec := upsilonSeg_spec x
  rw [e] at spec
  obtain ⟨L, lo, hi⟩ := spec
  dsimp only at L lo hi
  have ht : IsE1 (max (upsilon (l + m)) 1) := isE1_max (upsilon_zero_or_eps _)
  have top : infOp (max (upsilon (l + ↑m)) 1) = upsilon (l + ↑m + 1) := (upsilon_add_one _).symm
  have xu : x < infOp (max (upsilon (l + m)) 1) := by rw [top]; exact hi
  have au : a < infOp (max (upsilon (l + m)) 1) := by
    obtain ⟨r0, z0, E0, B0, z0x⟩ := tsBase_bounded ht px tx.le xu
    rw [E] at E0
    obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp E0
    exact z0x.trans_lt xu
  have hne := mnf_nonempty pb b1
  have hle : ∀ y ∈ mnfFactors b, y ≤ a := by
    intro y hy
    refine le_trans ?_ hb
    cases h : mnfFactors b with
    | nil => exact absurd h hne
    | cons z w =>
      rw [h] at hy
      unfold mnfHead; rw [h]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · have k := (mnf_normal b).1
        rw [h] at k
        exact (List.pairwise_cons.mp k).1 y hy
  have J := case2_join_base ht px tx xu E ea prev ta au (mnfFactors b) hne (mnf_normal b) hle
    (by rw [mnf_prod pb]; exact bm)
  rw [mnf_prod pb] at J
  have mI : IsMultPrincipal (infOp (max (upsilon (l + m)) 1)) := epsMult₈ (opow_infOp ht)
  have μI : muBase (max (upsilon (l + m)) 1) a < infOp (max (upsilon (l + m)) 1) := by
    have k := (evalMuBounds ht ea ta au).2
    rwa [infOp_eq_of_mem_Ico ht (.inr ea) ta.le au] at k
  have xb : x ≤ x * b := by
    have k : x * 1 ≤ x * b := mul_le_mul_of_nonneg_left b1.le zero_le
    rwa [mul_one] at k
  have xbu : x * b < upsilon (l + ↑m + 1) := by
    rw [← top]; exact mul_lt_inf mI xu (bm.trans_lt μI)
  have e' : upsilonSeg (x * b) = (l, m) := upsilonSeg_unique L (lo.trans xb) xbu
  rw [tsExt_eq_base e' (br.imp id (fun k => k.trans xb)), tsExt_eq_base e br, J,
    List.append_assoc]

#print axioms log_factor_principal
#print axioms dvd_log_prod
#print axioms dvd_log_of_last_eps
#print axioms case2_join_base
#print axioms case2_lift_main
end LogicUnity.CrossRepo.Wilken2021
