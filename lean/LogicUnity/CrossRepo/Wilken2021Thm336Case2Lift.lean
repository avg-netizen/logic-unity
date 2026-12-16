import LogicUnity.CrossRepo.Wilken2021Thm336Case2
/-!
# W18 — Def. 3.35 case 2 is inverted by `ts`, on all of `TS` (`core_case2`)

The case-2 component of `CoreOK` is discharged unconditionally. Let `α⌢β ∈ λ-TS`,
`β₁ ≤ αₙ`, `ts(x) = α`.
* `α = (υ_{λ+1},…,υ_{λ+m})⌢c` with `c ≠ ()` a reference chain: `x` lies on the main branch of
  its υ-segment (`ts_main_branch`). The roots `υ_{j+1}` split off the prefix (`split_roots`),
  and the band `γ < x < γ^ω` is impossible: there `x = γ·αₙ = αₙ > γ^ω`.
  Then `case2_lift_main` applies.
* `α = (υ_{λ+1},…,υ_{λ+m})`: `x = υ_{λ+m}` by injectivity of `ts`, and `γ·β < γ^ω` because
  every MNF factor of `β` is `≤ γ`. So `ts(γ·β) = α⌢β` by Def. 3.24.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {a x : TSOrd}

/-- Segment roots `υ_{j+1}`. -/
def IsRoot (y : TSOrd) : Prop := ∃ j, y = upsilon (j + 1)

theorem not_root_of_between {J y : TSOrd} (lo : upsilon J < y) (hi : y < upsilon (J + 1)) :
    ¬ IsRoot y := by
  rintro ⟨j, rfl⟩
  have h1 := upsilon_strictMono.lt_iff_lt.mp lo
  have h2 := upsilon_strictMono.lt_iff_lt.mp hi
  have h3 : J ≤ j := Order.lt_add_one_iff.mp h1
  have h4 : j + 1 ≤ J := Order.lt_add_one_iff.mp h2
  exact absurd ((Order.lt_add_one_iff.mpr le_rfl : j < j + 1).trans_le (h4.trans h3))
    (lt_irrefl _)

theorem segPrefix_roots (l : TSOrd) (m : ℕ) : ∀ y ∈ segPrefix l m, IsRoot y := by
  induction m with
  | zero => simp [segPrefix]
  | succ m ih =>
    intro y hy
    rw [segPrefix] at hy
    rcases List.mem_append.mp hy with h | h
    · exact ih y h
    · exact ⟨l + m, by rw [List.mem_singleton.mp h]⟩

/-- Root prefixes split off uniquely. -/
theorem split_roots : ∀ (P1 P2 u v : List TSOrd), (∀ y ∈ P1, IsRoot y) → (∀ y ∈ P2, IsRoot y) →
    (∀ y ∈ u.head?, ¬ IsRoot y) → (∀ y ∈ v.head?, ¬ IsRoot y) →
    P1 ++ u = P2 ++ v → P1 = P2 ∧ u = v := by
  intro P1
  induction P1 with
  | nil =>
    intro P2 u v _ h2 hu _ e
    cases P2 with
    | nil => exact ⟨rfl, by simpa using e⟩
    | cons y P2 =>
      exfalso
      rw [List.nil_append] at e
      subst e
      exact hu y (by simp) (h2 y (by simp))
  | cons y P1 ih =>
    intro P2 u v h1 h2 hu hv e
    cases P2 with
    | nil =>
      exfalso
      rw [List.nil_append] at e
      rw [← e] at hv
      exact hv y (by simp) (h1 y (by simp))
    | cons y' P2 =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨k1, k2⟩ := ih P2 u v (fun z hz => h1 z (by simp [hz]))
        (fun z hz => h2 z (by simp [hz])) hu hv e
      exact ⟨by rw [k1], k2⟩

private theorem chain_not_root {t : TSOrd} {l : TSOrd} {m : ℕ}
    (ht : t = max (upsilon (l + m)) 1) {c : List TSOrd} {e : TSOrd} (R : RefEnd t c e) :
    ∀ y ∈ c, ¬ IsRoot y := by
  intro y hy
  obtain ⟨lo, hi⟩ := R.facts.2.2.2.2 y hy
  rw [ht, ← upsilon_add_one] at hi
  rw [ht] at lo
  exact not_root_of_between ((le_max_left _ _).trans_lt lo) hi

private theorem cast_succ_add₉ (l : TSOrd) (k : ℕ) : l + ((k+1 : ℕ) : TSOrd) = l + ↑k + 1 := by
  rw [Nat.cast_succ, add_assoc]

private theorem segPrefix_last (l : TSOrd) (k : ℕ) :
    (segPrefix l (k+1)).getLast? = some (upsilon (l + ↑(k+1))) := by
  rw [segPrefix, List.getLast?_concat, cast_succ_add₉]

private theorem epsMult₉ {y : TSOrd} (e : IsEps y) : IsMultPrincipal y := by
  have p := isPrincipal_mul_omega0_opow_opow y
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

/-- **Branch identification**: if `ts(x)` is a `λ-TS` prefix ending in a nonempty reference
chain, then `x` lies on the main branch of segment `(λ, m)` and `tsτ(x)` is that chain. -/
theorem ts_main_branch {l : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    {c : List TSOrd} (R : RefEnd (max (upsilon (l + m)) 1) c a)
    (px : IsAddPrincipal x) (hx : tsExt x = segPrefix l m ++ c) :
    ∃ l', upsilonSeg x = (l', m) ∧ max (upsilon (l' + m)) 1 = max (upsilon (l + m)) 1 ∧
      (m = 0 ∨ (max (upsilon (l' + m)) 1) ^ ω ≤ x) ∧
      tsBase (max (upsilon (l' + m)) 1) x = c := by
  obtain ⟨⟨l', m'⟩, e⟩ : ∃ q, upsilonSeg x = q := ⟨_, rfl⟩
  have spec := upsilonSeg_spec x
  rw [e] at spec
  obtain ⟨L', lo', hi'⟩ := spec
  dsimp only at L' lo' hi'
  have ht' : IsE1 (max (upsilon (l' + m')) 1) := isE1_max (upsilon_zero_or_eps _)
  have top' : infOp (max (upsilon (l' + ↑m')) 1) = upsilon (l' + ↑m' + 1) :=
    (upsilon_add_one _).symm
  have cnr := chain_not_root rfl R
  have cne := R.ne_nil
  obtain ⟨c', hc'⟩ := List.getLast?_eq_some_iff.mp R.facts.1
  have anr : ¬ IsRoot a := cnr a (by rw [hc']; simp)
  by_cases br : m' = 0 ∨ (max (upsilon (l' + m')) 1) ^ ω ≤ x
  · rw [tsExt_eq_base e br] at hx
    have x1 : 1 ≤ x := Order.one_le_iff_ne_zero.mpr px.2
    have tx : max (upsilon (l' + m')) 1 ≤ x := max_le lo' x1
    have xu : x < infOp (max (upsilon (l' + m')) 1) := by rw [top']; exact hi'
    obtain ⟨_, _, _, ⟨rr, zz, ET, _, Brr⟩, _⟩ := lemma_3_21_full ht' px tx xu
    rw [ET, hc', ← List.append_assoc, ← List.append_assoc] at hx
    obtain ⟨hx1, rfl⟩ := List.append_singleton_inj.mp hx
    have rrnr : ∀ y ∈ rr, ¬ IsRoot y := by
      intro y hy
      obtain ⟨_, ty, yx⟩ := Brr y hy
      exact not_root_of_between ((le_max_left _ _).trans_lt ty) (yx.trans hi')
    have headnr : ∀ (w : List TSOrd), (∀ y ∈ w, ¬ IsRoot y) → ∀ y ∈ (w ++ [zz]).head?, ¬ IsRoot y := by
      intro w hw y hy
      cases w with
      | nil => simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
               subst hy; exact anr
      | cons w0 w => simp only [List.cons_append, List.head?_cons, Option.mem_def,
                       Option.some.injEq] at hy
                     subst hy; exact hw _ (by simp)
    have full : segPrefix l' m' ++ (rr ++ [zz]) = segPrefix l m ++ (c' ++ [zz]) := by
      rw [← List.append_assoc, hx1, List.append_assoc]
    obtain ⟨P, T⟩ := split_roots _ _ _ _ (segPrefix_roots l' m') (segPrefix_roots l m)
      (headnr rr rrnr) (headnr c' (fun y hy => cnr y (by rw [hc']; simp [hy]))) full
    have mm : m' = m := by
      have k := congrArg List.length P
      rwa [segPrefix_length, segPrefix_length] at k
    subst mm
    have hτ : max (upsilon (l' + m')) 1 = max (upsilon (l + m')) 1 := by
      cases m' with
      | succ k =>
        have k1 := segPrefix_last l' k
        rw [P, segPrefix_last] at k1
        rw [Option.some.inj k1]
      | zero =>
        -- compare the heads: both lie in segment `(λ', 0)` and `(λ, 0)`
        simp only [Nat.cast_zero, add_zero] at *
        obtain ⟨y0, w0, hy⟩ := List.exists_cons_of_ne_nil cne
        obtain ⟨h0, w1, E0, th⟩ := tsBase_head_ge ht' px tx xu
        rw [ET, T, ← hc', hy] at E0
        obtain ⟨rfl, _⟩ := List.cons.inj E0
        have mem : y0 ∈ c := by rw [hy]; simp
        obtain ⟨lo0, hi0⟩ := R.facts.2.2.2.2 y0 mem
        have yx : y0 ≤ x := by
          obtain ⟨r1, z1, E1, B1, z1x⟩ := tsBase_bounded ht' px tx xu
          have mem' : y0 ∈ tsBase (max (upsilon l') 1) x := by rw [ET, T, ← hc']; exact mem
          rw [E1] at mem'
          rcases List.mem_append.mp mem' with k | k
          · exact (B1 _ k).le
          · rw [List.mem_singleton.mp k]; exact z1x
        have s1 : upsilonSeg y0 = (l', 0) := upsilonSeg_unique L'
          (by simpa using (le_max_left _ _).trans th) (by simpa using yx.trans_lt hi')
        have s2 : upsilonSeg y0 = (l, 0) := upsilonSeg_unique L
          (by simpa using ((le_max_left _ _).trans_lt lo0).le)
          (by have k := hi0; rw [← upsilon_add_one] at k; simpa using k)
        rw [s1] at s2
        rw [(Prod.mk.inj s2).1]
    refine ⟨l', e, hτ, br, ?_⟩
    rw [ET, T, ← hc']
  · exfalso
    rw [not_or, not_le] at br
    obtain ⟨m0, xl⟩ := br
    rw [tsExt_eq_seg e, if_neg m0] at hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
    have eG : IsEps (upsilon (l' + ↑(k+1))) := by rw [cast_succ_add₉]; exact upsilon_succ_eps _
    have mx : max (upsilon (l' + ↑(k+1))) 1 = upsilon (l' + ↑(k+1)) :=
      max_eq_left (one_lt_of_eps eG).le
    rw [mx] at xl
    split_ifs at hx with h1
    · -- `x = γ`: the last entry would be a root
      have k1 := congrArg List.getLast? hx
      rw [segPrefix_last, hc', ← List.append_assoc, List.getLast?_concat] at k1
      exact anr ⟨l' + ↑k, by rw [← Option.some.inj k1, cast_succ_add₉]⟩
    · -- the band: `x = γ·αₙ = αₙ > γ^ω`
      rw [hc', ← List.append_assoc] at hx
      obtain ⟨P0, ea'⟩ := List.append_singleton_inj.mp hx
      have P1 : segPrefix l' (k+1) ++ [] = segPrefix l m ++ c' := by rw [List.append_nil]; exact P0
      obtain ⟨P, T⟩ := split_roots _ _ _ _ (segPrefix_roots _ _) (segPrefix_roots _ _)
        (by simp) (fun y hy => cnr y (by
          rw [hc']; cases c' with
          | nil => simp at hy
          | cons z w => simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                        subst hy; simp)) P1
      have mm : k + 1 = m := by
        have kk := congrArg List.length P
        rwa [segPrefix_length, segPrefix_length] at kk
      subst mm
      have γeq : upsilon (l' + ↑(k+1)) = upsilon (l + ↑(k+1)) := by
        have k1 := segPrefix_last l' k
        rw [P, segPrefix_last] at k1
        exact (Option.some.inj k1).symm
      obtain ⟨_, ta, ea, au, _⟩ := R.facts
      rw [← γeq, mx] at ta
      have pγ : IsAddPrincipal (upsilon (l' + ↑(k+1))) :=
        ⟨principal_of_eps eG, (zero_lt_one.trans (one_lt_of_eps eG)).ne'⟩
      have γx : upsilon (l' + ↑(k+1)) < x := lt_of_le_of_ne lo' (Ne.symm h1)
      obtain ⟨qx, _, _, _⟩ := principal_quotient pγ px γx
      rw [ea', mul_absorb (epsMult₉ ea) (zero_lt_one.trans (one_lt_of_eps eG)) ta] at qx
      have big := pow_omega_lt_eps (.inr eG) ea ta
      rw [qx] at big
      exact absurd xl (not_lt.mpr big.le)

/-- A product of MNF factors `≤ γ` is at most `γ^n`. -/
private theorem prod_le_npow {γ : TSOrd} : ∀ g : List TSOrd, (∀ y ∈ g, y ≤ γ) →
    g.prod ≤ γ ^ g.length := by
  intro g
  induction g with
  | nil => intro _; simp
  | cons y g ih =>
    intro h
    rw [List.prod_cons, List.length_cons, pow_succ']
    calc y * g.prod ≤ γ * g.prod := mul_le_mul_of_nonneg_right (h y (by simp)) zero_le
      _ ≤ γ * γ ^ g.length := mul_le_mul_of_nonneg_left (ih fun z hz => h z (by simp [hz])) zero_le

/-- `γ·β < γ^ω` when every MNF factor of `β` is `≤ γ`. -/
theorem mul_lt_powOmega {γ b : TSOrd} (g1 : 1 < γ) (pb : IsAddPrincipal b) (hb : mnfHead b ≤ γ) :
    γ * b < γ ^ ω := by
  have hle : ∀ y ∈ mnfFactors b, y ≤ γ := by
    intro y hy
    refine le_trans ?_ hb
    cases h : mnfFactors b with
    | nil => rw [h] at hy; simp at hy
    | cons z w =>
      rw [h] at hy
      unfold mnfHead; rw [h]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · have k := (mnf_normal b).1
        rw [h] at k
        exact (List.pairwise_cons.mp k).1 y hy
  have k := prod_le_npow (mnfFactors b) hle
  rw [mnf_prod pb, ← opow_natCast] at k
  calc γ * b ≤ γ * γ ^ ((mnfFactors b).length : TSOrd) := mul_le_mul_of_nonneg_left k zero_le
    _ = γ ^ (((mnfFactors b).length + 1 : ℕ) : TSOrd) := by
        rw [opow_natCast, opow_natCast, pow_succ']
    _ < γ ^ ω := (opow_lt_opow_iff_right g1).mpr (natCast_lt_omega0 _)

/-- **Def. 3.35 case 2 is inverted by `ts`** (Thm. 3.20 case 2 of [59]), on all of `λ-TS`:
the case-2 component of `CoreOK`. -/
theorem core_case2 {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c2 : EvalC2 p b) : ∀ x, IsAddPrincipal x → tsExt x = p → tsExt (x * b) = p ++ [b] := by
  intro x px hx
  obtain ⟨L, b0, pb, h⟩ := hs
  rcases h with ⟨e, _, _⟩ | ⟨r, a, e, ⟨_, m, c, e2, hc⟩, b1, bmu⟩
  · have k : p ++ [b] = [] ++ [b0] := e
    exact absurd (List.append_singleton_inj.mp k).1 c2.1
  have hk0 : p ++ [b] = (r ++ [a]) ++ [b0] := by rw [e]; simp
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hk0
  clear hk0 e
  have ha : mnfHead b ≤ a := by
    have k2 := c2.2
    unfold evalPrev at k2
    rwa [List.getLast?_concat] at k2
  rcases hc with rfl | ⟨a', R⟩
  · -- `α = (υ_{λ+1},…,υ_{λ+m})`
    rw [List.append_nil] at e2
    cases m with
    | zero => simp [segPrefix] at e2
    | succ k =>
      have last := congrArg List.getLast? e2
      rw [List.getLast?_concat, segPrefix_last] at last
      obtain rfl := Option.some.inj last
      have eG : IsEps (upsilon (l + ↑(k+1))) := by rw [cast_succ_add₉]; exact upsilon_succ_eps _
      have pγ : IsAddPrincipal (upsilon (l + ↑(k+1))) :=
        ⟨principal_of_eps eG, (zero_lt_one.trans (one_lt_of_eps eG)).ne'⟩
      have root := (thm_3_36_root L k).1
      rw [← cast_succ_add₉] at root
      rw [e2, ← root] at hx
      obtain rfl := tsExt_injective px pγ hx
      rw [e2]
      have g1 := one_lt_of_eps eG
      have xb : upsilon (l + ↑(k+1)) < upsilon (l + ↑(k+1)) * b := by
        simpa using mul_lt_mul_of_pos_left b1 (zero_lt_one.trans g1)
      have bw := mul_lt_powOmega g1 pb ha
      have nxt : upsilon (l + ↑(k+1)) ^ ω < upsilon (l + ↑(k+1) + 1) :=
        pow_omega_lt_eps (.inr eG) (upsilon_succ_eps _)
          (upsilon_lt_add_one (upsilon_zero_or_eps _))
      have es : upsilonSeg (upsilon (l + ↑(k+1)) * b) = (l, k+1) :=
        upsilonSeg_unique L xb.le (bw.trans nxt)
      rw [tsExt_eq_seg es, if_neg (Nat.succ_ne_zero k), if_neg xb.ne', if_pos bw,
        Ordinal.mul_div_cancel _ pγ.2]
  · -- `α` ends in a reference chain
    have ea : a' = a := by
      have k3 := congrArg List.getLast? e2
      rw [List.getLast?_concat, List.getLast?_append, R.facts.1] at k3
      exact (Option.some.inj (by simpa using k3)).symm
    subst ea
    rw [e2] at hx ⊢
    obtain ⟨l', es, hτ, br, E⟩ := ts_main_branch L R px hx
    obtain ⟨c', hc'⟩ := List.getLast?_eq_some_iff.mp R.facts.1
    obtain ⟨_, ta, ea, au, _⟩ := R.facts
    have prev : c'.reverse.headD (max (upsilon (l + m)) 1) < a' := by
      rcases List.eq_nil_or_concat c' with h0 | ⟨c'', y, h0⟩
      · rw [h0]; simpa using ta
      · rw [List.concat_eq_append] at h0
        have R2 := R
        rw [hc', h0] at R2
        obtain ⟨e', R', ya, _⟩ := R2.snoc_inv (by simp)
        have k4 := R'.facts.1
        rw [List.getLast?_concat] at k4
        rw [← Option.some.inj k4] at ya
        rw [h0]; simpa using ya
    have bm : b ≤ muBase (max (upsilon (l + m)) 1) a' := by
      rw [← segmentMu_interior L ta au]; exact bmu
    rw [← hτ] at ta prev bm
    rw [hc'] at E
    have T := case2_lift_main es px br (by
      obtain ⟨r1, z1, E1, _, z1x⟩ := tsBase_bounded (isE1_max (upsilon_zero_or_eps _)) px
        (max_le (by
          have s := upsilonSeg_spec x
          rw [es] at s
          exact s.2.1) (Order.one_le_iff_ne_zero.mpr px.2))
        (by have s := upsilonSeg_spec x; rw [es] at s; rw [← upsilon_add_one]; exact s.2.2)
      rw [E] at E1
      obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp E1
      exact ta.trans_le z1x) E ea prev ta pb b1 (ha.trans le_rfl) bm
    rw [T, hx]

#print axioms not_root_of_between
#print axioms segPrefix_roots
#print axioms split_roots
#print axioms ts_main_branch
#print axioms mul_lt_powOmega
#print axioms core_case2
end LogicUnity.CrossRepo.Wilken2021
