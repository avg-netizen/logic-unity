import LogicUnity.CrossRepo.Wilken2021Thm336RestCase3
/-!
# W19 — Def. 3.35 case 3 on all of `λ-TS` (`core_case3`)

* `ts_main_branch_long`: if `ts(x) = (υ_{λ+1},…,υ_{λ+m})⌢u` with `|u| ≥ 2` and the head of `u`
  inside segment `(λ, m)`, then `x` lies on the main branch and `tsτ(x) = u`. This generalizes
  W18's `ts_main_branch`, whose tail had to be a reference chain.
* `case3_shape`: in case 3 the sequence has the form
  `(υ_{λ+1},…,υ_{λ+m})⌢c⌢(β)`, with `c` empty or a reference chain ending in `a < β₁` with
  `β ≤ µ_a`, and `τ < β₁ ≤ β < τ^∞` (`τ = υ_{λ+m}` or `1`). `β` is never a root `υ_{j+1}`,
  since roots are epsilons and `β` has at least two MNF factors.
* `core_case3`: TS-membership of `h_{β₂}(α⌢β₁) = α⌢sk_{β₂}(β₁)` and the lift
  `ts(x·β') = α⌢β` whenever `ts(x) = h_{β₂}(α⌢β₁)`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {x : TSOrd}

private theorem cast_succ_add₁₉ (l : TSOrd) (k : ℕ) : l + ((k+1 : ℕ) : TSOrd) = l + ↑k + 1 := by
  rw [Nat.cast_succ, add_assoc]

theorem segPrefix_last₁₉ (l : TSOrd) (k : ℕ) :
    (segPrefix l (k+1)).getLast? = some (upsilon (l + ↑(k+1))) := by
  rw [segPrefix, List.getLast?_concat, cast_succ_add₁₉]

private theorem mul_lt_mult₂ {I u v : TSOrd} (m : IsMultPrincipal I) (hu : u < I) (hv : v < I) :
    u * v < I := by
  have k : u * v < I := m.1 hu hv
  exact k

private theorem le_mul_of_principal₂ {u v : TSOrd} (pv : IsAddPrincipal v) : u ≤ u * v := by
  have k : u * 1 ≤ u * v := mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr pv.2) zero_le
  rwa [mul_one] at k

/-- **Branch identification for tails of length `≥ 2`.** -/
theorem ts_main_branch_long {l : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    {u : List TSOrd} {y0 y1 : TSOrd} {w : List TSOrd} (hu : u = y0 :: y1 :: w)
    (lo : max (upsilon (l + m)) 1 < y0) (hi : y0 < upsilon (l + m + 1))
    (px : IsAddPrincipal x) (hx : tsExt x = segPrefix l m ++ u) :
    ∃ l', upsilonSeg x = (l', m) ∧ max (upsilon (l' + m)) 1 = max (upsilon (l + m)) 1 ∧
      (m = 0 ∨ (max (upsilon (l' + m)) 1) ^ ω ≤ x) ∧
      tsBase (max (upsilon (l' + m)) 1) x = u ∧ segPrefix l' m = segPrefix l m := by
  have y0nr : ¬ IsRoot y0 := not_root_of_between ((le_max_left _ _).trans_lt lo) hi
  have headu : ∀ y ∈ u.head?, ¬ IsRoot y := by
    intro y hy
    rw [hu] at hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]; exact y0nr
  have noAll : ∀ P : List TSOrd, (∀ y ∈ P, IsRoot y) → P ≠ segPrefix l m ++ u := by
    intro P hP e
    exact y0nr (hP y0 (by rw [e, hu]; simp))
  obtain ⟨⟨l', m'⟩, e⟩ : ∃ q, upsilonSeg x = q := ⟨_, rfl⟩
  have spec := upsilonSeg_spec x
  rw [e] at spec
  obtain ⟨L', lo', hi'⟩ := spec
  dsimp only at L' lo' hi'
  have ht' : IsE1 (max (upsilon (l' + m')) 1) := isE1_max (upsilon_zero_or_eps _)
  have top' : infOp (max (upsilon (l' + ↑m')) 1) = upsilon (l' + ↑m' + 1) :=
    (upsilon_add_one _).symm
  by_cases br : m' = 0 ∨ (max (upsilon (l' + m')) 1) ^ ω ≤ x
  · rw [tsExt_eq_base e br] at hx
    have x1 : 1 ≤ x := Order.one_le_iff_ne_zero.mpr px.2
    have tx : max (upsilon (l' + m')) 1 ≤ x := max_le lo' x1
    have xu : x < infOp (max (upsilon (l' + m')) 1) := by rw [top']; exact hi'
    obtain ⟨_, _, _, ⟨rr, zz, ET, _, Brr⟩, _⟩ := lemma_3_21_full ht' px tx xu
    have hB : ∀ y ∈ (tsBase (max (upsilon (l' + m')) 1) x).head?, ¬ IsRoot y := by
      rw [ET]
      cases rr with
      | nil =>
        intro y hy
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        intro hz
        refine noAll (segPrefix l' m' ++ [zz]) ?_ (by rw [← hx, ET, List.nil_append])
        intro z hz'
        rcases List.mem_append.mp hz' with h | h
        · exact segPrefix_roots l' m' z h
        · rw [List.mem_singleton.mp h]; exact hz
      | cons y0' r =>
        intro y hy
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        obtain ⟨_, ty, yx⟩ := Brr y0' (by simp)
        exact not_root_of_between ((le_max_left _ _).trans_lt ty) (yx.trans hi')
    obtain ⟨P, T⟩ := split_roots _ _ _ _ (segPrefix_roots l' m') (segPrefix_roots l m) hB headu hx
    have mm : m' = m := by
      have k := congrArg List.length P
      rwa [segPrefix_length, segPrefix_length] at k
    subst mm
    have hτ : max (upsilon (l' + m')) 1 = max (upsilon (l + m')) 1 := by
      cases m' with
      | succ k =>
        have k1 := segPrefix_last₁₉ l' k
        rw [P, segPrefix_last₁₉] at k1
        rw [Option.some.inj k1]
      | zero =>
        obtain ⟨h0, w1, E0, th⟩ := tsBase_head_ge ht' px tx xu
        rw [T, hu] at E0
        obtain ⟨rfl, _⟩ := List.cons.inj E0
        have mem : y0 ∈ tsBase (max (upsilon (l' + ↑(0:ℕ))) 1) x := by rw [T, hu]; simp
        have yx : y0 ≤ x := by
          obtain ⟨r1, z1, E1, B1, z1x⟩ := tsBase_bounded ht' px tx xu
          rw [E1] at mem
          rcases List.mem_append.mp mem with k | k
          · exact (B1 _ k).le
          · rw [List.mem_singleton.mp k]; exact z1x
        have s1 : upsilonSeg y0 = (l', 0) := upsilonSeg_unique L'
          (by simpa using (le_max_left _ _).trans th) (by simpa using yx.trans_lt hi')
        have s2 : upsilonSeg y0 = (l, 0) := upsilonSeg_unique L
          (by simpa using ((le_max_left _ _).trans_lt lo).le) (by simpa using hi)
        rw [s1] at s2
        rw [(Prod.mk.inj s2).1]
    exact ⟨l', e, hτ, br, T, P⟩
  · exfalso
    rw [not_or, not_le] at br
    obtain ⟨m0, xl⟩ := br
    rw [tsExt_eq_seg e, if_neg m0] at hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
    have eG : IsEps (upsilon (l' + ↑(k+1))) := by rw [cast_succ_add₁₉]; exact upsilon_succ_eps _
    have mx : max (upsilon (l' + ↑(k+1))) 1 = upsilon (l' + ↑(k+1)) :=
      max_eq_left (one_lt_of_eps eG).le
    rw [mx] at xl
    split_ifs at hx with h1
    · exact noAll _ (segPrefix_roots l' (k+1)) hx
    · by_cases rq : IsRoot (x / upsilon (l' + ↑(k+1)))
      · refine noAll _ ?_ hx
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact segPrefix_roots _ _ z h
        · rw [List.mem_singleton.mp h]; exact rq
      · obtain ⟨_, T⟩ := split_roots _ _ _ _ (segPrefix_roots _ _) (segPrefix_roots l m)
          (fun y hy => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            rw [← hy]; exact rq) headu hx
        have k2 := congrArg List.length T
        rw [hu] at k2
        simp at k2

/-! ### MNF bookkeeping -/

theorem mnf_two {b : TSOrd} (h : 1 < (mnfFactors b).length) :
    ∃ b2 g, mnfFactors b = mnfHead b :: b2 :: g ∧ evalSecond b = b2 ∧
      mnfTail b = (b2 :: g).prod := by
  cases e : mnfFactors b with
  | nil => rw [e] at h; simp at h
  | cons b1 r =>
    cases r with
    | nil => rw [e] at h; simp at h
    | cons b2 g => exact ⟨b2, g, by simp [mnfHead, e], by simp [evalSecond, e], by simp [mnfTail, e]⟩

theorem mnf_not_eps {b : TSOrd} (pb : IsAddPrincipal b) (h : 1 < (mnfFactors b).length) :
    ¬ IsEps b := fun e => by
  rw [mnf_single (epsMult₁₉ e) pb] at h; simp at h

theorem mnfHead_le {b : TSOrd} (pb : IsAddPrincipal b) (h : 1 < (mnfFactors b).length) :
    mnfHead b ≤ b := by
  obtain ⟨b2, g, e, _⟩ := mnf_two h
  have m := mnf_normal b
  rw [e] at m
  have k := head_le_prod' m
  rwa [← e, mnf_prod pb] at k

theorem mnfTail_le {b : TSOrd} (pb : IsAddPrincipal b) : mnfTail b ≤ b := by
  have h0 : 1 ≤ mnfHead b := by
    rcases eq_or_ne (mnfHead b) 0 with e | e
    · have k := mnf_split pb
      rw [e, zero_mul] at k
      exact absurd k.symm pb.2
    · exact Order.one_le_iff_ne_zero.mpr e
  have k := mul_le_mul_of_nonneg_right h0 (zero_le (a := mnfTail b))
  rwa [one_mul, mnf_split pb] at k

theorem evalBase_of_between {l y : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (lo : max (upsilon (l + m)) 1 < y) (hi : y < infOp (max (upsilon (l + m)) 1)) :
    evalBase y = max (upsilon (l + m)) 1 := by
  rw [← upsilon_add_one] at hi
  rw [evalBase, evalRoot, upsilonSeg_unique L ((le_max_left _ _).trans lo.le) hi]

/-! ### The shape of a case-3 node -/

theorem case3_shape {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c3 : EvalC3 p b) :
    ∃ m : ℕ, ∃ c, p = segPrefix l m ++ c ∧
      (c = [] ∨ ∃ a, RefEnd (max (upsilon (l + m)) 1) c a ∧ a < mnfHead b ∧
        b ≤ muBase (max (upsilon (l + m)) 1) a) ∧
      max (upsilon (l + m)) 1 < mnfHead b ∧ b < infOp (max (upsilon (l + m)) 1) := by
  have pb := lamTS_last_principal hs
  have neps := mnf_not_eps pb c3.2.2.1
  obtain ⟨L, b0, _, h⟩ := hs
  rcases h with ⟨e, lo, hi⟩ | ⟨r, a, e, ⟨_, m, c, e2, hc⟩, _, bmu⟩
  · have k : p ++ [b] = [] ++ [b0] := e
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp k
    have hi' : b < upsilon (l + 1) :=
      lt_of_le_of_ne hi (fun h => neps (by rw [h]; exact upsilon_succ_eps l))
    have es : upsilonSeg b = (l, 0) :=
      upsilonSeg_unique L (by simpa using lo) (by simpa using hi')
    have pv : evalPrev [] b = max (upsilon (l + ((0 : ℕ) : TSOrd))) 1 := by
      simp only [evalPrev, List.getLast?_nil, Option.getD_none, List.headD_nil, evalBase,
        evalRoot, es]
    refine ⟨0, [], by simp [segPrefix], .inl rfl, ?_, ?_⟩
    · rw [← pv]; exact c3.1
    · rw [← upsilon_add_one]; simpa using hi'
  · have hk0 : p ++ [b] = (r ++ [a]) ++ [b0] := by rw [e]; simp
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hk0
    have pv : evalPrev (r ++ [a]) b = a := by simp [evalPrev]
    have aβ : a < mnfHead b := by have k := c3.1; rwa [pv] at k
    rcases hc with rfl | ⟨a', R⟩
    · rw [List.append_nil] at e2
      cases m with
      | zero => simp [segPrefix] at e2
      | succ k =>
        have last := congrArg List.getLast? e2
        rw [List.getLast?_concat, segPrefix_last₁₉] at last
        obtain rfl := Option.some.inj last
        have eA : upsilon (l + ↑(k+1)) = upsilon (l + ↑k + 1) := by rw [cast_succ_add₁₉]
        have eG : IsEps (upsilon (l + ↑k + 1)) := upsilon_succ_eps _
        rw [eA, segmentMu_endpoint] at bmu
        have mx : max (upsilon (l + ↑(k+1))) 1 = upsilon (l + ↑k + 1) := by
          rw [eA]; exact max_eq_left (one_lt_of_eps eG).le
        have top : infOp (max (upsilon (l + ↑(k+1))) 1) = upsilon (l + ↑k + 1 + 1) := by
          rw [← upsilon_add_one, cast_succ_add₁₉]
        have hi' : b < upsilon (l + ↑k + 1 + 1) :=
          lt_of_le_of_ne bmu (fun h => neps (by rw [h]; exact upsilon_succ_eps _))
        refine ⟨k+1, [], by rw [List.append_nil]; exact e2, .inl rfl, ?_, ?_⟩
        · rw [mx]; rw [eA] at aβ; exact aβ
        · rw [top]; exact hi'
    · have ea : a' = a := by
        have k3 := congrArg List.getLast? e2
        rw [List.getLast?_concat, List.getLast?_append, R.facts.1] at k3
        exact (Option.some.inj (by simpa using k3)).symm
      subst ea
      obtain ⟨_, ta, ea, au, _⟩ := R.facts
      rw [segmentMu_interior L ta au] at bmu
      have ht : IsE1 (max (upsilon (l + m)) 1) := isE1_max (upsilon_zero_or_eps _)
      have μI : muBase (max (upsilon (l + m)) 1) a' < infOp (max (upsilon (l + m)) 1) := by
        have k := (evalMuBounds ht ea ta au).2
        rwa [infOp_eq_of_mem_Ico ht (.inr ea) ta.le au] at k
      exact ⟨m, c, e2, .inr ⟨a', R, aβ, bmu⟩, ta.trans aβ, bmu.trans_lt μI⟩

/-! ### Case 3 -/

/-- **Def. 3.35 case 3 is inverted by `ts`** (Thm. 3.20 case 3 of [59]), on all of `λ-TS`:
`h_{β₂}(α⌢β₁) ∈ λ-TS`, and `ts(x) = h_{β₂}(α⌢β₁)` implies `ts(x·β') = α⌢β`. -/
theorem core_case3 {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c3 : EvalC3 p b) :
    IsLamTS l (hOp (evalSecond b) p (mnfHead b)) ∧
    ∀ x, IsAddPrincipal x → tsExt x = hOp (evalSecond b) p (mnfHead b) →
      tsExt (x * mnfTail b) = p ++ [b] := by
  have L := hs.1
  have pb := lamTS_last_principal hs
  obtain ⟨m, c, rfl, hc, lo, bI⟩ := case3_shape hs c3
  have ht : IsE1 (max (upsilon (l + m)) 1) := isE1_max (upsilon_zero_or_eps _)
  have mI : IsMultPrincipal (infOp (max (upsilon (l + m)) 1)) := epsMult₁₉ (opow_infOp ht)
  obtain ⟨b2, g, ef, e2, et⟩ := mnf_two c3.2.2.1
  have hn := mnf_normal b
  rw [ef] at hn
  obtain ⟨m2, _⟩ := hn.2 b2 (by simp)
  have h21 : b2 ≤ mnfHead b := (List.pairwise_cons.mp hn.1).1 b2 (by simp)
  have e1b : mnfHead b ≤ b := mnfHead_le pb c3.2.2.1
  have b1I : mnfHead b < infOp (max (upsilon (l + m)) 1) := e1b.trans_lt bI
  have eb : evalBase (mnfHead b) = max (upsilon (l + m)) 1 := evalBase_of_between L lo b1I
  have hμ : b2 ≤ muBase (max (upsilon (l + m)) 1) (mnfHead b) := by
    have k := c3.2.2.2; rwa [e2, eb] at k
  have G : SkGuard (max (upsilon (l + m)) 1) b2 (mnfHead b) := ⟨ht, c3.2.1, lo, b1I, hμ⟩
  have hO : hOp (evalSecond b) (segPrefix l m ++ c) (mnfHead b) =
      segPrefix l m ++ (c ++ skAt (max (upsilon (l + m)) 1) b2 (mnfHead b)) := by
    unfold hOp
    rw [e2, if_neg (not_lt.mpr h21), eb, if_pos hμ, sk, eb, List.append_assoc]
  -- the chain through `β₁`
  have R1 : RefEnd (max (upsilon (l + m)) 1) (c ++ [mnfHead b]) (mnfHead b) := by
    rcases hc with rfl | ⟨a, R, ab, bm⟩
    · simpa using RefEnd.first (t := max (upsilon (l + m)) 1) lo c3.2.1 b1I
    · exact .step R ab c3.2.1 b1I (e1b.trans bm)
  have T := skAt_tracking m2 (mnfHead b) c R1
  refine ⟨by rw [hO]; exact lift_tracking L T, ?_⟩
  intro x px hx
  rw [hO] at hx
  obtain ⟨w, hw, wne⟩ := skAt_ne_single m2 G
  obtain ⟨y0, y1, w', hu, ylo, yhi⟩ : ∃ y0 y1 w',
      c ++ skAt (max (upsilon (l + m)) 1) b2 (mnfHead b) = y0 :: y1 :: w' ∧
      max (upsilon (l + m)) 1 < y0 ∧ y0 < infOp (max (upsilon (l + m)) 1) := by
    rw [hw]
    cases c with
    | nil =>
      obtain ⟨y1, w', rfl⟩ := List.exists_cons_of_ne_nil wne
      exact ⟨_, y1, w', rfl, lo, b1I⟩
    | cons c0 c' =>
      obtain ⟨_, _, _, _, F⟩ := R1.facts
      obtain ⟨y1, w', h'⟩ := List.exists_cons_of_ne_nil (show c' ++ mnfHead b :: w ≠ [] by simp)
      exact ⟨c0, y1, w', by rw [List.cons_append, h'], (F c0 (by simp)).1, (F c0 (by simp)).2⟩
  have yhi' : y0 < upsilon (l + m + 1) := by rw [upsilon_add_one]; exact yhi
  obtain ⟨l', es, hτ', br, E, P⟩ := ts_main_branch_long L hu ylo yhi' px hx
  have spec := upsilonSeg_spec x
  rw [es] at spec
  obtain ⟨L', lox, hix⟩ := spec
  dsimp only at L' lox hix
  have xu : x < infOp (max (upsilon (l + m)) 1) := by
    rw [← hτ', ← upsilon_add_one]; exact hix
  rw [hτ'] at E
  have τx : max (upsilon (l + m)) 1 ≤ x := by
    rw [← hτ']; exact max_le lox (Order.one_le_iff_ne_zero.mpr px.2)
  have tx : max (upsilon (l + m)) 1 < x := by
    obtain ⟨r1, z1, E1, B1, z1x⟩ := tsBase_bounded ht px τx xu
    have mem : y0 ∈ tsBase (max (upsilon (l + m)) 1) x := by rw [E, hu]; simp
    rw [E1] at mem
    rcases List.mem_append.mp mem with k | k
    · exact ylo.trans (B1 _ k)
    · rw [List.mem_singleton.mp k] at ylo; exact ylo.trans_le z1x
  have eprod : mnfHead b * (b2 :: g).prod = b := by
    rw [← List.prod_cons, ← ef, mnf_prod pb]
  have hc' : c = [] ∨ ∃ c' a, c = c' ++ [a] ∧
      mnfHead b * (b2 :: g).prod ≤ muBase (max (upsilon (l + m)) 1) a := by
    rcases hc with h | ⟨a, R, _, bm⟩
    · exact .inl h
    · obtain ⟨c', hc'⟩ := List.getLast?_eq_some_iff.mp R.facts.1
      exact .inr ⟨c', a, hc', by rw [eprod]; exact bm⟩
  have J := case3_join_base ht px tx xu E G g (by rw [← ef]; exact mnf_normal b)
    (by rw [eprod]; exact bI) hc'
  rw [← et, mnf_split pb] at J
  have xb : x ≤ x * mnfTail b := le_mul_of_principal₂ (mnfTail_principal b)
  have xbu : x * mnfTail b < upsilon (l' + m + 1) := by
    rw [upsilon_add_one, hτ']
    exact mul_lt_mult₂ mI xu ((mnfTail_le pb).trans_lt bI)
  have es' : upsilonSeg (x * mnfTail b) = (l', m) := upsilonSeg_unique L' (lox.trans xb) xbu
  rw [tsExt_eq_base es' (br.imp id (fun k => k.trans xb)), hτ', J, P, List.append_assoc]

#print axioms segPrefix_last₁₉
#print axioms ts_main_branch_long
#print axioms mnf_two
#print axioms mnf_not_eps
#print axioms mnfHead_le
#print axioms mnfTail_le
#print axioms evalBase_of_between
#print axioms case3_shape
#print axioms core_case3
end LogicUnity.CrossRepo.Wilken2021
