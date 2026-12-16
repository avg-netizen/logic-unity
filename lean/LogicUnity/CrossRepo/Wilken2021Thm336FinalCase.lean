import LogicUnity.CrossRepo.Wilken2021Thm336FinalLift
/-!
# W20 — Def. 3.35 case 4.2 on all of `λ-TS`, modulo the rejection at `γ₂,…,γ_m`

This module reads the pivot off `evalBlocks`/`evalPivot` and supplies the data of
`core42_of_data` (`Wilken2021Thm336FinalLift`).

* `case42_shape`: in case 4 with a pivot, `α⌢β = (υ_{λ+1},…,υ_{λ+m})⌢c⌢(β)`, with `c` empty or a
  reference chain above `τ = 1 + υ_{λ+m}`, `β < τ^∞`, and `β ≤ µ_{αₙ}`.
  A root `β = υ_{λ+m+1}` has no pivot, because its final block is `(β)`.
* `case42_final`: the pivot is the final block `γ^{n+1} = ts^{αₙ}(β₁)`. Then
  `ts_γ(β₁) = (β₁)` (W17 `tsBase_step_single`).
* `case42_chain`: the pivot is a chain block `γ^{n₀} = ts^{α_{n₀-1}}(α_{n₀})` and all later
  blocks are singletons. Then `ts_γ(β₁) = (α_{n₀},…,αₙ,β₁)` (W19 `chain_of_single` in base `γ`,
  then `tsBase_step_of_single`).
* **`core_rest42_of_reject`**: `CoreRest42` on all of `λ-TS`, from `MtsRejectAll`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

private theorem cast_succ_add₂₁ (l : TSOrd) (k : ℕ) : l + ((k+1 : ℕ) : TSOrd) = l + ↑k + 1 := by
  rw [Nat.cast_succ, add_assoc]

/-- **The single open obligation after W20**: the rejection at `γ₂,…,γ_m`
(`MtsReject`) wherever `mts_γ(β₁)` reaches `β₁`. -/
def MtsRejectAll : Prop :=
  ∀ T g b, IsE1 T → IsEps g → T < g → g < b → IsMultPrincipal b → IsAddPrincipal b →
    b < infOp T → CovPath T g b (mts T g b) → MtsReject T g b

/-! ### List bookkeeping -/

theorem range_filter_getLast {β : Type*} (F : ℕ → β) (P : β → Bool) :
    ∀ (N : ℕ) (z : β), (((List.range N).map F).filter P).getLast? = some z →
      ∃ k < N, F k = z ∧ P z = true ∧ ∀ j, k < j → j < N → P (F j) = false := by
  intro N
  induction N with
  | zero => intro z h; simp at h
  | succ N ih =>
    intro z h
    rw [List.range_succ, List.map_append, List.filter_append] at h
    simp only [List.map_cons, List.map_nil] at h
    by_cases hp : P (F N) = true
    · have e : ([F N] : List β).filter P = [F N] := by simp [hp]
      rw [e, List.getLast?_concat] at h
      obtain rfl := Option.some.inj h
      exact ⟨N, Nat.lt_succ_self N, rfl, hp, fun j h1 h2 => absurd h2 (by omega)⟩
    · have e : ([F N] : List β).filter P = [] := by simp [hp]
      rw [e, List.append_nil] at h
      obtain ⟨k, hk, hF, hP, hl⟩ := ih z h
      refine ⟨k, by omega, hF, hP, fun j h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact hl j h1 h3
      · subst h3; simpa using hp

private theorem dropWhile_roots₂₁ {R s : List TSOrd} (hR : ∀ x ∈ R, x = evalRoot x)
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

/-- The blocks of `(υ_{λ+1},…,υ_{λ+m})⌢c⌢(β)`. -/
theorem evalBlocks_seg {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (m : ℕ) (c : List TSOrd)
    (b : TSOrd) (hc : ∀ x ∈ c.head?, x ≠ evalRoot x) :
    evalBlocks (segPrefix l m ++ c) b =
      (List.range c.length).map (fun i => ((segPrefix l m ++ c).take (m + i),
        tsBase (evalPrev ((segPrefix l m ++ c).take (m + i)) (c[i]?.getD 1)) (c[i]?.getD 1))) ++
      [(segPrefix l m ++ c, evalFinalBlock (segPrefix l m ++ c) b)] := by
  have hl : (segPrefix l m ++ c).length - c.length = m := by
    rw [List.length_append, segPrefix_length]; omega
  unfold evalBlocks
  simp only [dropWhile_roots₂₁ (segPrefix_evalRoots L m) hc, hl]

/-- Without chain blocks, a pivot is the final block. -/
theorem fourth_final_len {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (m : ℕ) {b : TSOrd}
    {r : List TSOrd} (hF : evalFourth (segPrefix l m) b = some r) :
    1 < (evalFinalBlock (segPrefix l m) b).length := by
  unfold evalFourth at hF
  obtain ⟨z, hz, _⟩ := Option.map_eq_some_iff.mp hF
  unfold evalPivot at hz
  have e := evalBlocks_seg L m [] b (by simp)
  rw [List.append_nil] at e
  rw [e] at hz
  simp only [List.length_nil, List.range_zero, List.map_nil, List.nil_append] at hz
  by_contra h
  simp [h] at hz

/-! ### Reference chains, entrywise -/

theorem RefEnd.all_eps {t : TSOrd} : ∀ {s a}, RefEnd t s a → ∀ x ∈ s, IsEps x := by
  intro s a R
  induction R with
  | first _ e _ => intro x hx; rw [List.mem_singleton.mp hx]; exact e
  | step _ _ e _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · rw [List.mem_singleton.mp h]; exact e

theorem take_succ_eq {c : List TSOrd} {i : ℕ} (hi : i < c.length) :
    c.take (i + 1) = c.take i ++ [c[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

theorem RefEnd.take_end {t : TSOrd} {c : List TSOrd} {a : TSOrd} (R : RefEnd t c a) {i : ℕ}
    (hi : i < c.length) : RefEnd t (c.take (i + 1)) c[i] := by
  obtain ⟨e, Re⟩ := R.prefix (c.take (i + 1)) (c.drop (i + 1)) (List.take_append_drop _ _).symm
    (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega))
  have k := Re.facts.1
  rw [take_succ_eq hi, List.getLast?_concat] at k
  rw [← Option.some.inj k] at Re
  exact Re

theorem RefEnd.get_step {t : TSOrd} {c : List TSOrd} {a : TSOrd} (R : RefEnd t c a) {i : ℕ}
    (hi : i + 1 < c.length) :
    c[i] < c[i + 1] ∧ c[i + 1] ≤ muBase t c[i] := by
  have R2 := R.take_end hi
  rw [take_succ_eq hi] at R2
  obtain ⟨e, Re, lt, _, _, le⟩ := R2.snoc_inv
    (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega))
  have Ri := R.take_end (i := i) (by omega)
  obtain rfl := Re.end_unique Ri
  exact ⟨lt, le⟩

/-! ### The shape of a case-4.2 node -/

theorem case42_shape {l : TSOrd} {p : List TSOrd} {b : TSOrd} {r : List TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c3 : ¬ EvalC3 p b) (hF : evalFourth p b = some r) :
    ∃ (m : ℕ) (c : List TSOrd), p = segPrefix l m ++ c ∧
      (c = [] ∨ ∃ a, RefEnd (max (upsilon (l + m)) 1) c a) ∧
      evalPrev p b = c.reverse.headD (max (upsilon (l + m)) 1) ∧
      b < infOp (max (upsilon (l + m)) 1) ∧
      (∀ c' a, c = c' ++ [a] → b ≤ muBase (max (upsilon (l + m)) 1) a) ∧
      (∀ x ∈ c.head?, x ≠ evalRoot x) ∧
      (c ≠ [] → (segPrefix l m).getLast?.getD (evalBase (c.headD 1)) =
        max (upsilon (l + m)) 1) := by
  have L := hs.1
  have pb := lamTS_last_principal hs
  obtain ⟨_, b0, _, h⟩ := hs
  rcases h with ⟨e, lo, hi⟩ | ⟨r', a, e, ⟨_, m, c, e2, hc⟩, _, bmu⟩
  · -- `α = ()`
    have k : p ++ [b] = [] ++ [b0] := e
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp k
    rcases hi.lt_or_eq with hi' | hroot
    · have es : upsilonSeg b = (l, 0) :=
        upsilonSeg_unique L (by simpa using lo) (by simpa using hi')
      refine ⟨0, [], by simp [segPrefix], .inl rfl, ?_, ?_, by simp, by simp, by simp⟩
      · simp [evalPrev, evalBase, evalRoot, es]
      · rw [← upsilon_add_one]; simpa using hi'
    · -- `β = υ_{λ+1}` has no pivot
      exfalso
      have F := fourth_final_len L 0 (b := b) hF
      have rt := segPrefix_evalRoots L 1 b (by subst hroot; simp [segPrefix])
      have hb : b ≤ evalPrev (segPrefix l 0) b := by
        simp only [segPrefix, evalPrev, List.getLast?_nil, Option.getD_none, List.headD_nil,
          evalBase]
        rw [← rt]; exact le_max_left _ _
      rw [evalFinalBlock, if_pos hb] at F
      simp at F
  · have hk0 : p ++ [b] = (r' ++ [a]) ++ [b0] := by rw [e]; simp
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hk0
    have pv : evalPrev (r' ++ [a]) b = a := by simp [evalPrev]
    rcases hc with rfl | ⟨a', R⟩
    · -- `α = (υ_{λ+1},…,υ_{λ+m})`
      rw [List.append_nil] at e2
      cases m with
      | zero => simp [segPrefix] at e2
      | succ k =>
        have last := congrArg List.getLast? e2
        rw [List.getLast?_concat, segPrefix_last₁₉] at last
        obtain rfl := Option.some.inj last
        have eA : upsilon (l + ↑(k+1)) = upsilon (l + ↑k + 1) := by rw [cast_succ_add₂₁]
        have eG : IsEps (upsilon (l + ↑(k+1))) := by rw [eA]; exact upsilon_succ_eps _
        have mx : max (upsilon (l + ↑(k+1))) 1 = upsilon (l + ↑(k+1)) :=
          max_eq_left (one_lt_of_eps eG).le
        have bmu' := bmu
        rw [eA, segmentMu_endpoint] at bmu'
        have top : infOp (max (upsilon (l + ↑(k+1))) 1) = upsilon (l + ↑k + 1 + 1) := by
          rw [← upsilon_add_one, cast_succ_add₂₁]
        rcases bmu'.lt_or_eq with bI | broot
        · refine ⟨k+1, [], by rw [e2, List.append_nil], .inl rfl, by rw [pv, mx]; simp,
            by rw [top]; exact bI, by simp, by simp, by simp⟩
        · -- `β = υ_{λ+m+1}` has no pivot: its final block is `(β)`
          exfalso
          rw [e2] at hF
          have F := fourth_final_len L (k+1) hF
          rw [← e2] at F
          have eb : IsEps b := by rw [broot]; exact upsilon_succ_eps _
          have ab : ¬ b ≤ evalPrev (r' ++ [upsilon (l + ↑(k+1))]) b := by
            rw [pv, broot, eA]
            exact not_le.mpr (upsilon_strictMono (Order.lt_add_one_iff.2 le_rfl))
          have hb1 : mnfHead b = b := by simp [mnfHead, mnf_single (epsMult₁₉ eb) pb]
          have hbinf : b = infOp (upsilon (l + ↑(k+1))) := by
            rw [broot, upsilon_add_one, ← eA, mx]
          rw [evalFinalBlock, if_neg ab, if_neg c3, pv, hb1, hbinf, tsBase_inf _ (.inr eG)] at F
          simp at F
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
            rw [cast_succ_add₂₁]; exact upsilon_succ_eps _
          exact (max_eq_left (one_lt_of_eps eG).le).symm
      obtain ⟨cc, hcc⟩ := List.getLast?_eq_some_iff.mp R.facts.1
      refine ⟨m, c, e2, .inr ⟨a', R⟩, by rw [pv, hcc]; simp, bmu.trans_lt μI, ?_, hhead,
        fun _ => τ0⟩
      intro c'' a'' h
      rw [hcc] at h
      obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp h
      exact bmu

/-! ### The pivot is the final block -/

private theorem le_powω {σ : TSOrd} (h : IsE1 σ) : σ ≤ σ ^ ω := by
  have g : 1 ≤ σ := h.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)
  simpa only [opow_one] using opow_le_opow_right (zero_lt_one.trans_le g)
    (one_lt_omega0.le : (1 : TSOrd) ≤ ω)

theorem case42_final {l T : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (hT : T = max (upsilon (l + m)) 1) {c : List TSOrd} {b : TSOrd}
    (pb : IsAddPrincipal b)
    (hcR : c = [] ∨ ∃ a, RefEnd T c a)
    (pv : evalPrev (segPrefix l m ++ c) b = c.reverse.headD T) (bI : b < infOp T)
    (bmu : ∀ c' a, c = c' ++ [a] → b ≤ muBase T a)
    (c3 : ¬ EvalC3 (segPrefix l m ++ c) b)
    (hfin : 1 < (evalFinalBlock (segPrefix l m ++ c) b).length) :
    IsLamTS l (hOp (mnfHead b) (segPrefix l m ++ c)
      (evalLast (evalFinalBlock (segPrefix l m ++ c) b).dropLast)) ∧
    (MtsRejectAll → ∀ x, IsAddPrincipal x → tsExt x = hOp (mnfHead b) (segPrefix l m ++ c)
      (evalLast (evalFinalBlock (segPrefix l m ++ c) b).dropLast) →
      tsExt (x * b) = segPrefix l m ++ c ++ [b]) := by
  have ht : IsE1 T := hT ▸ isE1_max (upsilon_zero_or_eps _)
  obtain ⟨σ, hσdef⟩ : ∃ σ, c.reverse.headD T = σ := ⟨_, rfl⟩
  rw [hσdef] at pv
  have hσ : IsE1 σ ∧ T ≤ σ ∧ σ < infOp T ∧ (σ = T ∨ (IsEps σ ∧ T < σ)) ∧
      (∀ cc, c = cc ++ [σ] → RefEnd T c σ) ∧ (c = [] ∨ ∃ cc, c = cc ++ [σ]) := by
    rcases hcR with rfl | ⟨a, R⟩
    · simp only [List.reverse_nil, List.headD_nil] at hσdef
      subst hσdef
      exact ⟨ht, le_rfl, lt_infOp ht, .inl rfl, fun cc h => by simp at h, .inl rfl⟩
    · obtain ⟨cc, hcc⟩ := List.getLast?_eq_some_iff.mp R.facts.1
      have e : σ = a := by rw [← hσdef, hcc]; simp
      subst e
      obtain ⟨_, ta, ea, au, _⟩ := R.facts
      exact ⟨.inr ea, ta.le, au, .inr ⟨ea, ta⟩, fun _ _ => R, .inr ⟨cc, hcc⟩⟩
  obtain ⟨hσ1, Tσ, σu, σcases, Rσ, cσ⟩ := hσ
  have σinf : infOp σ = infOp T :=
    σcases.elim (fun e => by rw [e]) (fun h => infOp_of_between ht h.1 h.2 σu)
  have nb : ¬ b ≤ evalPrev (segPrefix l m ++ c) b := by
    intro hb; rw [evalFinalBlock, if_pos hb] at hfin; simp at hfin
  have EB : evalFinalBlock (segPrefix l m ++ c) b = tsBase σ (mnfHead b) := by
    rw [evalFinalBlock, if_neg nb, if_neg c3, pv]
  rw [EB] at hfin ⊢
  rw [pv] at nb
  have b1 : 1 < b :=
    (hσ1.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)).trans_lt (not_le.mp nb)
  obtain ⟨m1, p1⟩ := mnfHead_facts pb b1
  have σβ : σ < mnfHead b := by
    by_contra h
    have k : tsBase σ (mnfHead b) = [mnfHead b] :=
      tsBase_small hσ1 ((le_of_not_gt h).trans (le_powω hσ1)) (fun hh => h hh.2)
    rw [k] at hfin; simp at hfin
  have β1u : mnfHead b < infOp T := (mnfHead_le_self pb).trans_lt bI
  have βu : mnfHead b < infOp σ := by rw [σinf]; exact β1u
  obtain ⟨_, _, eγ, σγ, γβ, tsγ, βμ⟩ := pivot_facts hσ1 p1 m1 σβ.le βu hfin
  have Tγ : T < evalLast (tsBase σ (mnfHead b)).dropLast := Tσ.trans_lt σγ
  have γu : evalLast (tsBase σ (mnfHead b)).dropLast < infOp T := γβ.trans β1u
  have βμT : mnfHead b ≤ muBase T (evalLast (tsBase σ (mnfHead b)).dropLast) :=
    σcases.elim (fun e => by rw [← e]; exact βμ)
      (fun h => by rw [muBase_between ht h.1 eγ h.2 σγ γu]; exact βμ)
  have hts : tsMult (evalLast (tsBase σ (mnfHead b)).dropLast) (mnfHead b) = [] ++ [mnfHead b] := by
    rw [← tsBase_mult (.inr eγ) m1 γβ (by rw [infOp_of_between ht eγ Tγ γu]; exact β1u), tsγ]
    rfl
  have W : MuWalk T (evalLast (tsBase σ (mnfHead b)).dropLast) (mnfHead b)
      (evalLast (tsBase σ (mnfHead b)).dropLast ::
        tsMult (evalLast (tsBase σ (mnfHead b)).dropLast) (mnfHead b)) := by
    rw [hts]
    simpa using MuWalk.step (MuWalk.start (t := T)
      (a := evalLast (tsBase σ (mnfHead b)).dropLast)) γβ βμT
  have Rd : RefEnd T (c ++ [evalLast (tsBase σ (mnfHead b)).dropLast])
      (evalLast (tsBase σ (mnfHead b)).dropLast) := by
    rcases cσ with rfl | ⟨cc, hcc⟩
    · simpa using RefEnd.first Tγ eγ γu
    · exact .step (Rσ cc hcc) σγ eγ γu ((γβ.le.trans (mnfHead_le_self pb)).trans (bmu cc σ hcc))
  have hacc : c = [] ∨ ∃ d' σ', c = d' ++ [σ'] ∧ ([] ++ [mnfHead b]).headD 0 ≤ muBase T σ' := by
    rcases List.eq_nil_or_concat c with h | ⟨d', s', h⟩
    · exact .inl h
    · rw [List.concat_eq_append] at h
      exact .inr ⟨d', s', h, by simpa using (mnfHead_le_self pb).trans (bmu d' s' h)⟩
  have hc : c ++ [] = [] ∨ ∃ c' a, c ++ [] = c' ++ [a] ∧ b ≤ muBase T a := by
    rcases List.eq_nil_or_concat c with h | ⟨d', s', h⟩
    · exact .inl (by simp [h])
    · rw [List.concat_eq_append] at h
      exact .inr ⟨d', s', by simp [h], bmu d' s' h⟩
  have evβ : evalBase (mnfHead b) = T := by
    subst hT; exact evalBase_of_between L (Tσ.trans_lt σβ) β1u
  have n3 : 1 < (mnfFactors b).length → ¬ (IsEps (mnfHead b) ∧
      (c ++ []).reverse.headD T < mnfHead b ∧ evalSecond b ≤ muBase T (mnfHead b)) := by
    rintro k ⟨e, lt, sec⟩
    refine c3 ⟨?_, e, k, by rw [evβ]; exact sec⟩
    rw [pv]
    rw [List.append_nil, hσdef] at lt
    exact lt
  have K := core42_of_data L hT eγ Tγ γβ pb bI Rd hts hacc W hc n3
  refine ⟨K.1, fun H x px hx => ?_⟩
  have rej := H T _ (mnfHead b) ht eγ Tγ γβ m1 p1 β1u (reach_cov ht eγ Tγ γβ p1 β1u W)
  simpa using K.2 rej x px hx

/-! ### The pivot is a chain block -/

theorem case42_chain {l T : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (hT : T = max (upsilon (l + m)) 1) {c : List TSOrd} {b αn : TSOrd}
    (pb : IsAddPrincipal b) (Rc : RefEnd T c αn)
    (pv : evalPrev (segPrefix l m ++ c) b = αn) (bI : b < infOp T) (bmu : b ≤ muBase T αn)
    (c2 : ¬ EvalC2 (segPrefix l m ++ c) b) (c3 : ¬ EvalC3 (segPrefix l m ++ c) b)
    (hfin : ¬ 1 < (evalFinalBlock (segPrefix l m ++ c) b).length)
    {k : ℕ} (hk : k < c.length) {σ : TSOrd} (hσe : (T :: c)[k]'(by simp; omega) = σ)
    (hlen : 1 < (tsBase σ c[k]).length)
    (hlater : ∀ j (hj : j < c.length), k < j →
      (tsBase ((T :: c)[j]'(by simp; omega)) c[j]).length ≤ 1) :
    IsLamTS l (hOp (mnfHead b) (segPrefix l m ++ c.take k)
      (evalLast (tsBase σ c[k]).dropLast)) ∧
    (MtsRejectAll → ∀ x, IsAddPrincipal x → tsExt x = hOp (mnfHead b) (segPrefix l m ++ c.take k)
      (evalLast (tsBase σ c[k]).dropLast) →
      tsExt (x * b) = segPrefix l m ++ c ++ [b]) := by
  have ht : IsE1 T := hT ▸ isE1_max (upsilon_zero_or_eps _)
  have Fc := Rc.facts.2.2.2.2
  have Ec := RefEnd.all_eps Rc
  obtain ⟨_, Tαn, eαn, αnu, _⟩ := Rc.facts
  have ak := Fc c[k] (List.getElem_mem hk)
  have eak := Ec c[k] (List.getElem_mem hk)
  -- the pivot base `σ = α_{n₀-1}`
  have hσ : IsE1 σ ∧ T ≤ σ ∧ σ < infOp T ∧ σ < c[k] ∧ (σ = T ∨ (IsEps σ ∧ T < σ)) ∧
      (k = 0 ∨ ∃ k', k = k' + 1 ∧ RefEnd T (c.take k) σ ∧ c[k] ≤ muBase T σ ∧
        c.take k = c.take k' ++ [σ]) := by
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hσe
      subst hσe
      exact ⟨ht, le_rfl, lt_infOp ht, ak.1, .inl rfl, .inl rfl⟩
    | succ k' =>
      simp only [List.getElem_cons_succ] at hσe
      subst hσe
      have mk := Fc c[k'] (List.getElem_mem (by omega))
      obtain ⟨lt, le⟩ := Rc.get_step hk
      exact ⟨.inr (Ec _ (List.getElem_mem (by omega))), mk.1.le, mk.2, lt,
        .inr ⟨Ec _ (List.getElem_mem (by omega)), mk.1⟩,
        .inr ⟨k', rfl, Rc.take_end (by omega), le, take_succ_eq (by omega)⟩⟩
  obtain ⟨hσ1, Tσ, σu, σa, σcases, σchain⟩ := hσ
  have σinf : infOp σ = infOp T :=
    σcases.elim (fun e => by rw [e]) (fun h => infOp_of_between ht h.1 h.2 σu)
  obtain ⟨ma, pa⟩ : IsMultPrincipal c[k] ∧ IsAddPrincipal c[k] := ⟨epsMult₁₉ eak, epsP₁₉ eak⟩
  have au : c[k] < infOp σ := by rw [σinf]; exact ak.2
  obtain ⟨_, _, eγ, σγ, γa, tsγ, aμ⟩ := pivot_facts hσ1 pa ma σa.le au hlen
  set γ := evalLast (tsBase σ c[k]).dropLast with hγ
  have Tγ : T < γ := Tσ.trans_lt σγ
  have γu : γ < infOp T := γa.trans ak.2
  have aμT : c[k] ≤ muBase T γ :=
    σcases.elim (fun e => by rw [← e]; exact aμ)
      (fun h => by rw [muBase_between ht h.1 eγ h.2 σγ γu]; exact aμ)
  -- `β₁`
  have hne : segPrefix l m ++ c ≠ [] := by
    intro h; rw [List.append_eq_nil_iff] at h; rw [h.2] at hk; simp at hk
  have αβ : αn < mnfHead b := by
    have k := fun h => c2 ⟨hne, h⟩
    rw [pv] at k
    exact lt_of_not_ge k
  have b1 : 1 < b := ((one_lt_of_eps eαn).trans αβ).trans_le (mnfHead_le_self pb)
  obtain ⟨m1, p1⟩ := mnfHead_facts pb b1
  have β1u : mnfHead b < infOp T := (mnfHead_le_self pb).trans_lt bI
  -- the final block is a singleton
  have nb : ¬ b ≤ evalPrev (segPrefix l m ++ c) b := by
    rw [pv]; exact not_le.mpr (αβ.trans_le (mnfHead_le_self pb))
  have hfin' : (tsBase αn (mnfHead b)).length ≤ 1 := by
    rw [evalFinalBlock, if_neg nb, if_neg c3, pv] at hfin
    exact le_of_not_gt hfin
  have hαn : IsE1 αn := .inr eαn
  have β1u' : mnfHead b < infOp αn := by rw [infOp_of_between ht eαn Tαn αnu]; exact β1u
  have Sfin := tsBase_single_eq hαn p1 m1 αβ β1u' hfin'
  -- the chain after the pivot, in base `γ`
  have dne : c.drop k ≠ [] := by simp; omega
  have hd0 : (c.drop k).head? = some c[k] := by
    rw [List.head?_drop, List.getElem?_eq_getElem hk]
  have RT : RefEnd T (c.drop k) αn :=
    refEnd_suffix (c.take k) (c.drop k) (by rw [List.take_append_drop]; exact Rc) dne
  have Rγ : RefEnd γ (c.drop k) αn :=
    refEnd_rebase ht eγ Tγ γu RT (by intro y hy; rw [hd0] at hy; cases hy; exact γa)
  have S : SingleChain γ (c.drop k) := by
    intro i hi
    have hi' : k + i < c.length := by simp at hi; omega
    cases i with
    | zero =>
      have e1 : (c.drop k)[0]'hi = c[k] := by simp [List.getElem_drop]
      simp only [List.getElem_cons_zero, e1]
      rw [tsγ]; simp
    | succ i =>
      have h := hlater (k + (i+1)) hi' (by omega)
      have e1 : (γ :: c.drop k)[i+1]'(by simp; omega) = c[k + i] := by simp [List.getElem_drop]
      have e2 : (c.drop k)[i+1]'hi = c[k + (i+1)] := by simp [List.getElem_drop]
      have e3 : (T :: c)[k + (i+1)]'(by simp; omega) = c[k + i] := by
        simp only [← Nat.add_assoc, List.getElem_cons_succ]
      rw [e1, e2]
      rw [e3] at h
      exact h
  have Eαn : tsBase γ αn = c.drop k := chain_of_single (.inr eγ) Rγ S
  have γαn : γ < αn := Rγ.facts.2.1
  have βμγ : mnfHead b ≤ muBase γ αn := by
    rw [← muBase_between ht eγ eαn Tγ γαn αnu]
    exact (mnfHead_le_self pb).trans bmu
  have β1uγ : mnfHead b < infOp γ := by rw [infOp_of_between ht eγ Tγ γu]; exact β1u
  have E2 := tsBase_step_of_single (.inr eγ) eαn γαn p1 m1 αβ β1uγ βμγ Sfin
  rw [Eαn] at E2
  have hts : tsMult γ (mnfHead b) = c.drop k ++ [mnfHead b] := by
    rw [← tsBase_mult (.inr eγ) m1 (γαn.trans αβ) β1uγ, E2]
  have W : MuWalk T γ (mnfHead b) (γ :: tsMult γ (mnfHead b)) := by
    rw [hts]
    have W0 := refEnd_muWalk RT γ c[k] hd0 γa aμT
    simpa using MuWalk.step W0 αβ ((mnfHead_le_self pb).trans bmu)
  have Rd : RefEnd T (c.take k ++ [γ]) γ := by
    rcases σchain with rfl | ⟨k', rfl, Rσ, le, _⟩
    · simpa using RefEnd.first Tγ eγ γu
    · exact .step Rσ σγ eγ γu (γa.le.trans le)
  have hacc : c.take k = [] ∨ ∃ d' σ', c.take k = d' ++ [σ'] ∧
      (c.drop k ++ [mnfHead b]).headD 0 ≤ muBase T σ' := by
    rcases σchain with rfl | ⟨k', rfl, _, le, et⟩
    · exact .inl (by simp)
    · refine .inr ⟨c.take k', σ, et, ?_⟩
      have h0 : (c.drop (k'+1) ++ [mnfHead b]).headD 0 = c[k'+1] := by
        obtain ⟨y, w, hyw⟩ := List.exists_cons_of_ne_nil dne
        rw [hyw] at hd0 ⊢
        simp only [List.head?_cons, Option.some.injEq] at hd0
        simp [hd0]
      rw [h0]; exact le
  obtain ⟨cc, hcc⟩ := List.getLast?_eq_some_iff.mp Rc.facts.1
  have hc : c.take k ++ c.drop k = [] ∨ ∃ c' a, c.take k ++ c.drop k = c' ++ [a] ∧
      b ≤ muBase T a := .inr ⟨cc, αn, by rw [List.take_append_drop, hcc], bmu⟩
  have evβ : evalBase (mnfHead b) = T := by
    subst hT; exact evalBase_of_between L (Tαn.trans αβ) β1u
  have n3 : 1 < (mnfFactors b).length → ¬ (IsEps (mnfHead b) ∧
      (c.take k ++ c.drop k).reverse.headD T < mnfHead b ∧
      evalSecond b ≤ muBase T (mnfHead b)) := by
    rintro k1 ⟨e, _, sec⟩
    exact c3 ⟨by rw [pv]; exact αβ, e, k1, by rw [evβ]; exact sec⟩
  have K := core42_of_data L hT eγ Tγ (γαn.trans αβ) pb bI Rd hts hacc W hc n3
  rw [List.take_append_drop] at K
  refine ⟨K.1, fun H => K.2 ?_⟩
  exact H T γ (mnfHead b) ht eγ Tγ (γαn.trans αβ) m1 p1 β1u
    (reach_cov ht eγ Tγ (γαn.trans αβ) p1 β1u W)

/-! ### `CoreRest42` from the rejection -/

/-- **Def. 3.35 case 4.2 on all of `λ-TS`**: `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS` unconditionally, and
the lift `ts(x·β) = α⌢β` (Thm. 3.20 case 4.2 of [59]) given `MtsRejectAll`. -/
theorem core42_split : ∀ l s, IsLamTS l s → ∀ p b, s = p ++ [b] → ¬ EvalC2 p b →
    ¬ EvalC3 p b → ∀ r, evalFourth p b = some r → IsLamTS l r ∧
      (MtsRejectAll → ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * b) = p ++ [b]) := by
  intro l s hs p b e c2 c3 r hF
  subst e
  have L := hs.1
  have pb := lamTS_last_principal hs
  obtain ⟨m, c, rfl, hcR, pv, bI, bmu, hhead, τ0⟩ := case42_shape hs c3 hF
  unfold evalFourth at hF
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hF
  unfold evalPivot at hz
  rw [evalBlocks_seg L m c b hhead, List.filter_append] at hz
  by_cases hfin : 1 < (evalFinalBlock (segPrefix l m ++ c) b).length
  · have e : [(segPrefix l m ++ c, evalFinalBlock (segPrefix l m ++ c) b)].filter
        (fun z => decide (1 < z.2.length)) =
        [(segPrefix l m ++ c, evalFinalBlock (segPrefix l m ++ c) b)] := by simp [hfin]
    rw [e, List.getLast?_concat] at hz
    obtain rfl := Option.some.inj hz
    exact case42_final L rfl pb hcR pv bI bmu c3 hfin
  · have e : [(segPrefix l m ++ c, evalFinalBlock (segPrefix l m ++ c) b)].filter
        (fun z => decide (1 < z.2.length)) = [] := by simp [hfin]
    rw [e, List.append_nil] at hz
    obtain ⟨k, hk, hFk, hP, hl⟩ := range_filter_getLast _ _ c.length z hz
    subst hFk
    rcases hcR with rfl | ⟨αn, Rc⟩
    · simp at hk
    have hcc : c.reverse.headD (max (upsilon (l + ↑m)) 1) = αn := by
      obtain ⟨cc, hcc⟩ := List.getLast?_eq_some_iff.mp Rc.facts.1
      rw [hcc]; simp
    rw [hcc] at pv
    have bmu' : b ≤ muBase (max (upsilon (l + ↑m)) 1) αn := by
      obtain ⟨cc, hcc⟩ := List.getLast?_eq_some_iff.mp Rc.facts.1
      exact bmu cc αn hcc
    have Rl : (segPrefix l m).length = m := segPrefix_length l m
    have τ0' := τ0 Rc.ne_nil
    -- the blocks, rewritten
    have blk : ∀ j (hj : j < c.length),
        ((segPrefix l m ++ c).take (m + j),
          tsBase (evalPrev ((segPrefix l m ++ c).take (m + j)) (c[j]?.getD 1)) (c[j]?.getD 1)) =
        (segPrefix l m ++ c.take j,
          tsBase ((max (upsilon (l + ↑m)) 1 :: c)[j]'(by simp; omega)) c[j]) := by
      intro j hj
      have ht : (segPrefix l m ++ c).take (m + j) = segPrefix l m ++ c.take j := by
        rw [List.take_append, List.take_of_length_le (by rw [Rl]; omega), Rl,
          Nat.add_sub_cancel_left]
      rw [ht, List.getElem?_eq_getElem hj, Option.getD_some, evalPrev_take (segPrefix l m) c j hj]
      simp only [τ0']
    rw [blk k hk] at hP ⊢
    have hlater : ∀ j (hj : j < c.length), k < j →
        (tsBase ((max (upsilon (l + ↑m)) 1 :: c)[j]'(by simp; omega)) c[j]).length ≤ 1 := by
      intro j hj hkj
      have h := hl j hkj hj
      rw [blk j hj] at h
      simpa using h
    have hP' : 1 < (tsBase ((max (upsilon (l + ↑m)) 1 :: c)[k]'(by simp; omega)) c[k]).length := by
      simpa using hP
    exact case42_chain L rfl pb Rc pv bI bmu' c2 c3 hfin hk rfl hP' hlater

/-- **Unconditional: TS-membership in Def. 3.35 case 4.2.** For every `α⌢β ∈ λ-TS` in case 4
with `n₀ > 0`, `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS`. -/
theorem case42_lamTS {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c2 : ¬ EvalC2 p b) (c3 : ¬ EvalC3 p b) {r : List TSOrd} (hF : evalFourth p b = some r) :
    IsLamTS l r :=
  (core42_split l _ hs p b rfl c2 c3 r hF).1

/-- **`CoreRest42` on all of `λ-TS`, from `MtsRejectAll`.** -/
theorem core_rest42_of_reject (H : MtsRejectAll) : ∀ l s, IsLamTS l s → CoreRest42 l s := by
  intro l s hs p b e c2 c3 r hF
  obtain ⟨T, L⟩ := core42_split l s hs p b e c2 c3 r hF
  exact ⟨T, L H⟩

#print axioms core42_split
#print axioms case42_lamTS
#print axioms range_filter_getLast
#print axioms evalBlocks_seg
#print axioms fourth_final_len
#print axioms RefEnd.all_eps
#print axioms take_succ_eq
#print axioms RefEnd.take_end
#print axioms RefEnd.get_step
#print axioms case42_shape
#print axioms case42_final
#print axioms case42_chain
#print axioms core_rest42_of_reject
end LogicUnity.CrossRepo.Wilken2021
