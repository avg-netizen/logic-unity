import LogicUnity.CrossRepo.Wilken2021TSIsoSeg
import LogicUnity.CrossRepo.Wilken2021TSIsoPersist
import LogicUnity.CrossRepo.Wilken2021Eval
/-!
# W16 — Theorem 3.36 of Wilken 2021 (`ts : P ≅ TS`, inverse `o`): what is proved

Umbrella module of the W16 round. Imports full Lemma 3.21 (`Wilken2021TSIsoSound`),
Lemma 3.22 on `M ∪ [τ, τ^ω]` (`Wilken2021TSIsoMono`) and its transport to Def. 3.24
(`Wilken2021TSIsoSeg`).

**Part A (conditional, exact logical structure of Thm 3.36).**
* `evalO_strictMono_of`: 3.36(3, monotone half) from 3.36(2) and Lemma 3.22 for `ts`;
* `tsExt_evalO_of_inj`: 3.36(2) from 3.36(1) and injectivity of `o` on `TS`;
* `evalO_continuous_of`: 3.36(3, continuity) from 3.36(1), 3.36(2) and Lemma 3.22.

**Part B (unconditional instances of 3.36(1),(2) — these also audit Def. 3.35's
cases 2 and 4 in `evalO`).**
* `thm_3_36_root`: the segment roots `(υ_{λ+1},…,υ_{λ+n+1})` are fixed points;
* `thm_3_36_quot`: the band `υ_{λ+n+1}·ξ`, `1 < ξ ≤ υ_{λ+n+1}` (case 2 of Def. 3.35);
* `thm_3_36_below_eps`: every `α ∈ P` below the first epsilon number (`ts(α) = (α)`).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b x : TSOrd}

/-! ## Part A — the order-theoretic half of Theorem 3.36 -/

/-- **Thm 3.36(3)**, strict monotonicity of `o` on `TS`, from **3.36(2)** and
**Lemma 3.22** for `ts`. -/
theorem evalO_strictMono_of
    (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s)
    (H3 : ∀ a g, IsAddPrincipal a → IsAddPrincipal g → a < g → SeqLexLT (tsExt a) (tsExt g))
    {s u : List TSOrd} (hs : IsExtTS s) (hu : IsExtTS u) (h : SeqLexLT s u) :
    evalO s < evalO u := by
  rcases lt_trichotomy (evalO s) (evalO u) with k | k | k
  · exact k
  · have e : s = u := by rw [← H2 s hs, k, H2 u hu]
    rw [e] at h
    exact absurd h (SeqLexLT.irrefl _)
  · have c := H3 _ _ (evalO_isAddPrincipal u) (evalO_isAddPrincipal s) k
    rw [H2 s hs, H2 u hu] at c
    exact absurd (h.trans c) (SeqLexLT.irrefl _)

/-- **Thm 3.36(2)** from **3.36(1)** and injectivity of `o` on `TS`
(using `tsExt_mem_ExtTS`, i.e. Lemma 3.21). -/
theorem tsExt_evalO_of_inj (H1 : ∀ a, IsAddPrincipal a → evalO (tsExt a) = a)
    (inj : ∀ s u, IsExtTS s → IsExtTS u → evalO s = evalO u → s = u)
    {s : List TSOrd} (hs : IsExtTS s) : tsExt (evalO s) = s :=
  inj _ _ (tsExt_mem_ExtTS (evalO_isAddPrincipal s)) hs (H1 _ (evalO_isAddPrincipal s))

/-- Anything lexicographically below `r⌢β` is below `r`, equal to `r`, or extends `r`
by an entry below `β`. -/
theorem SeqLexLT.below_snoc {w r : List TSOrd} {β : TSOrd} (h : SeqLexLT w (r ++ [β])) :
    SeqLexLT w r ∨ w = r ∨ ∃ x v, w = r ++ x :: v ∧ x < β := by
  unfold SeqLexLT at *
  induction r generalizing w with
  | nil =>
    cases h with
    | nil => exact .inr (.inl rfl)
    | rel k => exact .inr (.inr ⟨_, _, rfl, k⟩)
    | cons k => cases k
  | cons a r ih =>
    cases h with
    | nil => exact .inl .nil
    | rel k => exact .inl (.rel k)
    | cons k =>
      rcases ih k with k | rfl | ⟨x, v, rfl, xl⟩
      · exact .inl (.cons k)
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨x, v, rfl, xl⟩)

/-- `TS` is closed under lowering a last entry (for nonempty reference part). -/
theorem IsExtTS.snoc_le {r : List TSOrd} {β : TSOrd} (hr : r ≠ []) (h : IsExtTS (r ++ [β]))
    (px : IsAddPrincipal x) (gx : 1 < x) (le : x ≤ β) : IsExtTS (r ++ [x]) := by
  obtain ⟨l, L, b, _, h⟩ := h
  rcases h with ⟨e, _, _⟩ | ⟨r', a, e, R, _, m⟩
  · have k := congrArg List.length e
    simp at k
    exact absurd k hr
  · have e' : r ++ [β] = (r' ++ [a]) ++ [b] := by rw [e]; simp
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp e'
    exact ⟨l, L, x, px, .inr ⟨r', a, by simp, R, gx, le.trans m⟩⟩

private theorem omegaP : IsAddPrincipal (ω : TSOrd) := by
  have h : IsAddPrincipal ((ω : TSOrd) ^ (1 : TSOrd)) :=
    ⟨isPrincipal_add_omega0_opow 1, (opow_pos 1 omega0_pos).ne'⟩
  rwa [opow_one] at h

private theorem powlog' (p : IsAddPrincipal a) : ω ^ log ω a = a := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem dropWhile_nil {q : TSOrd → Bool} :
    ∀ {l : List TSOrd}, (∀ x ∈ l, q x) → l.dropWhile q = []
  | [], _ => rfl
  | x :: l, h => by
    rw [List.dropWhile_cons_of_pos (h x (by simp))]
    exact dropWhile_nil (fun y hy => h y (by simp [hy]))

/-- **Thm 3.36(3)**, continuity of `o` in the last component, from **3.36(1)**,
**3.36(2)** and **Lemma 3.22** for `ts`: for `r⌢β ∈ TS`, `r ≠ ()`, `β` a limit of `P`,
`o(r⌢β) = sup {o(r⌢ξ) | ξ ∈ P ∩ (1, β)}`. -/
theorem evalO_continuous_of
    (H1 : ∀ a, IsAddPrincipal a → evalO (tsExt a) = a)
    (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s)
    (H3 : ∀ a g, IsAddPrincipal a → IsAddPrincipal g → a < g → SeqLexLT (tsExt a) (tsExt g))
    {r : List TSOrd} {β : TSOrd} (hr : r ≠ []) (hs : IsExtTS (r ++ [β])) (wβ : ω < β)
    (lim : ∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) :
    evalO (r ++ [β]) =
      sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) := by
  have mem : ∀ x, IsAddPrincipal x → 1 < x → x < β → IsExtTS (r ++ [x]) :=
    fun x px gx lx => IsExtTS.snoc_le hr hs px gx lx.le
  have below : ∀ z ∈ (fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β},
      z < evalO (r ++ [β]) := by
    rintro _ ⟨x, ⟨px, gx, lx⟩, rfl⟩
    exact evalO_strictMono_of H2 H3 (mem x px gx lx) hs (SeqLexLT.mid r lx [] [])
  have wmem : evalO (r ++ [ω]) ∈
      (fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β} :=
    ⟨ω, ⟨omegaP, one_lt_omega0, wβ⟩, rfl⟩
  have bdd : BddAbove ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) :=
    ⟨_, fun z hz => (below z hz).le⟩
  apply le_antisymm _ (csSup_le ⟨_, wmem⟩ fun z hz => (below z hz).le)
  by_contra hlt
  rw [not_le] at hlt
  generalize hζ : sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) = ζ
    at hlt
  have k0 := le_csSup bdd wmem
  rw [hζ] at k0
  have z0 : ζ ≠ 0 := fun h => (evalO_isAddPrincipal (r ++ [ω])).2 (le_antisymm (h ▸ k0) zero_le)
  have εle : ω ^ log ω ζ ≤ ζ := opow_log_le_self ω z0
  have pε : IsAddPrincipal (ω ^ log ω ζ) :=
    ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have c := H3 _ _ pε (evalO_isAddPrincipal _) (εle.trans_lt hlt)
  rw [H2 _ hs] at c
  obtain ⟨y, py, gy, ly, cy⟩ : ∃ y, IsAddPrincipal y ∧ 1 < y ∧ y < β ∧
      SeqLexLT (tsExt (ω ^ log ω ζ)) (r ++ [y]) := by
    rcases c.below_snoc with k | k | ⟨x, v, k, xl⟩
    · exact ⟨ω, omegaP, one_lt_omega0, wβ, k.append_right _⟩
    · exact ⟨ω, omegaP, one_lt_omega0, wβ, by rw [k]; exact SeqLexLT.of_prefix _ (by simp)⟩
    · obtain ⟨y, py, xy, yb⟩ := lim (max x 1) (max_lt xl (one_lt_omega0.trans wβ))
      exact ⟨y, py, (le_max_right _ _).trans_lt xy, yb,
        by rw [k]; exact SeqLexLT.mid r ((le_max_left _ _).trans_lt xy) v []⟩
  have v := evalO_strictMono_of H2 H3 (tsExt_mem_ExtTS pε) (mem y py gy ly) cy
  rw [H1 _ pε] at v
  have zl := le_csSup bdd (⟨y, ⟨py, gy, ly⟩, rfl⟩ :
    evalO (r ++ [y]) ∈ (fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})
  rw [hζ] at zl
  obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp
    (evalO_isAddPrincipal (r ++ [y])).1).resolve_left (evalO_isAddPrincipal _).2
  rw [← he] at v zl
  have le' : log ω ζ < e := (opow_lt_opow_iff_right one_lt_omega0).mp v
  have : ζ < ω ^ e := (lt_opow_succ_log_self one_lt_omega0 ζ).trans_le
    (opow_le_opow_right omega0_pos (Order.succ_le_of_lt le'))
  exact absurd zl (not_le.mpr this)

/-! ## Part B — unconditional instances -/

private theorem epsMult' (e : IsEps a) : IsMultPrincipal a := by
  have p := isPrincipal_mul_omega0_opow_opow a
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

private theorem epsP' (e : IsEps a) : IsAddPrincipal a :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

private theorem mnfHead_le (hp : IsAddPrincipal b) : mnfHead b ≤ b := by
  have ht : 1 ≤ mnfTail b := by
    have sub := List.tail_sublist (mnfFactors b)
    exact Order.one_le_iff_ne_zero.mpr (mnf_prod_principal (s := (mnfFactors b).tail)
      ⟨(mnf_normal b).1.sublist sub, fun y hy => (mnf_normal b).2 y (sub.subset hy)⟩).2
  have le := mul_le_mul_of_nonneg_left ht (show 0 ≤ mnfHead b from zero_le)
  rwa [mul_one, mnf_split hp] at le

private theorem mnfHead_principal (b : TSOrd) : IsAddPrincipal (mnfHead b) := by
  unfold mnfHead
  cases h : mnfFactors b with
  | nil => exact ⟨isPrincipal_add_one, one_ne_zero⟩
  | cons x l => exact ((mnf_normal b).2 x (by rw [h]; simp)).2

/-- A multiplicative principal is its own multiplicative normal form. -/
theorem mnf_single (m : IsMultPrincipal b) (p : IsAddPrincipal b) : mnfFactors b = [b] :=
  mnf_unique (mnf_normal b) ⟨List.pairwise_singleton _ _, by simpa using And.intro m p⟩
    (by rw [mnf_prod p, List.prod_singleton])

/-- Below the next epsilon number above `τ`, tracking sequences are trivial. -/
theorem tsBase_below_eps (ht : IsE1 t) :
    ∀ a, IsAddPrincipal a → t ≤ a → a < infOp t → (∀ e, IsEps e → t < e → a < e) →
    tsBase t a = [a] := by
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
  intro p l u no
  have g : 1 ≤ t := ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)
  by_cases m : IsMultPrincipal a ∧ t < a
  · obtain ⟨_, h1, _, ⟨r, z, e, _, B⟩, _⟩ := lemma_3_21_full ht p l u
    cases r with
    | nil =>
      have k := (h1 m.1).1
      rw [e] at k ⊢
      simp at k
      subst k
      rfl
    | cons y r =>
      obtain ⟨E, ty, ya⟩ := B y (by simp)
      exact absurd (no y E ty) (not_lt.mpr ya.le)
  by_cases k : a ≤ t ^ ω
  · exact tsBase_small ht k m
  rw [not_le] at k
  have d : t < a := (left_le_opow _ omega0_pos).trans_lt k
  have na : ¬ IsMultPrincipal a := fun h => m ⟨h, d⟩
  obtain ⟨tl, l0, P0, E1, _, _, _⟩ := tsBase_bar_factor ht p d u
  obtain ⟨_, _, _, _, M, Ep, Eb⟩ := bar_mnf_split ht p na k u
  have IH := ih _ l0 P0 tl (l0.trans u) (fun e E te => l0.trans (no e E te))
  have la : log ω a ≠ 0 := by
    intro z
    have Y := powlog' p
    rw [z, opow_zero] at Y
    rw [← Y] at d
    exact (not_lt.mpr g) d
  have S := lastSplit_spec la
  have w0 : (lastSplit (log ω a)).1 ≠ 0 := by
    intro z
    rw [z, opow_zero] at Ep
    rw [Ep, Ordinal.div_one] at M
    exact na M
  have bā : a / bar (baseΩ t) a ≤ bar (baseΩ t) a := by
    rw [Eb, Ep]
    exact opow_le_opow_right omega0_pos (Ordinal.le_of_dvd w0 S.2.2.2)
  have unf : tsBase t a = tsJoin t (a / bar (baseΩ t) a) (tsBase t (bar (baseΩ t) a)) := by
    rw [tsBase, max_eq_left g, tsAt, if_neg u.ne, if_neg (fun h => na h.1), if_neg k.not_ge,
      dif_pos l0, tsBase, max_eq_left g]
  rw [unf, IH]
  unfold tsJoin
  simp only [List.reverse_singleton]
  split
  · rename_i c
    exact absurd (no _ c.1 c.2.1) (not_lt.mpr l0.le)
  · rw [tsInsertRev.eq_2, tsCandidate, if_neg (not_lt.mpr bā), E1]

private theorem fourth_none {p : EvalSeq} (h : ∀ z ∈ evalBlocks p b, z.2.length ≤ 1) :
    evalFourth p b = none := by
  unfold evalFourth evalPivot
  have k : (evalBlocks p b).filter (fun z => decide (1 < z.2.length)) = [] :=
    List.filter_eq_nil_iff.mpr (fun z hz => by simpa using h z hz)
  rw [k]
  rfl

private theorem blocks_roots {p : EvalSeq} (h : ∀ x ∈ p, x = evalRoot x) :
    evalBlocks p b = [(p, evalFinalBlock p b)] := by
  have k : p.dropWhile (fun a => decide (a = evalRoot a)) = [] :=
    dropWhile_nil (fun x hx => by simpa using h x hx)
  simp [evalBlocks, k]

private theorem evalO_stop {p : EvalSeq} (hp : IsAddPrincipal b) (h2 : ¬ EvalC2 p b)
    (h3 : ¬ EvalC3 p b) (hF : evalFourth p b = none) :
    evalO (p ++ [b]) = b ∧ Acc EvalCall (p ++ [b]) := by
  refine ⟨?_, .intro _ fun r hr => ?_⟩
  · rw [evalO_case4 hp h2 h3 (by simp [hF])]
    simp [hF]
  · have e : evalStep (p ++ [b]) = (none, b) := by
      simp [evalStep, evalLast, evalPlan, h2, h3, hF]
    simp [EvalCall, e] at hr

private theorem cast_succ_add (l : TSOrd) (n : ℕ) : l + ((n+1 : ℕ) : TSOrd) = l + ↑n + 1 := by
  rw [Nat.cast_succ, add_assoc]

private theorem seg_root {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    upsilonSeg (upsilon (l + ↑n + 1)) = (l, n+1) := by
  apply upsilonSeg_unique L (by rw [cast_succ_add])
  rw [cast_succ_add]
  exact upsilon_strictMono (Order.lt_add_one_iff.2 le_rfl)

private theorem segPrefix_roots {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    ∀ x ∈ segPrefix l n, x = evalRoot x := by
  induction n with
  | zero => simp [segPrefix]
  | succ n ih =>
    intro x hx
    rw [segPrefix.eq_2] at hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · rw [List.mem_singleton.mp h, evalRoot, seg_root L n]
      simp only
      rw [cast_succ_add]

/-- Segment roots: `o(υ_{λ+1},…,υ_{λ+n+1}) = υ_{λ+n+1}` (case 4, `n₀ = 0`), and the
evaluation terminates. -/
theorem evalO_segPrefix {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    evalO (segPrefix l (n+1)) = upsilon (l + ↑n + 1) ∧ Acc EvalCall (segPrefix l (n+1)) := by
  rw [segPrefix.eq_2]
  have eb : IsEps (upsilon (l + ↑n + 1)) := upsilon_succ_eps _
  have pb := epsP' eb
  have F := mnf_single (epsMult' eb) pb
  have hd : mnfHead (upsilon (l + ↑n + 1)) = upsilon (l + ↑n + 1) := by simp [mnfHead, F]
  have h3 : ¬ EvalC3 (segPrefix l n) (upsilon (l + ↑n + 1)) := fun h => by
    have k := h.2.2.1
    simp [F] at k
  have prev : ∀ k : ℕ, n = k + 1 →
      evalPrev (segPrefix l n) (upsilon (l + ↑n + 1)) = upsilon (l + ↑k + 1) := by
    rintro k rfl
    simp [evalPrev, segPrefix.eq_2]
  have lt : ∀ k : ℕ, n = k + 1 → upsilon (l + ↑k + 1) < upsilon (l + ↑n + 1) := by
    rintro k rfl
    rw [← cast_succ_add]
    exact upsilon_strictMono (Order.lt_add_one_iff.2 le_rfl)
  have h2 : ¬ EvalC2 (segPrefix l n) (upsilon (l + ↑n + 1)) := by
    rintro ⟨ne, le⟩
    cases n with
    | zero => exact ne rfl
    | succ k =>
      rw [hd, prev k rfl] at le
      exact (lt k rfl).not_ge le
  have fin : (evalFinalBlock (segPrefix l n) (upsilon (l + ↑n + 1))).length ≤ 1 := by
    unfold evalFinalBlock
    rw [if_neg h3]
    split_ifs
    · simp
    · cases n with
      | zero =>
        exfalso
        rename_i k
        apply k
        have r := seg_root L 0
        simp only [Nat.cast_zero, add_zero] at r ⊢
        simp only [evalPrev, segPrefix, List.getLast?_nil, Option.getD_none, List.headD_nil,
          evalBase, evalRoot, r]
        simp
      | succ k =>
        rw [prev k rfl, hd]
        have nz : l + ↑k + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (Order.lt_add_one_iff.2 le_rfl))
        have E : upsilon (l + ↑(k+1) + 1) = infOp (upsilon (l + ↑k + 1)) := by
          rw [cast_succ_add]; exact upsilon_succ nz
        rw [E, tsBase_inf _ (.inr (upsilon_eps _ nz))]
        simp
  have hF : evalFourth (segPrefix l n) (upsilon (l + ↑n + 1)) = none := by
    apply fourth_none
    rw [blocks_roots (segPrefix_roots L n)]
    simpa using fin
  exact evalO_stop pb h2 h3 hF

/-- **Thm 3.36(1),(2) at segment roots** `υ_{λ+n+1}` (`λ ∈ Lim₀`). -/
theorem thm_3_36_root {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    tsExt (upsilon (l + ↑n + 1)) = segPrefix l (n+1) ∧
    evalO (tsExt (upsilon (l + ↑n + 1))) = upsilon (l + ↑n + 1) ∧
    tsExt (evalO (segPrefix l (n+1))) = segPrefix l (n+1) := by
  have T : tsExt (upsilon (l + ↑n + 1)) = segPrefix l (n+1) := by
    rw [tsExt_eq_seg (seg_root L n), if_neg (Nat.succ_ne_zero n), if_pos (by rw [cast_succ_add])]
  refine ⟨T, by rw [T]; exact (evalO_segPrefix L n).1, by rw [(evalO_segPrefix L n).1, T]⟩

/-- **Thm 3.36(1),(2) on the band `υ_{λ+n+1}·ξ`, `ξ ∈ P ∩ (1, υ_{λ+n+1}]`**: here
`ts = (υ_{λ+1},…,υ_{λ+n+1}, ξ)` and `o` uses case 2 of Def. 3.35. -/
theorem thm_3_36_quot {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ)
    (px : IsAddPrincipal x) (gx : 1 < x) (le : x ≤ upsilon (l + ↑n + 1)) :
    tsExt (upsilon (l + ↑n + 1) * x) = segPrefix l (n+1) ++ [x] ∧
    evalO (segPrefix l (n+1) ++ [x]) = upsilon (l + ↑n + 1) * x ∧
    evalO (tsExt (upsilon (l + ↑n + 1) * x)) = upsilon (l + ↑n + 1) * x ∧
    tsExt (evalO (segPrefix l (n+1) ++ [x])) = segPrefix l (n+1) ++ [x] := by
  have eG : IsEps (upsilon (l + ↑n + 1)) := upsilon_succ_eps _
  have nz : l + ↑n + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (Order.lt_add_one_iff.2 le_rfl))
  have hG : IsE1 (upsilon (l + ↑n + 1)) := .inr eG
  have G0 : upsilon (l + ↑n + 1) ≠ 0 := ne_of_gt (zero_lt_one.trans (one_lt_of_eps eG))
  have q : upsilon (l + ↑n + 1) * x / upsilon (l + ↑n + 1) = x := Ordinal.mul_div_cancel x G0
  -- the evaluation side (case 2)
  obtain ⟨E, A⟩ := evalO_segPrefix L n
  have ne : segPrefix l (n+1) ≠ [] := by rw [segPrefix.eq_2]; simp
  have pv : evalPrev (segPrefix l (n+1)) x = upsilon (l + ↑n + 1) := by
    simp [evalPrev, segPrefix.eq_2]
  have ev : evalO (segPrefix l (n+1) ++ [x]) = upsilon (l + ↑n + 1) * x := by
    rw [evalO_case2 px ⟨ne, by rw [pv]; exact (mnfHead_le px).trans le⟩ A, E]
  -- the tracking side
  have Iu := opow_infOp hG
  have mI := epsMult' Iu
  have lu : upsilon (l + ↑n + 1) * x < infOp (upsilon (l + ↑n + 1)) :=
    mI.1 (lt_infOp hG) (le.trans_lt (lt_infOp hG))
  have ge : upsilon (l + ↑n + 1) ≤ upsilon (l + ↑n + 1) * x := by
    simpa using mul_le_mul_of_nonneg_left (Order.one_le_iff_ne_zero.mpr px.2)
      (zero_le (a := upsilon (l + ↑n + 1)))
  have seg : upsilonSeg (upsilon (l + ↑n + 1) * x) = (l, n+1) := by
    apply upsilonSeg_unique L (by rw [cast_succ_add]; exact ge)
    rw [cast_succ_add, upsilon_succ nz]; exact lu
  have neq : upsilon (l + ↑n + 1) * x ≠ upsilon (l + ↑n + 1) := by
    intro h
    have k := congrArg (· / upsilon (l + ↑n + 1)) h
    simp only [q, Ordinal.div_self G0] at k
    exact gx.ne' k
  obtain ⟨XM, _, GX⟩ := powOmega_facts eG
  have below : upsilon (l + ↑n + 1) * x < upsilon (l + ↑n + 1) ^ ω :=
    XM.1 GX (le.trans_lt GX)
  have T : tsExt (upsilon (l + ↑n + 1) * x) = segPrefix l (n+1) ++ [x] := by
    rw [tsExt_eq_seg seg, if_neg (Nat.succ_ne_zero n), cast_succ_add, if_neg neq,
      if_pos below, q]
  exact ⟨T, ev, by rw [T, ev], by rw [ev, T]⟩

/-- **Thm 3.36(1),(2) below the first epsilon number**: `ts(α) = (α)` and `o((α)) = α`
for every `α ∈ P` below every epsilon number. -/
theorem thm_3_36_below_eps (p : IsAddPrincipal a) (no : ∀ e, IsEps e → a < e) :
    tsExt a = [a] ∧ evalO [a] = a ∧ evalO (tsExt a) = a ∧ tsExt (evalO [a]) = [a] := by
  have u1e : IsEps (upsilon 1) := by unfold IsEps; simpa using upsilon_succ_eps 0
  have au : a < upsilon 1 := no _ u1e
  have seg : upsilonSeg a = (0, 0) := upsilonSeg_eq_zero_iff.mpr au
  have one : IsE1 (1 : TSOrd) := .inl rfl
  have a1 : 1 ≤ a := Order.one_le_iff_ne_zero.mpr p.2
  have iu : infOp 1 = upsilon 1 := upsilon_one.symm
  have B : ∀ y, IsAddPrincipal y → y ≤ a → tsBase 1 y = [y] := fun y py ya =>
    tsBase_below_eps one y py (Order.one_le_iff_ne_zero.mpr py.2) (by rw [iu]; exact ya.trans_lt au)
      (fun e E _ => ya.trans_lt (no e E))
  have T : tsExt a = [a] := by
    rw [tsExt_eq_seg seg, if_pos rfl, upsilon_zero]
    have k : tsBase 0 a = tsBase 1 a := by simp only [tsBase, max_eq_right zero_le_one, max_self]
    rw [k, B a p le_rfl]
  have base : evalBase a = 1 := by
    simp [evalBase, evalRoot, seg, upsilon_zero]
  have pv : evalPrev [] a = 1 := by simp [evalPrev, base]
  have h2 : ¬ EvalC2 [] a := fun h => h.1 rfl
  have h3 : ¬ EvalC3 [] a := fun h => (not_lt.mpr (mnfHead_le p)) (no _ h.2.1)
  have fin : (evalFinalBlock [] a).length ≤ 1 := by
    unfold evalFinalBlock
    rw [if_neg h3, pv]
    split_ifs
    · simp
    · rw [B _ (mnfHead_principal a) (mnfHead_le p)]; simp
  have hF : evalFourth [] a = none := by
    apply fourth_none
    rw [blocks_roots (by simp)]
    simpa using fin
  have ev := (evalO_stop p h2 h3 hF).1
  simp only [List.nil_append] at ev
  exact ⟨T, ev, by rw [T, ev], by rw [ev, T]⟩

#print axioms evalO_strictMono_of
#print axioms tsExt_evalO_of_inj
#print axioms SeqLexLT.below_snoc
#print axioms IsExtTS.snoc_le
#print axioms evalO_continuous_of
#print axioms mnf_single
#print axioms tsBase_below_eps
#print axioms evalO_segPrefix
#print axioms thm_3_36_root
#print axioms thm_3_36_quot
#print axioms thm_3_36_below_eps
end LogicUnity.CrossRepo.Wilken2021
