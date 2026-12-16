import LogicUnity.CrossRepo.Wilken2021TSBijectionHat
/-!
# W17 — Theorem 3.36(1),(2) on all multiplicative principals; Def. 3.35 case 2 propagation

For `α ∈ M ∩ P`, `ts(α) = (υ_{λ+1},…,υ_{λ+m})⌢tsτ(α)` where `tsτ(α)` is the µ-parent chain of
Def. 3.19 (`τ = υ_{λ+m}`, or `1`). We show that **every local block of Def. 3.35 is a singleton**:
* `tsBase_step_single` (base change along the chain): if `tsτ(y) = tsτ(x)⌢(y)` with `x ∈ E`,
  `y ∈ M`, then `ts_x(y) = (y)`. Otherwise the µ-parent `π ∈ (x, y)` of `y` in base `x` would, via
  `muBase_between` and W16's laminarity lemma, make `tsτ(π)` a prefix of `tsτ(x)`, so `π ≤ x`.
* `evalPrev_take` identifies the `evalPrev` of W15's `evalBlocks` with the previous chain entry.
* `evalBlocks_single`: all `lSeq` entries are `1`, so `n₀ = 0` and `o(ts(α)) = α` (case 4).

`thm_3_36_mult` gives Thm 3.36(1),(2) **unconditionally for every `α ∈ M`** (all υ-segments), with
termination of `o` (`Acc EvalCall`). `evalO_snoc_case2` is Def. 3.35 case 2, and it propagates
3.36(1) along every Def. 3.20.2.1 join `ts(ᾱ·β) = ts(ᾱ)⌢β` (`thm_3_36_join21`).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b g x y : TSOrd} {s : List TSOrd}

private theorem epsP₅ (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

private theorem epsMult₅ (e : IsEps a) : IsMultPrincipal a := by
  have p := isPrincipal_mul_omega0_opow_opow a
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

/-! ### Base change along a µ-parent chain -/

/-- If `tsτ(y) = tsτ(x)⌢(y)` (`x ∈ E`, `y ∈ M`), then `ts_x(y) = (y)`. -/
theorem tsBase_step_single (ht : IsE1 t) (ex : IsEps x) (tx : t < x) (py : IsAddPrincipal y)
    (my : IsMultPrincipal y) (xy : x < y) (yu : y < infOp t)
    (E : tsBase t y = tsBase t x ++ [y]) : tsBase x y = [y] := by
  have hx : IsE1 x := .inr ex
  have xu : x < infOp t := xy.trans yu
  have yu' : y < infOp x := by rw [infOp_eq_of_mem_Ico ht hx tx.le xu]; exact yu
  rw [tsBase_mult hx my xy yu', tsMult, dif_neg]
  intro k
  obtain ⟨_, c, πy, eπ, xπ⟩ := tsIndex_parent hx py xy yu' k.1
  have πu : loc (baseΩ x) y (tsIndex x y) < infOp t := πy.trans yu
  rw [← muBase_between ht ex eπ tx xπ πu] at c
  obtain ⟨v, vn, ve, _⟩ := tsBase_prefix_of_mu ht eπ (tx.trans xπ) y πy py my yu c
  have last := ((lemma_3_21_full ht (epsP₅ eπ) (tx.trans xπ).le πu).2.1 (epsMult₅ eπ)).1
  obtain ⟨r', z', Eπ, _, _⟩ := tsBase_bounded ht (epsP₅ eπ) (tx.trans xπ).le πu
  rw [Eπ, List.getLast?_concat] at last
  have πm : loc (baseΩ x) y (tsIndex x y) ∈ tsBase t (loc (baseΩ x) y (tsIndex x y)) := by
    rw [Eπ]; simp [Option.some.inj last]
  obtain ⟨v', y', rfl⟩ : ∃ v' y', v = v' ++ [y'] := by
    rcases List.eq_nil_or_concat v with h0 | ⟨v', y', h0⟩
    · exact absurd h0 vn
    · exact ⟨v', y', by rw [h0, List.concat_eq_append]⟩
  rw [E, ← List.append_assoc] at ve
  obtain ⟨pre, _⟩ := List.append_singleton_inj.mp ve
  obtain ⟨r, z, Ex, Bx, zx⟩ := tsBase_bounded ht (epsP₅ ex) tx.le xu
  have πx : loc (baseΩ x) y (tsIndex x y) ∈ tsBase t x := by
    rw [pre]; exact List.mem_append_left _ πm
  rw [Ex] at πx
  have le : loc (baseΩ x) y (tsIndex x y) ≤ x := by
    rcases List.mem_append.mp πx with h | h
    · exact (Bx _ h).le
    · rw [List.mem_singleton.mp h]; exact zx
  exact absurd le (not_le.mpr xπ)

theorem MultPath.tsBase_eq (h : MultPath t s x) : tsBase t x = s := by
  cases h with
  | first _ e _ => exact e
  | step _ _ _ _ e _ => exact e

theorem MultPath.getLast_eq (h : MultPath t s x) : s.getLast? = some x := by
  cases h with
  | first => rfl
  | step => exact List.getLast?_concat

theorem MultPath.base_lt (h : MultPath t s x) : t < x := by
  induction h with
  | first l _ _ => exact l
  | step _ _ d _ _ _ ih => exact ih.trans d

/-- Along the chain `τ, α₁, …, αₙ` of Def. 3.19 every step has a singleton relative `ts`. -/
theorem MultPath.chain (ht : IsE1 t) (h : MultPath t s x) :
    IsAddPrincipal x → IsMultPrincipal x → x < infOp t →
    ∀ i (hi : i < s.length), tsBase ((t :: s)[i]'(by simp; omega)) s[i] = [s[i]] := by
  induction h with
  | first l e _ =>
    intro _ _ _ i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simpa using e
  | @step s x a R ex d _ e _ ih =>
    intro pa ma u i hi
    have IH := ih (epsP₅ ex) (epsMult₅ ex) (d.trans u)
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · have e1 : (t :: (s ++ [a]))[i]'(by simp; omega) = (t :: s)[i]'(by simp; omega) := by
        simp only [← List.cons_append]; exact List.getElem_append_left _
      have e2 : (s ++ [a])[i]'(by simp; omega) = s[i] := List.getElem_append_left h
      rw [e1, e2]; exact IH i h
    · subst h
      obtain ⟨s0, hs0⟩ := List.getLast?_eq_some_iff.mp R.getLast_eq
      have e1 : (t :: (s ++ [a]))[s.length]'(by simp) = x := by subst hs0; simp
      have e2 : (s ++ [a])[s.length]'(by simp) = a := by simp
      rw [e1, e2]
      exact tsBase_step_single ht ex R.base_lt pa ma d u (by rw [e, R.tsBase_eq])

/-! ### `evalPrev` and the blocks of Def. 3.35 -/

/-- `evalPrev` inside `evalBlocks` is the previous chain entry (the relativizing base at the start). -/
theorem evalPrev_take (R s : List TSOrd) : ∀ i (hi : i < s.length),
    evalPrev (R ++ s.take i) s[i] =
      (R.getLast?.getD (evalBase (s.headD 1)) :: s)[i]'(by simp; omega) := by
  intro i hi
  cases i with
  | zero =>
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero, evalPrev]
    cases R with
    | nil =>
      cases s with
      | nil => simp at hi
      | cons y s => simp
    | cons r R =>
      cases h : (r :: R).getLast? with
      | none => simp at h
      | some z => rfl
  | succ j =>
    have hj : j < s.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, ← List.append_assoc]
    simp only [evalPrev, List.getLast?_concat, Option.getD_some, List.getElem_cons_succ]

private theorem dropWhile_roots {R s : List TSOrd} (hR : ∀ x ∈ R, x = evalRoot x)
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

/-- All local blocks are singletons when the chain steps are (`lSeq = (1,…,1)`). -/
theorem evalBlocks_single {R s' : List TSOrd} {b : TSOrd} (hR : ∀ x ∈ R, x = evalRoot x)
    (hs : ∀ x ∈ s'.head?, x ≠ evalRoot x)
    (chain : ∀ i (hi : i < (s' ++ [b]).length),
      tsBase (evalPrev (R ++ (s' ++ [b]).take i) (s' ++ [b])[i]) (s' ++ [b])[i] =
        [(s' ++ [b])[i]])
    (hfin : (evalFinalBlock (R ++ s') b).length ≤ 1) :
    ∀ z ∈ evalBlocks (R ++ s') b, z.2.length ≤ 1 := by
  intro z hz
  simp only [evalBlocks, dropWhile_roots hR hs] at hz
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hi
    have hl : (R ++ s').length - s'.length = R.length := by simp
    have ht : (R ++ s').take (R.length + i) = R ++ s'.take i := by
      rw [List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left]
    have ht' : s'.take i = (s' ++ [b]).take i := (List.take_append_of_le_length hi.le).symm
    have hg : s'[i]?.getD 1 = (s' ++ [b])[i]'(by simp; omega) := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_append_left hi]
    simp only [hl, ht, ht', hg]
    rw [chain i (by simp; omega)]
    simp
  · rw [List.mem_singleton.mp h]; exact hfin

private theorem fourth_none₅ {p : EvalSeq} (h : ∀ z ∈ evalBlocks p b, z.2.length ≤ 1) :
    evalFourth p b = none := by
  unfold evalFourth evalPivot
  have k : (evalBlocks p b).filter (fun z => decide (1 < z.2.length)) = [] :=
    List.filter_eq_nil_iff.mpr (fun z hz => by simpa using h z hz)
  rw [k]
  rfl

/-- Def. 3.35 case 4 with `n₀ = 0`: `o(α⌢β) = β`, and the evaluation terminates. -/
theorem evalO_stop' {p : EvalSeq} (hp : IsAddPrincipal b) (h2 : ¬ EvalC2 p b)
    (h3 : ¬ EvalC3 p b) (hF : evalFourth p b = none) :
    evalO (p ++ [b]) = b ∧ Acc EvalCall (p ++ [b]) := by
  refine ⟨?_, .intro _ fun r hr => ?_⟩
  · rw [evalO_case4 hp h2 h3 (by simp [hF])]
    simp [hF]
  · have e : evalStep (p ++ [b]) = (none, b) := by
      simp [evalStep, evalLast, evalPlan, h2, h3, hF]
    simp [EvalCall, e] at hr

/-- Def. 3.35 case 2: `o(α⌢β) = o(α)·β` when `β`'s first MNF factor is `≤ αₙ`, and the
evaluation terminates when that of `α` does. -/
theorem evalO_snoc_case2 {p : EvalSeq} (h : Acc EvalCall p) (hp : IsAddPrincipal b)
    (c2 : EvalC2 p b) : evalO (p ++ [b]) = evalO p * b ∧ Acc EvalCall (p ++ [b]) := by
  refine ⟨evalO_case2 hp c2 h, .intro _ fun r hr => ?_⟩
  have e : evalStep (p ++ [b]) = (some p, b) := by
    simp [evalStep, evalLast, evalPlan, c2]
  simp only [EvalCall, e, Option.some.injEq] at hr
  rw [← hr]; exact h

private theorem notC3_mult (pb : IsAddPrincipal b) (mb : IsMultPrincipal b) (p : EvalSeq) :
    ¬ EvalC3 p b := fun h => by
  have k := h.2.2.1
  simp [mnf_single mb pb] at k

private theorem head_mult (pb : IsAddPrincipal b) (mb : IsMultPrincipal b) : mnfHead b = b := by
  simp [mnfHead, mnf_single mb pb]

/-! ### Segment bookkeeping -/

private theorem cast_succ_add₅ (l : TSOrd) (n : ℕ) : l + ((n+1 : ℕ) : TSOrd) = l + ↑n + 1 := by
  rw [Nat.cast_succ, add_assoc]

private theorem seg_root₅ {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    upsilonSeg (upsilon (l + ↑n + 1)) = (l, n+1) := by
  apply upsilonSeg_unique L (by rw [cast_succ_add₅])
  rw [cast_succ_add₅]
  exact upsilon_strictMono (Order.lt_add_one_iff.2 le_rfl)

private theorem segPrefix_roots₅ {l : TSOrd} (L : l = 0 ∨ Order.IsSuccLimit l) (n : ℕ) :
    ∀ x ∈ segPrefix l n, x = evalRoot x := by
  induction n with
  | zero => simp [segPrefix]
  | succ n ih =>
    intro x hx
    rw [segPrefix.eq_2] at hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · rw [List.mem_singleton.mp h, evalRoot, seg_root₅ L n]
      simp only
      rw [cast_succ_add₅]

private theorem evalRoot_of_seg {l : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (lo : upsilon (l + m) ≤ x) (hi : x < upsilon (l + m + 1)) : evalRoot x = upsilon (l + m) := by
  rw [evalRoot, upsilonSeg_unique L lo hi]

/-- A multiplicative principal above an epsilon `γ` is at least `γ^ω`. -/
theorem mult_ge_powOmega (eg : IsEps g) (m : IsMultPrincipal a) (ga : g < a) : g ^ ω ≤ a := by
  have wg : ω ≤ g := omega0_le_of_opow_self eg
  rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp m.1 with h | ⟨e, he⟩
  · exact absurd (h.trans_lt ((by norm_num : (2 : TSOrd) < 3).trans_le
      ((Order.add_one_le_of_lt (by norm_num : (2 : TSOrd) < 3)).trans' le_rfl |>.trans' le_rfl)))
      (fun k => by
        have : (2 : TSOrd) < ω := by exact_mod_cast (natCast_lt_omega0 2)
        exact absurd (h.trans_lt this) (not_lt.mpr (wg.trans ga.le)))
  · simp only at he
    rw [← he] at ga ⊢
    have E : g ^ ω = ω ^ ω ^ (g + 1) := by
      conv_lhs => rw [← (show ω ^ g = g from eg)]
      rw [← opow_mul, opow_add, opow_one, show (ω : TSOrd) ^ g = g from eg]
    rw [E]
    have k : (ω : TSOrd) ^ ω ^ g < ω ^ ω ^ e := by
      rwa [show (ω : TSOrd) ^ g = g from eg, show (ω : TSOrd) ^ g = g from eg]
    have k2 := (opow_lt_opow_iff_right one_lt_omega0).mp ((opow_lt_opow_iff_right one_lt_omega0).mp k)
    exact opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt k2))

/-! ### Theorem 3.36(1),(2) on `M` -/

/-- **Thm 3.36(1),(2) for every multiplicative principal** `α`: `o(ts(α)) = α`, the evaluation
terminates, and `ts(o(ts(α))) = ts(α)`. -/
theorem thm_3_36_mult (pa : IsAddPrincipal a) (ma : IsMultPrincipal a) :
    evalO (tsExt a) = a ∧ Acc EvalCall (tsExt a) ∧ tsExt (evalO (tsExt a)) = tsExt a := by
  suffices H : evalO (tsExt a) = a ∧ Acc EvalCall (tsExt a) from ⟨H.1, H.2, by rw [H.1]⟩
  obtain ⟨⟨l, m⟩, e⟩ : ∃ p, upsilonSeg a = p := ⟨_, rfl⟩
  have spec := upsilonSeg_spec a
  rw [e] at spec
  obtain ⟨L, lo, hi⟩ := spec
  dsimp only at L lo hi
  have hτ : IsE1 (max (upsilon (l + m)) 1) := isE1_max (upsilon_zero_or_eps _)
  have τu : infOp (max (upsilon (l + m)) 1) = upsilon (l + m + 1) := (upsilon_add_one _).symm
  have a1 : 1 ≤ a := Order.one_le_iff_ne_zero.mpr pa.2
  have τa : max (upsilon (l + m)) 1 ≤ a := max_le lo a1
  have au : a < infOp (max (upsilon (l + m)) 1) := by rw [τu]; exact hi
  -- segment roots
  by_cases root : a = max (upsilon (l + m)) 1
  · cases m with
    | succ n =>
      have eG : IsEps (upsilon (l + ↑(n+1))) := upsilon_eps _ (by
        intro z
        have k : ((n+1 : ℕ) : TSOrd) ≤ l + ↑(n+1) := le_add_self
        rw [z] at k
        exact absurd (Nat.cast_eq_zero.mp (le_antisymm k zero_le)) (Nat.succ_ne_zero n))
      rw [max_eq_left (one_lt_of_eps eG).le, cast_succ_add₅] at root
      subst root
      have T := (thm_3_36_root L n).1
      rw [T]
      exact evalO_segPrefix L n
    | zero =>
      have hb : evalBase a = a := by
        rw [evalBase, evalRoot_of_seg (m := 0) L lo hi]
        exact root.symm
      simp only [Nat.cast_zero, add_zero] at root
      have ha1 : IsE1 a := root ▸ isE1_max (upsilon_zero_or_eps l)
      have pv : evalPrev [] a = a := by
        simp only [evalPrev, List.getLast?_nil, Option.getD_none, List.headD_nil, hb]
      have T : tsExt a = [a] := by
        rw [tsExt_eq_seg e, if_pos rfl]
        have k : tsBase (upsilon l) a = tsBase (max (upsilon l) 1) a := by
          simp only [tsBase, max_assoc, max_self]
        rw [k, ← root]; exact tsBase_self ha1
      rw [T]
      have bl : ∀ z ∈ evalBlocks ([] ++ []) a, z.2.length ≤ 1 := by
        apply evalBlocks_single (by simp) (by simp)
        · intro i hi
          simp only [List.nil_append, List.length_singleton, Nat.lt_one_iff] at hi
          subst hi
          simp only [List.nil_append, List.take_zero, List.getElem_cons_zero, pv]
          exact tsBase_self ha1
        · unfold evalFinalBlock
          rw [if_pos (by rw [List.nil_append, pv])]; simp
      have h := evalO_stop' (p := []) pa (fun h => h.1 rfl) (notC3_mult pa ma [])
        (fourth_none₅ (by simpa using bl))
      simpa using h
  have τa' : max (upsilon (l + m)) 1 < a := lt_of_le_of_ne τa (Ne.symm root)
  -- `tsExt α = R⌢tsτ(α)`
  have TE : tsExt a = segPrefix l m ++ tsBase (max (upsilon (l + m)) 1) a := by
    rw [tsExt_eq_seg e]
    cases m with
    | zero =>
      rw [if_pos rfl]
      simp only [segPrefix, List.nil_append, Nat.cast_zero, add_zero, tsBase, max_assoc, max_self]
    | succ n =>
      have eG : IsEps (upsilon (l + ↑(n+1))) := upsilon_eps _ (by
        intro z
        have k : ((n+1 : ℕ) : TSOrd) ≤ l + ↑(n+1) := le_add_self
        rw [z] at k
        exact absurd (Nat.cast_eq_zero.mp (le_antisymm k zero_le)) (Nat.succ_ne_zero n))
      have mx : max (upsilon (l + ↑(n+1))) 1 = upsilon (l + ↑(n+1)) :=
        max_eq_left (one_lt_of_eps eG).le
      rw [mx] at root τa'
      rw [if_neg (Nat.succ_ne_zero n), if_neg root,
        if_neg (not_lt.mpr (mult_ge_powOmega eG ma τa')), mx]
  rw [TE]
  -- the chain
  have P := lemma_3_21_mult hτ pa ma τa' au
  obtain ⟨s', hs'⟩ := List.getLast?_eq_some_iff.mp P.getLast_eq
  have ch := P.chain hτ pa ma au
  rw [hs'] at ch
  obtain ⟨r0, z0, Er, Br, _⟩ := tsBase_bounded hτ pa τa au
  rw [hs'] at Er
  obtain ⟨Er1, _⟩ := List.append_singleton_inj.mp Er
  rw [← Er1] at Br
  -- the head of `ts(α)` lies in the segment
  obtain ⟨h0, w0, E0, τh⟩ := tsBase_mult_head hτ pa ma τa' au
  rw [hs'] at E0
  have h0a : h0 ≤ a := by
    cases s' with
    | nil => exact (List.cons.inj E0).1 ▸ le_rfl
    | cons y r =>
      rw [List.cons_append] at E0
      exact (List.cons.inj E0).1 ▸ (Br y (by simp)).le
  have hseg : evalRoot h0 = upsilon (l + m) :=
    evalRoot_of_seg L ((le_max_left _ _).trans τh.le) (h0a.trans_lt hi)
  -- the starting base
  have τ0 : (segPrefix l m).getLast?.getD (evalBase ((s' ++ [a]).headD 1)) =
      max (upsilon (l + m)) 1 := by
    cases m with
    | zero =>
      rw [E0]
      simp only [segPrefix, List.getLast?_nil, Option.getD_none, List.headD_cons, evalBase, hseg]
    | succ n =>
      rw [segPrefix.eq_2, List.getLast?_concat, Option.getD_some, cast_succ_add₅]
      have eG : IsEps (upsilon (l + ↑n + 1)) := upsilon_succ_eps _
      rw [max_eq_left (one_lt_of_eps eG).le]
  have chainP : ∀ i (hi : i < (s' ++ [a]).length),
      tsBase (evalPrev (segPrefix l m ++ (s' ++ [a]).take i) (s' ++ [a])[i]) (s' ++ [a])[i] =
        [(s' ++ [a])[i]] := by
    intro i hi
    rw [evalPrev_take (segPrefix l m) (s' ++ [a]) i hi]
    simp only [τ0]
    exact ch i hi
  have hR := segPrefix_roots₅ L m
  have hhead : ∀ x ∈ s'.head?, x ≠ evalRoot x := by
    intro x hx
    cases s' with
    | nil => simp at hx
    | cons y r =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [List.cons_append] at E0
      rw [(List.cons.inj E0).1, hseg]
      exact ne_of_gt ((le_max_left _ _).trans_lt τh)
  -- the last chain step
  have ga : (s' ++ [a])[s'.length]'(by simp) = a := by simp
  have kEnd := evalPrev_take (segPrefix l m) (s' ++ [a]) s'.length (by simp)
  rw [List.take_append_length, ga] at kEnd
  -- `evalPrev` at the end is below `α`
  have prevlt : evalPrev (segPrefix l m ++ s') a < a := by
    rw [kEnd]
    simp only [τ0]
    rcases Nat.eq_zero_or_pos s'.length with h | h
    · have : s' = [] := List.length_eq_zero_iff.mp h
      subst this
      simpa using τa'
    · obtain ⟨j, hj⟩ : ∃ j, s'.length = j + 1 := ⟨s'.length - 1, by omega⟩
      simp only [hj, List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega)]
      exact Br _ (List.getElem_mem _)
  have cEnd := chainP s'.length (by simp)
  rw [List.take_append_length, ga] at cEnd
  have bl := evalBlocks_single (b := a) hR hhead chainP (by
    unfold evalFinalBlock
    rw [if_neg (not_le.mpr prevlt), if_neg (notC3_mult pa ma _), head_mult pa ma, cEnd]
    simp)
  have h2 : ¬ EvalC2 (segPrefix l m ++ s') a := fun h => by
    have k := h.2
    rw [head_mult pa ma] at k; exact absurd k (not_le.mpr prevlt)
  have r := evalO_stop' pa h2 (notC3_mult pa ma _) (fourth_none₅ bl)
  rw [hs', ← List.append_assoc]
  exact r

/-- **Thm 3.36(1)** propagates along every Def. 3.20.2.1 join `ts(ᾱ·β) = ts(ᾱ)⌢β`
(`β ∈ M`, `β ≤` last entry of `ts(ᾱ)`), via Def. 3.35 case 2. -/
theorem thm_3_36_join21 {a' : TSOrd} (pa : IsAddPrincipal a) (pb : IsAddPrincipal b)
    (mb : IsMultPrincipal b) (H : evalO (tsExt a) = a ∧ Acc EvalCall (tsExt a))
    (E : tsExt a' = tsExt a ++ [b]) (bl : b ≤ (tsExt a).getLast?.getD 1) (e : a' = a * b) :
    evalO (tsExt a') = a' ∧ Acc EvalCall (tsExt a') := by
  have ne : tsExt a ≠ [] := by
    obtain ⟨y, w, k, _⟩ : ∃ y w, tsExt a = y :: w ∧ True := by
      obtain ⟨l, _, c, _, h⟩ := tsExt_mem_ExtTS pa
      rcases h with ⟨k, _⟩ | ⟨r, x, k, _⟩
      · exact ⟨c, [], k, trivial⟩
      · cases r with
        | nil => exact ⟨x, [c], k, trivial⟩
        | cons y r => exact ⟨y, r ++ [x, c], k, trivial⟩
    rw [k]; simp
  have c2 : EvalC2 (tsExt a) b := by
    refine ⟨ne, ?_⟩
    rw [head_mult pb mb, evalPrev]
    obtain ⟨z, hz⟩ : ∃ z, (tsExt a).getLast? = some z := by
      cases h : (tsExt a).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) ne
      | some z => exact ⟨z, rfl⟩
    rw [hz] at bl ⊢
    exact bl
  obtain ⟨v, A⟩ := evalO_snoc_case2 H.2 pb c2
  rw [E, v, H.1, e]
  exact ⟨rfl, A⟩

#print axioms tsBase_step_single
#print axioms MultPath.tsBase_eq
#print axioms MultPath.getLast_eq
#print axioms MultPath.base_lt
#print axioms MultPath.chain
#print axioms evalPrev_take
#print axioms evalBlocks_single
#print axioms evalO_stop'
#print axioms evalO_snoc_case2
#print axioms mult_ge_powOmega
#print axioms thm_3_36_mult
#print axioms thm_3_36_join21
end LogicUnity.CrossRepo.Wilken2021
