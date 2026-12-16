import LogicUnity.CrossRepo.Wilken2021Thm336Wf
/-!
# W18 — Theorem 3.36 by induction along `<lex`, and the shape obligations of Def. 3.35

`evalO_of_go` / `evalO_of_stop` unfold one step of W15's `evalO`. `thm_3_36_of_steps` runs the
induction of Wilken's proof of Thm. 3.36(2) (cf. Thm. 3.20 of [59]). It uses `<lex` on `λ-TS`
(`lamTS_acc`) in place of `lSeq`, and needs one local obligation `StepOK` per node.

Discharged here, unconditionally:
* the multipliers are additive principal (all cases);
* case 2 calls `o(α)`, which is again in `λ-TS` and lex-below `α⌢β`;
* case 3 calls `o(h_{β₂}(α⌢β₁))`, which is lex-below `α⌢β` (`hOp_shape`, `mnfHead_lt`);
* every `h_β(α⌢γ)` has the form `α⌢(γ,…)` (`hOp_shape`).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-! ### One step of `evalO` -/

theorem evalStep_snoc (p : List TSOrd) (b : TSOrd) : evalStep (p ++ [b]) = evalPlan p b := by
  simp [evalStep, evalLast]

theorem snoc_of_ne {s : List TSOrd} (hs : s ≠ []) : ∃ p b, s = p ++ [b] :=
  ⟨s.dropLast, s.getLast hs, (List.dropLast_append_getLast hs).symm⟩

/-- A recursive step of Def. 3.35: `o(s) = o(r)·c`. -/
theorem evalO_of_go {s r : List TSOrd} {c : TSOrd} (hs : s ≠ []) (e : evalStep s = (some r, c))
    (hc : IsAddPrincipal c) (h : Acc EvalCall r) :
    evalO s = evalO r * c ∧ Acc EvalCall s := by
  refine ⟨?_, .intro _ fun r' hr' => ?_⟩
  · obtain ⟨p, b, rfl⟩ := snoc_of_ne hs
    rw [evalStep_snoc] at e
    unfold evalPlan at e
    split_ifs at e with h2 h3
    · simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact evalO_case2 hc h2 h
    · simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact evalO_case3 h3 h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨hF, rfl⟩ := e
      rw [evalO_case4 hc h2 h3 (fun r' hr' => by rw [hF] at hr'; cases hr'; exact h), hF]
      rfl
  · have k : (evalStep s).1 = some r' := hr'
    rw [e] at k
    cases k
    exact h

/-- A terminal step of Def. 3.35 (case 1, or case 4 with `n₀ = 0`): `o(s) = c`. -/
theorem evalO_of_stop {s : List TSOrd} {c : TSOrd} (hs : s ≠ []) (e : evalStep s = (none, c))
    (hc : IsAddPrincipal c) : evalO s = c ∧ Acc EvalCall s := by
  obtain ⟨p, b, rfl⟩ := snoc_of_ne hs
  rw [evalStep_snoc] at e
  unfold evalPlan at e
  split_ifs at e with h2 h3
  · simp at e
  · simp at e
  · simp only [Prod.mk.injEq] at e
    obtain ⟨hF, rfl⟩ := e
    exact evalO_stop' hc h2 h3 hF

/-! ### The induction -/

/-- What Def. 3.35 owes at one node `s` of the evaluation tree, for Thm. 3.36(2). -/
def StepOK (l : TSOrd) (s : List TSOrd) : Prop :=
  (∀ c, evalStep s = (none, c) → IsAddPrincipal c ∧ tsExt c = s) ∧
  (∀ r c, evalStep s = (some r, c) → IsLamTS l r ∧ SeqLexLT r s ∧ IsAddPrincipal c ∧
    ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * c) = s)

/-- **Thm. 3.36(2) on `λ-TS` from the local obligations**, by induction along `<lex`.
Termination of `o` comes out of the same induction. -/
theorem thm_3_36_of_steps {l : TSOrd} (H : ∀ s, IsLamTS l s → StepOK l s) :
    ∀ s, IsLamTS l s → Acc EvalCall s ∧ tsExt (evalO s) = s := by
  intro s hs
  have A := lamTS_acc l s hs
  revert hs
  induction A with
  | intro s _ ih =>
    intro hs
    obtain ⟨Hstop, Hgo⟩ := H s hs
    have ne := lamTS_ne_nil hs
    rcases e : evalStep s with ⟨_ | r, c⟩
    · obtain ⟨pc, T⟩ := Hstop c e
      obtain ⟨v, A⟩ := evalO_of_stop ne e pc
      exact ⟨A, by rw [v, T]⟩
    · obtain ⟨hr, lt, pc, lift⟩ := Hgo r c e
      obtain ⟨Ar, Tr⟩ := ih r ⟨hr, lt⟩ hr
      obtain ⟨v, A⟩ := evalO_of_go ne e pc Ar
      exact ⟨A, by rw [v]; exact lift _ (evalO_isAddPrincipal r) Tr⟩

/-! ### Shape of `h` (Def. 3.34) -/

theorem mts_head (t a : TSOrd) : ∀ b, ∃ w, mts t a b = a :: w := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rw [mts.eq_def]
    split
    · rename_i h
      obtain ⟨w, hw⟩ := ih _ (Nat.find_spec h).2.1
      exact ⟨w ++ [b], by simp only [hw, List.cons_append]⟩
    · exact ⟨[], rfl⟩

theorem skAt_head (t b a : TSOrd) : ∃ w, skAt t b a = a :: w := by
  rw [skAt.eq_def]
  split
  · dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem skim_head (b g : TSOrd) (p : List TSOrd) (hp : p = [] ∨ p.head? = some g) :
    ∃ w, p.dropLast ++ sk b (p.getLast?.getD g) = g :: w := by
  rcases hp with rfl | hp
  · obtain ⟨w, hw⟩ := skAt_head (evalBase g) b g
    exact ⟨w, by simp [sk, hw]⟩
  · cases p with
    | nil => simp at hp
    | cons x p =>
      simp only [List.head?_cons, Option.some.injEq] at hp
      subst hp
      cases p with
      | nil =>
        obtain ⟨w, hw⟩ := skAt_head (evalBase x) b x
        exact ⟨w, by simp [sk, hw]⟩
      | cons y p => exact ⟨_, by rw [List.dropLast_cons_cons, List.cons_append]⟩

/-- **Every `h_β(α⌢γ)` has the form `α⌢(γ,…)`** (Def. 3.34, W15 `hOp`). -/
theorem hOp_shape (b : TSOrd) (s : List TSOrd) (g : TSOrd) : ∃ w, hOp b s g = s ++ g :: w := by
  unfold hOp
  split
  · obtain ⟨w, hw⟩ := mts_head (evalBase g) g b
    have hp : (g :: w).dropLast = [] ∨ (g :: w).dropLast.head? = some g := by
      cases w with
      | nil => left; rfl
      | cons y w => right; rw [List.dropLast_cons_cons]; rfl
    obtain ⟨v, hv⟩ := skim_head b g _ hp
    refine ⟨v, ?_⟩
    simp only [hw, List.append_assoc, hv]
  · split
    · obtain ⟨w, hw⟩ := skAt_head (evalBase g) b g
      exact ⟨w, by simp [sk, hw]⟩
    · exact ⟨[], rfl⟩

/-! ### MNF facts -/

theorem mnfTail_principal (b : TSOrd) : IsAddPrincipal (mnfTail b) := by
  have sub := List.tail_sublist (mnfFactors b)
  exact mnf_prod_principal ⟨(mnf_normal b).1.sublist sub, fun y hy => (mnf_normal b).2 y (sub.subset hy)⟩

theorem mnfHead_lt {b : TSOrd} (hb : IsAddPrincipal b) (h : 1 < (mnfFactors b).length) :
    mnfHead b < b := by
  have sub := List.tail_sublist (mnfFactors b)
  have ht : InMNF (mnfFactors b).tail :=
    ⟨(mnf_normal b).1.sublist sub, fun y hy => (mnf_normal b).2 y (sub.subset hy)⟩
  have tne : (mnfFactors b).tail ≠ [] := by
    intro e
    have k := congrArg List.length e
    rw [List.length_tail] at k
    simp at k
    omega
  have t1 : 1 < mnfTail b := by
    have p := mnf_prod_principal ht
    have n1 : mnfTail b ≠ 1 := by
      intro e
      exact tne (mnf_unique ht ⟨List.Pairwise.nil, by simp⟩ (by rw [List.prod_nil]; exact e))
    exact lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr p.2) n1.symm
  have h0 : 0 < mnfHead b := by
    rcases eq_or_lt_of_le (zero_le (a := mnfHead b)) with e | e
    · have k := mnf_split hb
      rw [← e, zero_mul] at k
      exact absurd k.symm hb.2
    · exact e
  have k := mul_lt_mul_of_pos_left t1 h0
  rw [mul_one, mnf_split hb] at k
  exact k

/-! ### Membership in `λ-TS` -/

theorem lamTS_last_principal {l : TSOrd} {p : List TSOrd} {b : TSOrd} (h : IsLamTS l (p ++ [b])) :
    IsAddPrincipal b := by
  obtain ⟨_, b0, pb, h⟩ := h
  rcases h with ⟨e, _, _⟩ | ⟨r, a, e, _⟩
  · have k : p ++ [b] = [] ++ [b0] := e
    rw [(List.append_singleton_inj.mp k).2]; exact pb
  · have k : p ++ [b] = (r ++ [a]) ++ [b0] := by rw [e]; simp
    rw [(List.append_singleton_inj.mp k).2]; exact pb

theorem segmentMu_interior {l x : TSOrd} {m : ℕ} (L : l = 0 ∨ Order.IsSuccLimit l)
    (h : max (upsilon (l + m)) 1 < x) (u : x < infOp (max (upsilon (l + m)) 1)) :
    segmentMu x = muBase (max (upsilon (l + m)) 1) x := by
  rw [← upsilon_add_one] at u
  have d := (le_max_left _ _).trans_lt h
  have n : ¬ ∃ i, x = upsilon (i + 1) := by
    rintro ⟨i, rfl⟩
    have b := upsilon_strictMono.lt_iff_lt.mp u
    have k : i < l + m := lt_of_not_ge (fun e => b.not_ge (add_le_add_left e 1))
    exact (upsilon_strictMono.lt_iff_lt.mp d).not_ge (Order.succ_le_of_lt k)
  rw [segmentMu, dif_neg n, upsilonSeg_unique L d.le u]

private theorem epsP (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

/-- A nonempty reference sequence of `λ-RS` is itself in `λ-TS`. -/
theorem lamRS_to_TS {l : TSOrd} {p : List TSOrd} (h : IsLamRS l p) (hp : p ≠ []) :
    IsLamTS l p := by
  obtain ⟨L, m, c, rfl, hc⟩ := h
  rcases hc with rfl | ⟨a, R⟩
  · rw [List.append_nil] at hp ⊢
    cases m with
    | zero => simp [segPrefix] at hp
    | succ k =>
      have e := upsilon_succ_eps (l + ↑k)
      cases k with
      | zero =>
        refine ⟨L, _, epsP e, .inl ⟨by simp [segPrefix], ?_, ?_⟩⟩
        · simpa using (upsilon_lt_add_one (upsilon_zero_or_eps l)).le
        · simp
      | succ j =>
        refine ⟨L, _, epsP e, .inr ⟨segPrefix l j, upsilon (l + ↑j + 1),
          by simp [segPrefix], ⟨L, j+1, [], by simp [segPrefix], .inl rfl⟩, one_lt_of_eps e, ?_⟩⟩
        rw [segmentMu_endpoint]
        simp only [Nat.cast_succ, ← add_assoc]
        exact le_rfl
  · have top : infOp (max (upsilon (l + ↑m)) 1) = upsilon (l + ↑m + 1) :=
      (upsilon_add_one _).symm
    cases R with
    | first d e u =>
      rw [top] at u
      cases m with
      | zero =>
        simp only [Nat.cast_zero, add_zero] at d u
        exact ⟨L, _, epsP e, .inl ⟨by simp [segPrefix], (le_max_left _ _).trans d.le, u.le⟩⟩
      | succ k =>
        refine ⟨L, _, epsP e, .inr ⟨segPrefix l k, upsilon (l + ↑k + 1),
          by simp [segPrefix], ⟨L, k+1, [], by simp [segPrefix], .inl rfl⟩, one_lt_of_eps e, ?_⟩⟩
        rw [segmentMu_endpoint]
        simp only [Nat.cast_succ, ← add_assoc] at u
        exact u.le
    | @step s a' b' R' ab e u mu =>
      obtain ⟨s0, hs0⟩ := List.getLast?_eq_some_iff.mp R'.facts.1
      obtain ⟨_, ta, _, au, _⟩ := R'.facts
      refine ⟨L, _, epsP e, .inr ⟨segPrefix l m ++ s0, a', by rw [hs0]; simp,
        ⟨L, m, s, by rw [hs0]; simp, .inr ⟨a', R'⟩⟩, one_lt_of_eps e, ?_⟩⟩
      rw [segmentMu_interior L ta au]
      exact mu

/-- **Case 2 stays in `λ-TS`**: dropping the last entry of a `λ-TS` sequence of length `≥ 2`. -/
theorem lamTS_dropLast {l : TSOrd} {p : List TSOrd} {b : TSOrd} (h : IsLamTS l (p ++ [b]))
    (hp : p ≠ []) : IsLamTS l p := by
  obtain ⟨_, b0, _, h⟩ := h
  rcases h with ⟨e, _, _⟩ | ⟨r, a, e, R, _, _⟩
  · have k : p ++ [b] = [] ++ [b0] := e
    exact absurd (List.append_singleton_inj.mp k).1 hp
  · have k : p ++ [b] = (r ++ [a]) ++ [b0] := by rw [e]; simp
    rw [(List.append_singleton_inj.mp k).1]
    exact lamRS_to_TS R (by simp)

/-! ### The discharged obligations -/

/-- Case 2: the call `o(α)` stays in `λ-TS`, is lex-below, and the multiplier is principal. -/
theorem step_case2 {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c2 : EvalC2 p b) :
    evalStep (p ++ [b]) = (some p, b) ∧ IsLamTS l p ∧ SeqLexLT p (p ++ [b]) ∧ IsAddPrincipal b := by
  refine ⟨by rw [evalStep_snoc, evalPlan, if_pos c2], lamTS_dropLast hs c2.1,
    SeqLexLT.of_prefix p (by simp), lamTS_last_principal hs⟩

/-- Case 3: the call `o(h_{β₂}(α⌢β₁))` is lex-below `α⌢β`, and `β'` is principal. -/
theorem step_case3 {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c2 : ¬ EvalC2 p b) (c3 : EvalC3 p b) :
    evalStep (p ++ [b]) = (some (hOp (evalSecond b) p (mnfHead b)), mnfTail b) ∧
    SeqLexLT (hOp (evalSecond b) p (mnfHead b)) (p ++ [b]) ∧ IsAddPrincipal (mnfTail b) := by
  refine ⟨by rw [evalStep_snoc, evalPlan, if_neg c2, if_pos c3], ?_, mnfTail_principal b⟩
  obtain ⟨w, hw⟩ := hOp_shape (evalSecond b) p (mnfHead b)
  rw [hw]
  exact SeqLexLT.mid p (mnfHead_lt (lamTS_last_principal hs) c3.2.2.1) w []

/-- Case 4: the multiplier is `β` itself. -/
theorem step_case4 {l : TSOrd} {p : List TSOrd} {b : TSOrd} (hs : IsLamTS l (p ++ [b]))
    (c2 : ¬ EvalC2 p b) (c3 : ¬ EvalC3 p b) :
    evalStep (p ++ [b]) = (evalFourth p b, b) ∧ IsAddPrincipal b :=
  ⟨by rw [evalStep_snoc, evalPlan, if_neg c2, if_neg c3], lamTS_last_principal hs⟩

#print axioms evalStep_snoc
#print axioms snoc_of_ne
#print axioms evalO_of_go
#print axioms evalO_of_stop
#print axioms thm_3_36_of_steps
#print axioms mts_head
#print axioms skAt_head
#print axioms hOp_shape
#print axioms mnfTail_principal
#print axioms mnfHead_lt
#print axioms lamTS_last_principal
#print axioms segmentMu_interior
#print axioms lamRS_to_TS
#print axioms lamTS_dropLast
#print axioms step_case2
#print axioms step_case3
#print axioms step_case4
end LogicUnity.CrossRepo.Wilken2021
