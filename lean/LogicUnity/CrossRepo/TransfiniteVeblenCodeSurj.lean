import LogicUnity.CrossRepo.TransfiniteVeblenCode

/-! # The transfinite Veblen notation is onto its bound

`TransfiniteVeblenCode` gives a computable notation (`Code`, `Good`, `less`) with unique
normal forms. Here:

* `exists_nf`, the normal-form theorem for `V f K x` over any normal `f` with `0 < f 0`:
  a value `α` of `f` that is not a common fixed point of `f` and of all diagonals below `π`
  is `V f K x` with positions below `π`, coefficients in `(0, α)` and `x < α`;
* `LV`, the least positive ordinal fixed by every diagonal `Diag q (ω^·)` with `q` below
  it (`LV_isLeast`); it is an epsilon number (`LV_eps`). This is the standard definition of
  the large Veblen ordinal (position `q` here is Schütte's `1+q`);
* every normal form evaluates below `LV` (`eval_lt_LV`) and every ordinal below `LV` is the
  value of a normal form (`surj`), so `eval` is an order isomorphism from the normal forms,
  ordered by the executable `less`, onto `LV` (`orderIso`, `orderIso_less`).

The identification of `LV` with the repository's `longMinimum 1` is in
`TransfiniteVeblenCodeBridge`. -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj

open Ordinal Order LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
  LogicUnity.CrossRepo.TransfiniteVeblenCode
open scoped Ordinal

section sem
variable {f : O → O}

/-- The normal-form theorem. -/
theorem exists_nf : ∀ (π : O) {f : O → O}, IsNormal f → 0 < f 0 → ∀ α ∈ Set.range f,
    ¬ FixAll π f α → ∃ (K : List Entry) (x : O), Dec K ∧ (∀ e ∈ K, e.1 < π) ∧
      (∀ e ∈ K, 0 < e.2 ∧ e.2 < α) ∧ x < α ∧ V f K x = α := by
  intro π
  induction π using WellFoundedLT.induction with
  | _ π ih =>
  intro f hn hp α hα hnf
  obtain ⟨x0, hx0⟩ := hα
  have αpos : 0 < α := hx0 ▸ hp.trans_le (hn.monotone zero_le)
  by_cases hf : f α = α
  · have ex : ∃ q, q < π ∧ Diag q f α ≠ α := by
      by_contra c
      push Not at c
      exact hnf ⟨hf, c⟩
    set S := {q | q < π ∧ Diag q f α ≠ α}
    have hq : sInf S ∈ S := csInf_mem ex
    set q := sInf S
    have below : ∀ q' < q, Diag q' f α = α := by
      intro q' hq'
      by_contra c
      exact (csInf_le' (show q' ∈ S from ⟨hq'.trans hq.1, c⟩)).not_gt hq'
    have fx : FixAll q f α := ⟨hf, below⟩
    have mem1 : α ∈ Set.range (Sec q f 1) := by
      refine (mem_range_sec q hn hp one_ne_zero).2 fun b hb => ?_
      rw [Order.lt_one_iff.1 hb, sec_zero_coef]
      exact fx
    set T := {a | α ∉ Set.range (Sec q f a)}
    have hαT : α ∈ T := fun h => hq.2 ((diag_eq_self_iff q hn hp αpos).2 h)
    have ha0 : sInf T ∈ T := csInf_mem ⟨α, hαT⟩
    set a0 := sInf T
    have a0le : a0 ≤ α := csInf_le' hαT
    have belowT : ∀ b < a0, α ∈ Set.range (Sec q f b) := by
      intro b hb
      by_contra c
      exact (csInf_le' c).not_gt hb
    rcases zero_or_succ_or_isSuccLimit a0 with h0 | ⟨a, ha⟩ | hlim
    · exfalso
      apply ha0
      rw [h0, sec_zero_coef]
      exact ⟨x0, hx0⟩
    · rw [Order.succ_eq_add_one] at ha
      have aa0 : a < a0 := ha ▸ lt_add_one a
      have a_ne : a ≠ 0 := by
        rintro rfl
        rw [zero_add] at ha
        exact ha0 (ha ▸ mem1)
      have aα : a < α := aa0.trans_le a0le
      have memg : α ∈ Set.range (Sec q f a) := belowT a aa0
      have nfx : ¬ FixAll q (Sec q f a) α := by
        intro fa
        apply ha0
        rw [← ha]
        refine (mem_range_sec q hn hp (by simp)).2 fun b hb => ?_
        rcases (Order.lt_add_one_iff.1 hb).lt_or_eq with lt | rfl
        · exact sec_fix q hn hp lt memg
        · exact fa
      obtain ⟨K, x, dK, pK, cK, xα, hv⟩ := ih q hq.1 (sec_normal q hn hp a) (sec_pos q hn hp a) α memg nfx
      refine ⟨(q, a) :: K, x, ?_, ?_, ?_, xα, by rw [V_cons]; exact hv⟩
      · exact List.pairwise_cons.2 ⟨fun t ht => pK t ht, dK⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hq.1
        · exact (pK t ht).trans hq.1
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨pos_iff_ne_zero.2 a_ne, aα⟩
        · exact cK t ht
    · exfalso
      apply ha0
      refine (mem_range_sec q hn hp hlim.ne_bot).2 fun b hb => ?_
      exact sec_fix q hn hp (lt_add_one b) (belowT (b+1) (hlim.add_one_lt hb))
  · refine ⟨[], x0, List.Pairwise.nil, by simp, by simp, ?_, hx0⟩
    refine lt_of_le_of_ne (hx0 ▸ hn.strictMono.le_apply) ?_
    rintro rfl
    exact hf hx0

end sem

/-! ### The bound -/

/-- Positive ordinals fixed by every diagonal of `ω^·` below themselves. -/
def LVset : Set O := {a | 0 < a ∧ ∀ q < a, Diag q F a = a}

/-- Closed points exist above every ordinal. -/
theorem exists_closed (t : O) : ∃ a, t < a ∧ a ∈ LVset := by
  let step : O → O := fun u => ⨆ q : Set.Iio (u+1), ⨆ s : Set.Iio (u+1), Diag q.1 F s.1
  let u : ℕ → O := fun n => Nat.rec (t+1) (fun _ v => max (v+1) (step v)) n
  have us (n : ℕ) : u (n+1) = max (u n + 1) (step (u n)) := rfl
  have umono : StrictMono u := strictMono_nat_of_lt_succ fun n => by
    rw [us]; exact (lt_add_one _).trans_le (le_max_left _ _)
  set a := ⨆ n, u n
  have ua (n : ℕ) : u n ≤ a := Ordinal.le_iSup u n
  have lt_a {b : O} (hb : b < a) : ∃ n, b < u n := (Ordinal.lt_iSup_iff).1 hb
  have ta : t < a := (lt_add_one t).trans_le (ua 0)
  have alim : IsSuccLimit a := by
    refine ⟨not_isMin_iff.2 ⟨t, ta⟩, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := lt_a hb.lt
    have := (Order.succ_le_of_lt hn).trans_lt (umono (Nat.lt_succ_self n))
    exact hb.2 (Order.lt_succ b) (this.trans_le (ua (n+1)))
  refine ⟨a, ta, (zero_le.trans_lt ta), fun q hq => ?_⟩
  have dn := diag_normal q F_normal F_pos
  apply le_antisymm _ dn.strictMono.le_apply
  rw [dn.le_iff_forall_le alim]
  intro s hs
  obtain ⟨n, hn⟩ := lt_a hq
  obtain ⟨m, hm⟩ := lt_a hs
  let k := max n m
  have qk : q < u k + 1 := (hn.trans_le (umono.monotone (le_max_left n m))).trans (lt_add_one _)
  have sk : s < u k + 1 := (hm.trans_le (umono.monotone (le_max_right n m))).trans (lt_add_one _)
  have h1 : Diag q F s ≤ ⨆ s : Set.Iio (u k + 1), Diag q F s.1 :=
    Ordinal.le_iSup (fun s : Set.Iio (u k + 1) => Diag q F s.1) ⟨s, sk⟩
  have h2 : (⨆ s : Set.Iio (u k + 1), Diag q F s.1) ≤ step (u k) :=
    Ordinal.le_iSup (fun q : Set.Iio (u k + 1) => ⨆ s : Set.Iio (u k + 1), Diag q.1 F s.1) ⟨q, qk⟩
  exact (h1.trans h2).trans ((le_max_right _ _).trans ((us k).symm.trans_le (ua (k+1))))

/-- The large Veblen ordinal: the least positive ordinal fixed by every diagonal below it. -/
noncomputable def LV : O := sInf LVset

theorem LV_mem : LV ∈ LVset := csInf_mem (let ⟨a, _, h⟩ := exists_closed 0; ⟨a, h⟩)

theorem LV_isLeast : IsLeast LVset LV := ⟨LV_mem, fun _ h => csInf_le' h⟩

theorem LV_pos : 0 < LV := LV_mem.1

theorem LV_fixAll : FixAll LV F LV := by
  refine ⟨?_, LV_mem.2⟩
  have h := LV_mem.2 0 LV_pos
  exact base_fix_of_sec 0 F_normal F_pos LV_pos ((diag_eq_self_iff 0 F_normal F_pos LV_pos).1 h)

theorem LV_eps : (ω : O) ^ LV = LV := LV_fixAll.1

/-- Every normal form lies below `LV`. -/
theorem eval_lt_LV : ∀ (t : Code), t.Good → eval t < LV
  | .zero, _ => by rw [eval_zero]; exact LV_pos
  | .atom K x, h => by
    obtain ⟨gK, gx, -, -, dK, -, -⟩ := good_atom.1 h
    have ih1 : ∀ e ∈ K, eval e.1 < LV := fun e he => by
      have := sz_mem_fst he
      exact eval_lt_LV e.1 (gK e he).1
    have ih2 : ∀ e ∈ K, eval e.2 < LV := fun e he => by
      have := sz_mem_snd he
      exact eval_lt_LV e.2 (gK e he).2
    have fix := absorb (K.map ev) F_normal F_pos dK
      (fun t ht => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht; exact ih1 e he)
      (fun t ht => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht; exact ih2 e he) LV_fixAll
    rw [eval_atom]
    exact ((V_normal F_normal F_pos _).strictMono (eval_lt_LV x gx)).trans_eq fix
  | .node e n r, h => by
    obtain ⟨ge, gr, -, -, -⟩ := good_node.1 h
    have closed : IsPrincipal (· + ·) LV := LV_eps ▸ isPrincipal_add_omega0_opow LV
    have pe : (ω : O) ^ eval e < LV := by
      rw [← LV_eps]
      exact (isNormal_opow one_lt_omega0).strictMono (eval_lt_LV e ge)
    have mul : ∀ k : ℕ, (ω : O) ^ eval e * k < LV := by
      intro k
      induction k with
      | zero => simpa using LV_pos
      | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact closed ih pe
    rw [eval_node]
    exact closed (mul n) (eval_lt_LV r gr)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem codes_of_entries : ∀ (K : List Entry), (∀ t ∈ K, (∃ c : Code, c.Good ∧ eval c = t.1) ∧
    ∃ c : Code, c.Good ∧ c ≠ .zero ∧ eval c = t.2) →
    ∃ L : List (Code × Code), (∀ e ∈ L, e.1.Good ∧ e.2.Good) ∧ (∀ e ∈ L, e.2 ≠ .zero) ∧
      L.map ev = K
  | [], _ => ⟨[], by simp, by simp, rfl⟩
  | t :: K, h => by
    obtain ⟨⟨c1, g1, e1⟩, c2, g2, n2, e2⟩ := h t (by simp)
    obtain ⟨L, gL, nL, eL⟩ := codes_of_entries K (fun s hs => h s (by simp [hs]))
    refine ⟨(c1, c2) :: L, fun d hd => ?_, fun d hd => ?_, by simp [ev, e1, e2, eL]⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨g1, g2⟩
      · exact gL d hd
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact n2
      · exact nL d hd

/-- **Surjectivity onto `LV`.** Every ordinal below `LV` is the value of a normal form. -/
theorem surj : ∀ α : O, α < LV → ∃ c : Code, c.Good ∧ eval c = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    by_cases h0 : α = 0
    · exact ⟨.zero, good_zero, by rw [eval_zero, h0]⟩
    by_cases heps : ω ^ α = α
    · -- an ε-number: an atom
      have αpos : 0 < α := pos_iff_ne_zero.2 h0
      have notfix : ¬ FixAll α F α := by
        intro fa
        exact (csInf_le' (show α ∈ LVset from ⟨αpos, fa.2⟩)).not_gt hα
      obtain ⟨K, x, dK, pK, cK, xα, hv⟩ := exists_nf α F_normal F_pos α ⟨α, heps⟩ notfix
      have Kne : K ≠ [] := by
        rintro rfl
        have : x = α := F_normal.strictMono.injective (hv.trans heps.symm)
        exact xα.ne this
      obtain ⟨L, gL, nL, eL⟩ := codes_of_entries K (fun t ht => by
        obtain ⟨c1, g1, e1⟩ := ih t.1 (pK t ht) ((pK t ht).trans hα)
        obtain ⟨c2, g2, e2⟩ := ih t.2 (cK t ht).2 ((cK t ht).2.trans hα)
        refine ⟨⟨c1, g1, e1⟩, c2, g2, ?_, e2⟩
        rintro rfl
        rw [eval_zero] at e2
        exact (cK t ht).1.ne e2)
      obtain ⟨cx, gx, ex⟩ := ih x xα (xα.trans hα)
      have val : eval (.atom L cx) = α := by rw [eval_atom, eL, ex, hv]
      refine ⟨.atom L cx, good_atom.2 ⟨gL, gx, ?_, nL, eL ▸ dK, ?_, ?_⟩, val⟩
      · rintro rfl
        exact Kne (by simpa using eL.symm)
      · intro e he
        rw [val]
        exact (cK (ev e) (eL ▸ List.mem_map_of_mem he)).2
      · rw [val, ex]; exact xα
    · -- Cantor normal form: `α = ω^e·n + r`, `e < α`
      set e := log ω α
      have hpos := div_opow_log_pos ω h0
      obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt α one_lt_omega0)
      have hr : α % ω ^ e < ω ^ e := mod_lt α (opow_pos e omega0_pos).ne'
      have hdec : ω ^ e * n + α % ω ^ e = α := by rw [← hn]; exact div_add_mod α (ω ^ e)
      have he : e < α := by
        refine lt_of_le_of_ne (log_le_self ω α) fun h => heps ?_
        apply le_antisymm
        · have := opow_log_le_self ω h0; change ω ^ e ≤ α at this; rwa [h] at this
        · exact right_le_opow α one_lt_omega0
      have hrα : α % ω ^ e < α := lt_of_lt_of_le hr (opow_log_le_self ω h0)
      obtain ⟨ce, ge, ve⟩ := ih _ he (he.trans hα)
      obtain ⟨cr, gr, vr⟩ := ih _ hrα (hrα.trans hα)
      have npos : 0 < n := by rw [hn] at hpos; exact_mod_cast hpos
      refine ⟨.node ce n cr, good_node.2 ⟨ge, gr, npos, by rw [vr, ve]; exact hr, ?_⟩,
        by rw [eval_node, ve, vr, hdec]⟩
      rintro ⟨hat, h1, hr0⟩
      have fix := (epsilon_iff_atom (pre_of_good ge)).2 hat
      subst h1 hr0
      rw [ve] at fix
      rw [eval_zero] at vr
      have : α = e := by rw [← hdec, ← vr, Nat.cast_one, mul_one, add_zero, fix]
      exact he.ne this.symm

/-- The values of the normal forms are exactly the ordinals below `LV`. -/
theorem range_iff (α : O) : α < LV ↔ ∃ c : Code, c.Good ∧ eval c = α :=
  ⟨surj α, fun ⟨c, hc, e⟩ => e ▸ eval_lt_LV c hc⟩

/-- Every ordinal below `LV` has exactly one normal form. -/
theorem existsUnique {α : O} (hα : α < LV) : ∃! c : Code, c.Good ∧ eval c = α := by
  obtain ⟨c, hc, e⟩ := surj α hα
  exact ⟨c, ⟨hc, e⟩, fun d ⟨hd, e'⟩ => ((eq_spec hd hc).1 (e'.trans e.symm))⟩

/-- `eval` is an order isomorphism from the normal forms, ordered by the executable `less`,
onto the ordinals below `LV`. -/
noncomputable def orderIso : {c : Code // c.Good} ≃ Set.Iio (LV : O) where
  toFun c := ⟨eval c.1, eval_lt_LV c.1 c.2⟩
  invFun α := ⟨(surj α.1 α.2).choose, (surj α.1 α.2).choose_spec.1⟩
  left_inv c := by
    apply Subtype.ext
    have h := (surj (eval c.1) (eval_lt_LV c.1 c.2)).choose_spec
    exact (eq_spec h.1 c.2).1 h.2
  right_inv α := by
    apply Subtype.ext
    exact (surj α.1 α.2).choose_spec.2

theorem orderIso_less {a b : {c : Code // c.Good}} :
    less a.1 b.1 = true ↔ orderIso a < orderIso b :=
  less_spec a.2 b.2

end LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj.exists_nf
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj.LV_isLeast
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj.eval_lt_LV
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj.surj
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj.existsUnique
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj.orderIso_less
