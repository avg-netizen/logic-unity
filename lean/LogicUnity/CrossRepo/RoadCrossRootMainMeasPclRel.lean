import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclDef

/-!
# The seven relations on names, and moving the closed letters

* `rel k p q t`: the relation with the code k: 0 x < y, 1 x + y = z, 2 x·y = z, 3 indecomposable for sums, 4 indecomposable for products, 5 closed letter,
  6 x^m = y. `tsx`: the test on names, `rel_tsx`: it is right.
* A map g on numbers gives a map `G g` of terms: the closed letter with the number r (0 for ω, r + 1 for the seed r) goes to the closed letter `g r`, and the
  exponents j stay. `Mono g R`: g is increasing below R.
* `tsx_G`: **such maps keep all seven relations, true and false**, on names that use only numbers below R, if ω is fixed as soon as a letter that is not closed occurs.
-/

namespace LogicUnity.CrossRepo.MainMeasPcl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt ren norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff begs mem_begs)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The relations and their tests -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- **The seven relations.** -/
def rel (k : ℕ) (p q t : (times r h).Iter I) : Prop :=
  if k = 0 then p < q else if k = 1 then Add r h p q t else if k = 2 then Mul r h p q t else if k = 3 then IndA r h p
    else if k = 4 then IndM r h p else if k = 5 then IndA r h p ∧ IndM r h p ∧ ClT r h p else PwT r h p q t

/-- Three names as a sequence. -/
def tri (A B C : Tx I) (i : ℕ) : Tx I := if i = 0 then A else if i = 1 then B else C

/-- The test for the closed letters. -/
def ts5 (A : Tx I) : Prop := ∃ t ∈ A.flatten, eqx A [[t]] = true ∧ (nf t).2 = []

/-- The test for the powers. -/
def ts6 (A B C : Tx I) : Prop := ∃ t ∈ A.flatten, ∃ u ∈ B.flatten, ∃ w ∈ C.flatten, eqx A [[t]] = true ∧ eqx B [[u]] = true ∧ eqx C [[w]] = true ∧
  nf u = fn (nf u).2.length ∧ nf w = mj (nf u).2.length (nf t)

/-- **The test on names.** -/
def tsx (k : ℕ) (A B C : Tx I) : Prop := if k < 5 then tst (tri A B C) (k, 0, 1, 2) else if k = 5 then ts5 A else ts6 A B C

instance (A : Tx I) : Decidable (ts5 A) := by unfold ts5; infer_instance
instance (A B C : Tx I) : Decidable (ts6 A B C) := by unfold ts6; infer_instance
instance (k : ℕ) (A B C : Tx I) : Decidable (tsx k A B C) := by unfold tsx; infer_instance

theorem two_not (t : Nm I) : ptx r h ([[], []] : Tx I) ≠ ptx r h [[t]] := fun e => by
  have := (indA_iff r h _).mp (e ▸ indA_one r h [t] : IndA r h (ptx r h ([[], []] : Tx I)))
  obtain ⟨L, hL, e⟩ := (isA_iff r h _).mp this
  have hL : L = [] := by simpa using hL
  subst hL
  have := nf_inj r h (A := [[], []]) (B := [[]]) (nx_nf (I := I) [[], []]) (Nf.one rfl) e
  simp at this

/-- A letter is given by one of the terms of its name. -/
theorem let_mem {A : Tx I} (H : IndA r h (ptx r h A) ∧ IndM r h (ptx r h A)) : ∃ t ∈ A.flatten, ptx r h A = ptx r h [[t]] := by
  obtain ⟨t0, -, e0⟩ := (letter_iff r h _).mp H
  rcases (isM_iff r h A).mp ((indM_iff r h A).mp H.2) with e | ⟨L, hL, t, ht, e⟩
  · exact absurd (e.symm.trans e0) (two_not r h t0)
  · exact ⟨t, List.mem_flatten.mpr ⟨L, hL, ht⟩, e⟩

theorem rel_tsx (k : ℕ) (A B C : Tx I) : rel r h k (ptx r h A) (ptx r h B) (ptx r h C) ↔ tsx k A B C := by
  unfold tsx
  split_ifs with k5 e5
  · have := yt_tst r h (n := 3) (N := tri A B C) (x := fun i => ptx r h (tri A B C i)) (fun _ => rfl) (c := (k, 0, 1, 2)) ⟨by norm_num, by norm_num, by norm_num⟩ k5
    rw [← this]
    unfold rel yt
    simp only [show k ≠ 5 from by omega, if_false, tri]
    norm_num
  · subst e5
    change IndA r h _ ∧ IndM r h _ ∧ ClT r h _ ↔ _
    constructor
    · rintro ⟨a, m, c⟩
      obtain ⟨t, ht, e⟩ := let_mem r h ⟨a, m⟩
      rw [e, ptx_nf, let_cl r h (nf_idem t)] at c
      exact ⟨t, ht, (eqx_iff r h _ _).mpr e, c⟩
    · rintro ⟨t, -, e, c⟩
      rw [(eqx_iff r h _ _).mp e]
      exact ⟨indA_one r h _, indM_let r h t, by rw [ptx_nf, let_cl r h (nf_idem t)]; exact c⟩
  · have : rel r h k (ptx r h A) (ptx r h B) (ptx r h C) ↔ PwT r h (ptx r h A) (ptx r h B) (ptx r h C) := by
      unfold rel
      simp only [show k ≠ 0 from by omega, show k ≠ 1 from by omega, show k ≠ 2 from by omega, show k ≠ 3 from by omega, show k ≠ 4 from by omega, e5, if_false]
    rw [this]
    constructor
    · intro H
      have H' := H
      obtain ⟨x, j, e1, e2, e3⟩ := H
      have li (t : Nm I) := (⟨indA_one r h [t], indM_let r h t⟩ : IndA r h (ptx r h [[t]]) ∧ IndM r h (ptx r h [[t]]))
      obtain ⟨t, ht, a1⟩ := let_mem r h (e1 ▸ li x)
      obtain ⟨u, hu, a2⟩ := let_mem r h (e2 ▸ li _)
      obtain ⟨w, hw, a3⟩ := let_mem r h (e3 ▸ li _)
      rw [a1, a2, a3, ptx_nf r h t, ptx_nf r h u, ptx_nf r h w, let_pw r h (nf_idem t) (nf_idem u) (nf_idem w)] at H'
      obtain ⟨i, b1, b2⟩ := H'
      have l : (nf u).2.length = i := by rw [b1, fn_len]
      exact ⟨t, ht, u, hu, w, hw, (eqx_iff r h _ _).mpr a1, (eqx_iff r h _ _).mpr a2, (eqx_iff r h _ _).mpr a3, by rw [l]; exact b1, by rw [l]; exact b2⟩
    · rintro ⟨t, -, u, -, w, -, a1, a2, a3, b1, b2⟩
      rw [(eqx_iff r h _ _).mp a1, (eqx_iff r h _ _).mp a2, (eqx_iff r h _ _).mp a3, ptx_nf r h t, ptx_nf r h u, ptx_nf r h w,
        let_pw r h (nf_idem t) (nf_idem u) (nf_idem w)]
      exact ⟨_, b1, b2⟩

end

/-! ### Maps that keep the order of the terms -/

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

omit [LinearOrder I] in
theorem as_sub' (N : Tx I) (l : List (Nm I)) (H : N.flatten ⊆ l) : ∃ W : Wd, MainMeasPrd.sub (fun k => l.getD k (none, [])) W = N ∧ ∀ L ∈ W, ∀ i ∈ L, i < l.length := by
  classical
  refine ⟨N.map (List.map fun t => l.idxOf t), ?_, ?_⟩
  · rw [MainMeasPrd.sub, List.map_map]
    refine (List.map_congr_left fun L hL => ?_).trans (List.map_id _)
    rw [Function.comp_apply, List.map_map]
    refine (List.map_congr_left fun t ht => ?_).trans (List.map_id _)
    have k := List.idxOf_lt_length_of_mem (H (List.mem_flatten.mpr ⟨L, hL, ht⟩))
    simp [List.getD, List.getElem?_eq_getElem k]
  · intro L hL i hi
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact List.idxOf_lt_length_of_mem (H (List.mem_flatten.mpr ⟨K, hK, ht⟩))

omit [LinearOrder I] [LinearOrder J] in
theorem gx_sub (G : Nm I → Nm J) (τ : ℕ → Nm I) (W : Wd) : gx G (MainMeasPrd.sub τ W) = MainMeasPrd.sub (fun i => G (τ i)) W := by
  simp [gx, MainMeasPrd.sub, Function.comp_def]

/-- The test of the first five facts is kept by every map of terms that keeps the order of the terms that occur. -/
theorem tst_on {G : Nm I → Nm J} {S : Nm I → Prop} (H : ∀ t t', S t → S t' → (nlt (G t) (G t') = true ↔ nlt t t' = true)) {k : ℕ} {A B C : Tx I}
    (a : ∀ t ∈ A.flatten, S t) (b : ∀ t ∈ B.flatten, S t) (c : ∀ t ∈ C.flatten, S t) :
    tst (tri (gx G A) (gx G B) (gx G C)) (k, 0, 1, 2) ↔ tst (tri A B C) (k, 0, 1, 2) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = A.flatten ++ (B.flatten ++ C.flatten) := ⟨_, rfl⟩
  obtain ⟨WA, eA, lA⟩ := as_sub' A M (hM ▸ List.subset_append_left _ _)
  obtain ⟨WB, eB, lB⟩ := as_sub' B M (hM ▸ (List.subset_append_left _ _).trans (List.subset_append_right _ _))
  obtain ⟨WC, eC, lC⟩ := as_sub' C M (hM ▸ (List.subset_append_right _ _).trans (List.subset_append_right _ _))
  have sM (i : ℕ) (hi : i < M.length) : S (M.getD i (none, [])) := by
    have : M.getD i (none, []) ∈ M := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    generalize M.getD i (none, []) = t at this
    rw [hM] at this
    rcases List.mem_append.mp this with m | m
    · exact a _ m
    · rcases List.mem_append.mp m with m | m
      exacts [b _ m, c _ m]
  have key := tst_tr (τ := fun i => G (M.getD i (none, []))) (τ' := fun i => M.getD i (none, [])) (S := fun i => i < M.length)
    (fun i j hi hj => H _ _ (sM i hi) (sM j hj)) (w := fun i => if i = 0 then WA else if i = 1 then WB else WC) (c := (k, 0, 1, 2)) (by
      intro x _
      by_cases x0 : x = 0
      · simp only [x0, if_true]; exact lA
      · by_cases x1 : x = 1
        · simp only [x1, if_true]; exact lB
        · simp only [x0, x1, if_false]; exact lC)
  have e1 : tri A B C = fun x => MainMeasPrd.sub (fun i => M.getD i (none, [])) (if x = 0 then WA else if x = 1 then WB else WC) := by
    funext x; unfold tri; split_ifs
    exacts [eA.symm, eB.symm, eC.symm]
  have e2 : tri (gx G A) (gx G B) (gx G C) = fun x => MainMeasPrd.sub (fun i => G (M.getD i (none, []))) (if x = 0 then WA else if x = 1 then WB else WC) := by
    funext x; unfold tri; split_ifs
    · conv_lhs => rw [← eA]
      exact gx_sub _ _ _
    · conv_lhs => rw [← eB]
      exact gx_sub _ _ _
    · conv_lhs => rw [← eC]
      exact gx_sub _ _ _
  rw [e1, e2]; exact key

theorem eqx_on {G : Nm I → Nm J} {S : Nm I → Prop} (H : ∀ t t', S t → S t' → (nlt (G t) (G t') = true ↔ nlt t t' = true)) {A B : Tx I}
    (a : ∀ t ∈ A.flatten, S t) (b : ∀ t ∈ B.flatten, S t) : eqx (gx G A) (gx G B) = true ↔ eqx A B = true :=
  tst_on (k := 1) (A := []) H (fun t ht => absurd ht (by simp)) a b

end

/-! ### Moving the closed letters -/

section
variable {J : Type w} [LinearOrder J]

/-- The number of a closed letter: 0 for ω, r + 1 for the seed r. -/
def cr (o : Option ℕ) : ℕ := Option.casesOn (motive := fun _ => ℕ) o 0 Nat.succ

/-- The closed letter with the number r. -/
def op (r : ℕ) : Option ℕ := if r = 0 then none else some (r - 1)

theorem cr_op (r : ℕ) : cr (op r) = r := by
  cases r <;> rfl

theorem cr_inj {o o' : Option ℕ} (e : cr o = cr o') : o = o' := by
  rcases o with _ | i <;> rcases o' with _ | j
  · rfl
  · exact absurd e (Nat.succ_ne_zero j).symm
  · exact absurd e (Nat.succ_ne_zero i)
  · exact congrArg some (Nat.succ.inj e)

/-- The base of a term as an element of J with a least element in front. -/
def bs (t : Nm J) : WithBot J := t.1

/-- The map of terms given by a map of the closed letters. -/
def G (g : ℕ → WithBot J) (t : Nm ℕ) : Nm J := (g (cr t.1), t.2)

/-- g is increasing below R. -/
def Mono (g : ℕ → WithBot J) (R : ℕ) : Prop := ∀ a b, a < b → b < R → g a < g b

theorem Mono.iff {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) {a b : ℕ} (ha : a < R) (hb : b < R) : g a < g b ↔ a < b := by
  refine ⟨fun l => ?_, fun l => m a b l hb⟩
  by_contra c
  rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | rfl
  · exact lt_asymm l (m b a c ha)
  · exact lt_irrefl _ l

theorem Mono.inj {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) {a b : ℕ} (ha : a < R) (hb : b < R) : g a = g b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  rcases lt_trichotomy a b with c | c | c
  · exact absurd e (m a b c hb).ne
  · exact c
  · exact absurd e.symm (m b a c ha).ne

theorem nlt_lex (t t' : Nm J) : nlt t t' = true ↔ bs t < bs t' ∨ (bs t = bs t' ∧ val.{0} t.2 < val t'.2) := by
  rw [MainMeasExp.nlt_iff]
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t'
  · change _ ↔ (⊥ : WithBot J) < ⊥ ∨ ((⊥ : WithBot J) = ⊥ ∧ _)
    simp
  · change True ↔ (⊥ : WithBot J) < (j : WithBot J) ∨ _
    exact iff_of_true trivial (.inl (WithBot.bot_lt_coe j))
  · change False ↔ (i : WithBot J) < ⊥ ∨ ((i : WithBot J) = ⊥ ∧ _)
    simp
  · change _ ↔ (i : WithBot J) < (j : WithBot J) ∨ ((i : WithBot J) = (j : WithBot J) ∧ _)
    rw [WithBot.coe_lt_coe, WithBot.coe_inj]

theorem cr_lt (t t' : Nm ℕ) : bs t < bs t' ↔ cr t.1 < cr t'.1 := by
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t'
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_true (WithBot.bot_lt_coe j) (Nat.succ_pos j)
  · exact iff_of_false (by change ¬ (i : WithBot ℕ) < ⊥; simp) (Nat.not_lt_zero _)
  · exact WithBot.coe_lt_coe.trans Nat.succ_lt_succ_iff.symm

theorem G_nlt {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) {t t' : Nm ℕ} (ht : cr t.1 < R) (ht' : cr t'.1 < R) :
    nlt (G g t) (G g t') = true ↔ nlt t t' = true := by
  have e : bs t = bs t' ↔ cr t.1 = cr t'.1 := ⟨fun e => congrArg cr e, cr_inj⟩
  rw [nlt_lex, nlt_lex, cr_lt, e]
  exact or_congr (m.iff ht ht') (and_congr (m.inj ht ht') Iff.rfl)

/-- The terms of the name use only numbers below R, and ω is fixed if there is a term that is not closed. -/
def Us (g : ℕ → WithBot J) (R : ℕ) (A : Tx ℕ) : Prop := ∀ t ∈ A.flatten, cr t.1 < R ∧ (t.2 ≠ [] → g 0 = ⊥)

theorem gx_fl {I : Type v} {J : Type w} (F : Nm I → Nm J) (A : Tx I) : (gx F A).flatten = A.flatten.map F := by rw [gx, List.map_flatten]

theorem ts5_G {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) {A : Tx ℕ} (a : Us g R A) : ts5 (gx (G g) A) ↔ ts5 A := by
  unfold ts5
  rw [gx_fl]
  have H (t : Nm ℕ) (ht : t ∈ A.flatten) : eqx (gx (G g) A) [[G g t]] = true ↔ eqx A [[t]] = true :=
    eqx_on (S := fun t => cr t.1 < R) (B := [[t]]) (fun t t' x y => G_nlt m x y) (fun t ht => (a t ht).1) (fun x hx => by
      have : x = t := by simpa using hx
      rw [this]; exact (a t ht).1)
  constructor
  · rintro ⟨_, hx, e, c⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact ⟨t, ht, (H t ht).mp e, c⟩
  · rintro ⟨t, ht, e, c⟩
    exact ⟨_, List.mem_map_of_mem ht, (H t ht).mpr e, c⟩

theorem pow_G {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) {t u w : Nm ℕ} (ht : cr t.1 < R) (hu : cr u.1 < R) (hw : cr w.1 < R) (hg : w.2 ≠ [] → g 0 = ⊥) (L : ℕ) :
    (nf (G g u) = fn L ∧ nf (G g w) = mj L (nf (G g t))) ↔ (nf u = fn L ∧ nf w = mj L (nf t)) := by
  have p1 {K : Type w} (u : Nm K) : nf u = fn L ↔ u.1 = none ∧ norm u.2 = List.replicate L 0 := Prod.ext_iff
  have p1' (u : Nm ℕ) : nf u = fn L ↔ u.1 = none ∧ norm u.2 = List.replicate L 0 := Prod.ext_iff
  have p2 (w t : Nm J) : nf w = mj L (nf t) ↔ w.1 = t.1 ∧ norm w.2 = norm (norm t.2 ++ [L]) := Prod.ext_iff
  have p2' (w t : Nm ℕ) : nf w = mj L (nf t) ↔ w.1 = t.1 ∧ norm w.2 = norm (norm t.2 ++ [L]) := Prod.ext_iff
  rw [p1, p1', p2, p2']
  have e1 : (G g w).1 = (G g t).1 ↔ w.1 = t.1 := (m.inj hw ht).trans ⟨cr_inj, fun e => by rw [e]⟩
  rw [e1]
  have ne : norm w.2 = norm (norm t.2 ++ [L]) → g 0 = ⊥ := fun e => hg fun c => by
    obtain ⟨l0, l1, -, e'⟩ := MainMeasClos.norm_snoc L (norm t.2) (norm_of_dec (norm_dec _))
    rw [e', c] at e
    have e : ([] : List ℕ) = l0 ++ [L] := e
    simp at e
  have z (e : g 0 = ⊥) : (G g u).1 = none ↔ u.1 = none := by
    change g (cr u.1) = ⊥ ↔ _
    rw [← e, m.inj hu (by omega)]
    exact ⟨fun e => cr_inj (o' := none) e, fun e => by rw [e]; rfl⟩
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨(z (ne d)).mp a, b⟩, c, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨(z (ne d)).mpr a, b⟩, c, d⟩

theorem ts6_G {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) {A B C : Tx ℕ} (a : Us g R A) (b : Us g R B) (c : Us g R C) :
    ts6 (gx (G g) A) (gx (G g) B) (gx (G g) C) ↔ ts6 A B C := by
  unfold ts6
  rw [gx_fl, gx_fl, gx_fl]
  have H {A : Tx ℕ} (a : Us g R A) (t : Nm ℕ) (ht : t ∈ A.flatten) : eqx (gx (G g) A) [[G g t]] = true ↔ eqx A [[t]] = true :=
    eqx_on (S := fun t => cr t.1 < R) (B := [[t]]) (fun t t' x y => G_nlt m x y) (fun t ht => (a t ht).1) (fun x hx => by
      have : x = t := by simpa using hx
      rw [this]; exact (a t ht).1)
  constructor
  · rintro ⟨_, ht', _, hu', _, hw', e1, e2, e3, e4⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    exact ⟨t, ht, u, hu, w, hw, (H a t ht).mp e1, (H b u hu).mp e2, (H c w hw).mp e3, (pow_G m (a t ht).1 (b u hu).1 (c w hw).1 (c w hw).2 _).mp e4⟩
  · rintro ⟨t, ht, u, hu, w, hw, e1, e2, e3, e4⟩
    exact ⟨_, List.mem_map_of_mem ht, _, List.mem_map_of_mem hu, _, List.mem_map_of_mem hw, (H a t ht).mpr e1, (H b u hu).mpr e2, (H c w hw).mpr e3,
      (pow_G m (a t ht).1 (b u hu).1 (c w hw).1 (c w hw).2 _).mpr e4⟩

/-- **Moving the closed letters keeps all seven relations**, true and false. -/
theorem tsx_G {g : ℕ → WithBot J} {R : ℕ} (m : Mono g R) (k : ℕ) {A B C : Tx ℕ} (a : Us g R A) (b : Us g R B) (c : Us g R C) :
    tsx k (gx (G g) A) (gx (G g) B) (gx (G g) C) ↔ tsx k A B C := by
  unfold tsx
  split_ifs
  · exact tst_on (S := fun t => cr t.1 < R) (fun t t' x y => G_nlt m x y) (fun t ht => (a t ht).1) (fun t ht => (b t ht).1) (fun t ht => (c t ht).1)
  · exact ts5_G m a
  · exact ts6_G m a b c

end

end LogicUnity.CrossRepo.MainMeasPcl
