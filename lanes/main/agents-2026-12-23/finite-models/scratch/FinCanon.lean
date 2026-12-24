import FinSource

/-!
# WEAK BASE, finite objects: the canonical source, in every model of RCA₀ (section 2, "Tidy, print", first part)

* `rec_stage`: recursion on a code, where the stage n may become any n' ≤ n + x in a call.
* Words: `wsh a n w` (letters ≥ a raised by n), `wjoin a w z` (w, then z with letters ≥ a raised by |w|), `cps w k` (k copies), `pwW x` (the word of the notation x), `digs d i s` (the word of the sum s).
* `tid u` (tidy), `rea i u` (real_i), and **`can p`**, the canonical source of p. All with their clauses, so all these functions are total in RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Recursion on x with a parameter q and a stage n**: the values at (q, n', x') with x' < x and n' ≤ n + x may be used at (q, n, x). -/
theorem rec_stage {H : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 4 → 𝔐.N => H (v 0) (v 1) (v 2) (v 3)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧ ∀ q n x, ∃ s, F q n x = H q n x s ∧ ∀ n' x', n' ≤ n + x → x' < x → ent s (pair q (pair n' x')) = F q n' x' := by
  have hμ : Fn fun v : Fin 1 → 𝔐.N => snd (snd (v 0)) := by rdd
  let b (p : 𝔐.N) : 𝔐.N := pair (fst p) (pair (fst (snd p) + snd (snd p)) (snd (snd p)))
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := fun p => snd (snd p)) (b := b) (h := fun p s => H (fst p) (fst (snd p)) (snd (snd p)) s) hμ (by simp only [b]; rdd) (by rdd [hH.app4])
  refine ⟨fun q n x => F (pair q (pair n x)), by rdd [hF.app1], fun q n x => ⟨low (fun p => snd (snd p)) b F (pair q (pair n x)), ?_, fun n' x' l l' => ?_⟩⟩
  · beta_reduce; conv_lhs => rw [e]
    simp only [fst_pair, snd_pair]
  · refine ent_low hμ hF ?_ ?_
    · simp only [b, fst_pair, snd_pair]; exact pair_lt (add_lt_add_right (pair_lt (add_lt_add_of_le_of_lt l l')) q)
    · simp only [snd_pair]; exact l'

/-! ### Subtraction -/

open Classical in
/-- j - i, 0 for j < i. -/
noncomputable def mns (j i : 𝔐.N) : 𝔐.N := if h : i ≤ j then ((le_iff _ _).mp h).choose else 0
theorem mns_add {j i : 𝔐.N} (h : i ≤ j) : i + mns j i = j := by rw [mns, dif_pos h]; exact ((le_iff _ _).mp h).choose_spec.symm
theorem mns_lt {j i : 𝔐.N} (h : j < i) : mns j i = 0 := by rw [mns, dif_neg (not_le.mpr h)]
theorem fn_mns : Fn fun v : Fin 2 → 𝔐.N => mns (v 0) (v 1) := by
  have : Sig0 𝔐 fun w : Fin 3 → 𝔐.N => (w 2 ≤ w 1 ∧ w 2 + w 0 = w 1) ∨ (w 1 < w 2 ∧ w 0 = 0) := by rdd
  refine ⟨this.of_iff fun w => ?_⟩
  change w 0 = mns (w 1) (w 2) ↔ _
  rcases le_or_gt (w 2) (w 1) with h | h
  · refine ⟨fun e => .inl ⟨h, by rw [e]; exact mns_add h⟩, ?_⟩
    rintro (⟨-, e⟩ | ⟨l, -⟩)
    · exact RCA0.cancel _ _ _ (e.trans (mns_add h).symm)
    · exact absurd h (not_le.mpr l)
  · rw [mns_lt h]
    exact ⟨fun e => .inr ⟨h, e⟩, fun e => e.elim (fun e => absurd e.1 (not_le.mpr h)) fun e => e.2⟩

/-! ### Words -/

/-- A function on the letters gives a function on words, with a parameter. -/
theorem map_ex {f : 𝔐.N → 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 2 → 𝔐.N => f (v 0) (v 1)) :
    ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p a w, A p (cons a w) = cons (f p a) (A p w) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p w s => if w = 0 then 0 else cons (f p (hd w)) (ent s (pair p (tl w)))) (by tdd [hf.app2])
  refine ⟨F, hF, fun p => ?_, fun p a w => ?_⟩
  · obtain ⟨s, h, -⟩ := e p 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e p (cons a w)
    rw [h, if_neg (cons_ne _ _), val _ _ (add_lt_add_right (tl_lt (cons_ne _ _)) p), hd_cons, tl_cons]

/-- The number 3. -/
def thr : 𝔐.N := 1 + 1 + 1
open Classical in
theorem wsh_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p a w, A p (cons a w) = cons (if a < fst p then a else a + snd p) (A p w) :=
  map_ex (f := fun p a => if a < fst p then a else a + snd p) (by rdd)
open Classical in
theorem whi_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p a w, A p (cons a w) = cons (if a = 0 then thr else thr + 1 + mns a thr) (A p w) :=
  map_ex (f := fun p a => if a = 0 then thr else thr + 1 + mns a thr) (by rdd [fn_mns.app2])
open Classical in
theorem wtg_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p a w, A p (cons a w) = cons (if a < thr then p else p + 1 + mns a thr) (A p w) :=
  map_ex (f := fun p a => if a < thr then p else p + 1 + mns a thr) (by rdd [fn_mns.app2])

/-- The letters ≥ a raised by n. -/
noncomputable def wsh (a n w : 𝔐.N) : 𝔐.N := wsh_ex.choose (pair a n) w
/-- 0 becomes 3, 3 + m becomes 4 + m. -/
noncomputable def whi (w : 𝔐.N) : 𝔐.N := whi_ex.choose 0 w
/-- Letters below 3 become d, 3 + m becomes d + 1 + m. -/
noncomputable def wtg (d w : 𝔐.N) : 𝔐.N := wtg_ex.choose d w
theorem fn_wsh : Fn fun v : Fin 3 → 𝔐.N => wsh (v 0) (v 1) (v 2) := (wsh_ex (𝔐 := 𝔐)).choose_spec.1.app2 (by rdd) (.var 2)
theorem fn_whi : Fn fun v : Fin 1 → 𝔐.N => whi (v 0) := (whi_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
theorem fn_wtg : Fn fun v : Fin 2 → 𝔐.N => wtg (v 0) (v 1) := wtg_ex.choose_spec.1
section
variable (a b n d w z k : 𝔐.N)
@[simp] theorem wsh_nil : wsh a n 0 = 0 := wsh_ex.choose_spec.2.1 _
open Classical in
@[simp] theorem wsh_cons : wsh a n (cons b w) = cons (if b < a then b else b + n) (wsh a n w) := by rw [wsh, wsh_ex.choose_spec.2.2, fst_pair, snd_pair]; rfl
@[simp] theorem whi_nil : whi (0 : 𝔐.N) = 0 := whi_ex.choose_spec.2.1 _
open Classical in
@[simp] theorem whi_cons : whi (cons b w) = cons (if b = 0 then thr else thr + 1 + mns b thr) (whi w) := whi_ex.choose_spec.2.2 _ _ _
@[simp] theorem wtg_nil : wtg d 0 = 0 := wtg_ex.choose_spec.2.1 _
open Classical in
@[simp] theorem wtg_cons : wtg d (cons b w) = cons (if b < thr then d else d + 1 + mns b thr) (wtg d w) := wtg_ex.choose_spec.2.2 _ _ _

/-- w, then z with the letters ≥ a raised by the length of w. -/
noncomputable def wjoin (a w z : 𝔐.N) : 𝔐.N := app w (wsh a (leng w) z)
theorem fn_wjoin : Fn fun v : Fin 3 → 𝔐.N => wjoin (v 0) (v 1) (v 2) := by unfold wjoin; rdd [fn_app.app2, fn_wsh.app3, fn_leng.app1]

open Classical in
theorem cps_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ w k, A w k = if k = 0 then 0 else wjoin thr (A w (pd k)) w := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun w k s => if k = 0 then 0 else wjoin thr (ent s (pair w (pd k))) w) (by tdd [fn_wjoin.app3])
  refine ⟨F, hF, fun w k => ?_⟩
  obtain ⟨s, h, val⟩ := e w k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) w)]
/-- k copies of w, joined. -/
noncomputable def cps (w k : 𝔐.N) : 𝔐.N := cps_ex.choose w k
theorem fn_cps : Fn fun v : Fin 2 → 𝔐.N => cps (v 0) (v 1) := cps_ex.choose_spec.1
@[simp] theorem cps_zero : cps w 0 = 0 := by rw [cps, cps_ex.choose_spec.2, if_pos rfl]
@[simp] theorem cps_succ : cps w (k + 1) = wjoin thr (cps w k) w := by rw [cps, cps_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

open Classical in
theorem pwW_ex : ∃ A : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => A (v 0)) ∧ ∀ x, A x = if x = 0 then 0 else wjoin thr (cps (cons 0 (whi (A (ex x)))) (co x + 1)) (A (re x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else wjoin thr (cps (cons 0 (whi (ent s (ex x)))) (co x + 1)) (ent s (re x))) (by tdd [Fn.ex, Fn.co, Fn.re, fn_wjoin.app3, fn_cps.app2, fn_whi.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (ex_lt h), val _ (re_lt h)]
/-- **The word of a notation.** Its length can be exponential; the function is total all the same. -/
noncomputable def pwW (x : 𝔐.N) : 𝔐.N := pwW_ex.choose x
theorem fn_pwW : Fn fun v : Fin 1 → 𝔐.N => pwW (v 0) := pwW_ex.choose_spec.1
@[simp] theorem pwW_zero : pwW (0 : 𝔐.N) = 0 := by rw [pwW, pwW_ex.choose_spec.2, if_pos rfl]
@[simp] theorem pwW_om (e r : 𝔐.N) : pwW (om e k r) = wjoin thr (cps (cons 0 (whi (pwW e))) (k + 1)) (pwW r) := by
  rw [pwW, pwW_ex.choose_spec.2, if_neg (om_ne _ _ _), ex_om, co_om, re_om]; rfl

/-- The word of one term: the letter i, then the word of the exponent f. -/
noncomputable def dig (d i f : 𝔐.N) : 𝔐.N := cons i (wtg d (pwW f))
theorem fn_dig : Fn fun v : Fin 3 → 𝔐.N => dig (v 0) (v 1) (v 2) := by unfold dig; tdd [fn_wtg.app2, fn_pwW.app1]

attribute [local irreducible] dig in
theorem digs_step : Fn fun v : Fin 4 → 𝔐.N => wjoin (v 0) (dig (v 0) (v 1) (xp (v 2))) (v 3) := fn_wjoin.app3 (.var 0) (fn_dig.app3 (.var 0) (.var 1) (Fn.xp (.var 2))) (.var 3)
theorem one_le_of {s : 𝔐.N} (h : s ≠ 0) : 1 ≤ s := by rw [← pd_add h]; exact le_add_self
open Classical in
theorem digs_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2)) ∧ ∀ d i s, A d i s = if s = 0 then 0 else wjoin d (dig d i (xp s)) (A d (i + 1) (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun d i s t => if s = 0 then 0 else wjoin d (dig d i (xp s)) (ent t (pair d (pair (i + 1) (tl s))))) (.ite (by tdd) (.const _) (Fn.app4 (F := fun d i s x => wjoin d (dig d i (xp s)) x) digs_step (by tdd) (by tdd) (by tdd) (by tdd)))
  refine ⟨F, hF, fun d i s => ?_⟩
  obtain ⟨t, h, val⟩ := e d i s
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_le_add_right (one_le_of h) i) (tl_lt h)]
/-- **The word of a sum**, from the letter i on. -/
noncomputable def digs (d i s : 𝔐.N) : 𝔐.N := digs_ex.choose d i s
theorem fn_digs : Fn fun v : Fin 3 → 𝔐.N => digs (v 0) (v 1) (v 2) := digs_ex.choose_spec.1
@[simp] theorem digs_nil (i : 𝔐.N) : digs d i 0 = 0 := by rw [digs, digs_ex.choose_spec.2, if_pos rfl]
@[simp] theorem digs_tm (i o e s : 𝔐.N) : digs d i (tm o e s) = wjoin d (dig d i e) (digs d (i + 1) s) := by rw [digs, digs_ex.choose_spec.2, if_neg (tm_ne _ _ _), xp_tm, tl_tm]; rfl
end

/-! ### tidy -/

open Classical in
/-- The first atom of a sum, the seed if there is none. -/
noncomputable def ldg (s : 𝔐.N) : 𝔐.N := if s = 0 ∨ op s = 0 then 0 else ato s
theorem fn_ldg : Fn fun v : Fin 1 → 𝔐.N => ldg (v 0) := by unfold ldg; tdd [Fn.op, Fn.ato]
/-- w = ⟨n; p, q; c⟩, or its part q, or the first atom of c, if w is equivalent to it. -/
noncomputable def clp (n p q c : 𝔐.N) : 𝔐.N :=
  sel (cE (mv n p q c) q) (sel (cE (mv n p q c) (ldg c)) (mv n p q c) (ldg c) (mv n p q c)) q (sel (cE (mv n p q c) (ldg c)) (mv n p q c) (ldg c) (mv n p q c))
theorem fn_clp : Fn fun v : Fin 4 → 𝔐.N => clp (v 0) (v 1) (v 2) (v 3) := by unfold clp; odd [Fn.sel, ofn_cE.app2, Fn.mv, fn_ldg.app1]

open Classical in
theorem tid_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧ (∀ u, C u = if u = 0 then 0 else clp (hd u) (C (t1 u)) (C (t2 u)) (L (t3 u))) ∧
    ∀ s, L s = if s = 0 then 0 else tm (if op s = 0 then 0 else C (ato s) + 1) (xp s) (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => pair (if x = 0 then 0 else clp (hd x) (fst (ent s (t1 x))) (fst (ent s (t2 x))) (snd (ent s (t3 x))))
      (if x = 0 then 0 else tm (if op x = 0 then 0 else fst (ent s (ato x)) + 1) (xp x) (snd (ent s (tl x))))) (by simp only [tm]; tdd [fn_clp.app4, Fn.op, Fn.xp, Fn.ato])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun x => ?_, fun x => ?_⟩
  · obtain ⟨s, h, val⟩ := e x
    beta_reduce; rw [h, fst_pair]
    split_ifs with h
    · rfl
    · rw [val _ (t1_lt h), val _ (t2_lt h), val _ (t3_lt h)]
  · obtain ⟨s, h, val⟩ := e x
    beta_reduce; rw [h, snd_pair]
    by_cases h : x = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, val _ (ato_lt h), val _ (tl_lt h)]
/-- **tidy**, on expressions and on sums. -/
noncomputable def tid (u : 𝔐.N) : 𝔐.N := tid_ex.choose u
noncomputable def tidl (s : 𝔐.N) : 𝔐.N := tid_ex.choose_spec.choose s
theorem fn_tid : Fn fun v : Fin 1 → 𝔐.N => tid (v 0) := tid_ex.choose_spec.choose_spec.1
theorem fn_tidl : Fn fun v : Fin 1 → 𝔐.N => tidl (v 0) := tid_ex.choose_spec.choose_spec.2.1
section
variable (n p q c a e s i j : 𝔐.N)
@[simp] theorem tid_seed : tid (0 : 𝔐.N) = 0 := by rw [tid, tid_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
@[simp] theorem tid_mv : tid (mv n p q c) = clp n (tid p) (tid q) (tidl c) := by
  rw [tid, tid_ex.choose_spec.choose_spec.2.2.1, if_neg (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]; rfl
@[simp] theorem tidl_nil : tidl (0 : 𝔐.N) = 0 := by rw [tidl, tid_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem tidl_none : tidl (tm 0 e s) = tm 0 e (tidl s) := by rw [tidl, tid_ex.choose_spec.choose_spec.2.2.2, if_neg (tm_ne _ _ _), op_tm, if_pos rfl, xp_tm, tl_tm]; rfl
@[simp] theorem tidl_some : tidl (tm (a + 1) e s) = tm (tid a + 1) e (tidl s) := by
  rw [tidl, tid_ex.choose_spec.choose_spec.2.2.2, if_neg (tm_ne _ _ _), op_tm, if_neg (succ_ne_zero _), xp_tm, tl_tm, ato_tm, pd_succ]; rfl

/-! ### real -/

open Classical in
theorem rais_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ p k, A p k = if k = 0 then p else rai (A p (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p k s => if k = 0 then p else rai (ent s (pair p (pd k)))) (by simp only [rai]; tdd)
  refine ⟨F, hF, fun p k => ?_⟩
  obtain ⟨s, h, val⟩ := e p k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- raise, k times. -/
noncomputable def rais (p k : 𝔐.N) : 𝔐.N := rais_ex.choose p k
theorem fn_rais : Fn fun v : Fin 2 → 𝔐.N => rais (v 0) (v 1) := rais_ex.choose_spec.1
@[simp] theorem rais_zero : rais p 0 = p := by rw [rais, rais_ex.choose_spec.2, if_pos rfl]
@[simp] theorem rais_succ : rais p (i + 1) = rai (rais p i) := by rw [rais, rais_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

open Classical in
theorem rea_ex : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    (∀ i u, C i u = if u = 0 then 0 else rais (mov (C (hd u) (t1 u)) (C (hd u) (t2 u)) (L (hd u) (t3 u)) (digs (leng (t3 u)) 0 (t3 u))) (mns (hd u) i)) ∧
    ∀ i s, L i s = if s = 0 then 0 else cons (if op s = 0 then 0 else C i (ato s)) (L i (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun _ i u s => pair
      (if u = 0 then 0 else rais (mov (fst (ent s (pair 0 (pair (hd u) (t1 u))))) (fst (ent s (pair 0 (pair (hd u) (t2 u))))) (snd (ent s (pair 0 (pair (hd u) (t3 u))))) (digs (leng (t3 u)) 0 (t3 u))) (mns (hd u) i))
      (if u = 0 then 0 else cons (if op u = 0 then 0 else fst (ent s (pair 0 (pair i (ato u))))) (snd (ent s (pair 0 (pair i (tl u)))))))
    (by simp only [mov]; tdd [Fn.op, Fn.ato, fn_rais.app2, fn_digs.app3, fn_mns.app2, fn_leng.app1])
  refine ⟨fun i u => fst (F 0 i u), fun i u => snd (F 0 i u), by rdd [hF.app3], by rdd [hF.app3], fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨s, h, val⟩ := e 0 i u
    beta_reduce; rw [h, fst_pair]
    split_ifs with h
    · rfl
    · have l : hd u ≤ i + u := (hd_le u).trans le_add_self
      rw [val _ _ l (t1_lt h), val _ _ l (t2_lt h), val _ _ l (t3_lt h)]
  · obtain ⟨s, h, val⟩ := e 0 i u
    beta_reduce; rw [h, snd_pair]
    by_cases h : u = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, val _ _ le_self_add (ato_lt h), val _ _ le_self_add (tl_lt h)]
/-- **real_i u**, and the list of the kids of a sum. -/
noncomputable def rea (i u : 𝔐.N) : 𝔐.N := rea_ex.choose i u
noncomputable def real (i s : 𝔐.N) : 𝔐.N := rea_ex.choose_spec.choose i s
theorem fn_rea : Fn fun v : Fin 2 → 𝔐.N => rea (v 0) (v 1) := rea_ex.choose_spec.choose_spec.1
theorem fn_real : Fn fun v : Fin 2 → 𝔐.N => real (v 0) (v 1) := rea_ex.choose_spec.choose_spec.2.1
@[simp] theorem rea_seed : rea i 0 = 0 := by rw [rea, rea_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
/-- The clause in which the stage changes to j. -/
@[simp] theorem rea_mv : rea i (mv j p q c) = rais (mov (rea j p) (rea j q) (real j c) (digs (leng c) 0 c)) (mns j i) := by
  rw [rea, rea_ex.choose_spec.choose_spec.2.2.1, if_neg (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]; rfl
@[simp] theorem real_nil : real i 0 = 0 := by rw [real, rea_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem real_none : real i (tm 0 e s) = cons 0 (real i s) := by rw [real, rea_ex.choose_spec.choose_spec.2.2.2, if_neg (tm_ne _ _ _), op_tm, if_pos rfl, tl_tm]; rfl
@[simp] theorem real_some : real i (tm (a + 1) e s) = cons (rea i a) (real i s) := by
  rw [real, rea_ex.choose_spec.choose_spec.2.2.2, if_neg (tm_ne _ _ _), op_tm, if_neg (succ_ne_zero _), tl_tm, ato_tm, pd_succ]; rfl
end

/-- **The canonical source of p.** -/
noncomputable def can (p : 𝔐.N) : 𝔐.N := rea 0 (tid (cp 0 p))
theorem fn_can : Fn fun v : Fin 1 → 𝔐.N => can (v 0) := by unfold can; rdd [fn_rea.app2, fn_tid.app1, fn_cp.app2]

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.fn_can
#print axioms LogicUnity.CrossRepo.WeakBase.rea_mv
