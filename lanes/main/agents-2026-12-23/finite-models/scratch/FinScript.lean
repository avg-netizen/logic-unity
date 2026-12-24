import FinNota

/-!
# WEAK BASE, finite objects: lists, sums and scripts in every model of RCA₀ (sections 2 and 3 of the paper proof)

* `rec_one`, `rec_shift`: recursion on one code; recursion on a code with a number that may grow by one in each call (`F (n+1) x'` in `F n x`).
* Lists: 0 and `cons a l`. `app`, `nth`, `leng`.
* Sums: `sadd` = ⊕, `smul` = ⊙ (`sadd_nil`, `sadd_cons`, `son_zero`, `son_tm`, `smul_zero`, `smul_nil`, `smul_pos`).
* Scripts: 0 (nil), `say p`, `seq s t`, `loop s a`; each number is a script. `lv` (live), `sl` (the letters equal or not equal to i), `cf` (cnf), `items`, `proc` (process), `rd` (read), each with its clauses.
  `proc i x t` feeds a value back as an argument; it is the fold over the list of items (section 3, item 2), here with the last item first, so that the fold is a plain recursion on the list.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Two forms of the recursion theorem -/

theorem rec_one {H : 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 2 → 𝔐.N => H (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, ∃ s, F x = H x s ∧ ∀ y, y < x → ent s y = F y := by
  obtain ⟨F, hF, e⟩ := rec_cov hH
  exact ⟨F, hF, fun x => ⟨_, e x, (mkS_spec hF x).2.2⟩⟩

/-- Recursion on x, where the values at (n', x') with x' < x and n' ≤ n + 1 may be used at (n, x). -/
theorem rec_shift {H : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 3 → 𝔐.N => H (v 0) (v 1) (v 2)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ n x, ∃ s, F n x = H n x s ∧ ∀ n' x', n' ≤ n + 1 → x' < x → ent s (pair n' x') = F n' x' := by
  have hμ : Fn fun v : Fin 1 → 𝔐.N => snd (v 0) := by rdd
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := snd) (b := fun p => pair (fst p + 1) (snd p)) (h := fun p s => H (fst p) (snd p) s) hμ (by rdd) (by rdd [hH.app3])
  refine ⟨fun n x => F (pair n x), by rdd [hF.app1], fun n x => ⟨low snd (fun p => pair (fst p + 1) (snd p)) F (pair n x), ?_, fun n' x' l l' => ?_⟩⟩
  · beta_reduce; conv_lhs => rw [e, fst_pair, snd_pair]
  · refine ent_low hμ hF ?_ ?_
    · rw [fst_pair, snd_pair]; exact pair_lt (add_lt_add_of_le_of_lt l l')
    · rw [snd_pair, snd_pair]; exact l'

/-! ### Lists -/

open Classical in
theorem app_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ l k, A l k = if l = 0 then k else cons (hd l) (A (tl l) k) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun l k s => if l = 0 then k else cons (hd l) (ent s (pair (tl l) k))) (by tdd)
  refine ⟨F, hF, fun l k => ?_⟩
  obtain ⟨s, h, val⟩ := e l k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_left (tl_lt h) k)]
/-- The list l followed by the list k. -/
noncomputable def app (l k : 𝔐.N) : 𝔐.N := app_ex.choose l k
theorem fn_app : Fn fun v : Fin 2 → 𝔐.N => app (v 0) (v 1) := app_ex.choose_spec.1
@[simp] theorem app_nil (k : 𝔐.N) : app 0 k = k := by rw [app, app_ex.choose_spec.2, if_pos rfl]
@[simp] theorem app_cons (a l k : 𝔐.N) : app (cons a l) k = cons a (app l k) := by rw [app, app_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl

open Classical in
theorem nth_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ l i, A l i = if l = 0 then 0 else if i = 0 then hd l else A (tl l) (pd i) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun l i s => if l = 0 then 0 else if i = 0 then hd l else ent s (pair (tl l) (pd i))) (by tdd)
  refine ⟨F, hF, fun l i => ?_⟩
  obtain ⟨s, h, val⟩ := e l i
  rw [h]; split_ifs with h
  · rfl
  · rfl
  · rw [val _ _ (add_lt_add_of_lt_of_le (tl_lt h) (pd_le i))]
/-- The entry number i of the list l; 0 after its end. -/
noncomputable def nth (l i : 𝔐.N) : 𝔐.N := nth_ex.choose l i
theorem fn_nth : Fn fun v : Fin 2 → 𝔐.N => nth (v 0) (v 1) := nth_ex.choose_spec.1
theorem nth_def (l i : 𝔐.N) : open Classical in nth l i = if l = 0 then 0 else if i = 0 then hd l else nth (tl l) (pd i) := nth_ex.choose_spec.2 l i
@[simp] theorem nth_zero (a l : 𝔐.N) : nth (cons a l) 0 = a := by rw [nth_def, if_neg (cons_ne _ _), if_pos rfl, hd_cons]
@[simp] theorem nth_succ (a l i : 𝔐.N) : nth (cons a l) (i + 1) = nth l i := by rw [nth_def, if_neg (cons_ne _ _), if_neg (succ_ne_zero _), tl_cons, pd_succ]

open Classical in
theorem leng_ex : ∃ A : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => A (v 0)) ∧ ∀ l, A l = if l = 0 then 0 else A (tl l) + 1 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun l s => if l = 0 then 0 else ent s (tl l) + 1) (by tdd)
  refine ⟨F, hF, fun l => ?_⟩
  obtain ⟨s, h, val⟩ := e l
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (tl_lt h)]
/-- The length of a list. -/
noncomputable def leng (l : 𝔐.N) : 𝔐.N := leng_ex.choose l
theorem fn_leng : Fn fun v : Fin 1 → 𝔐.N => leng (v 0) := leng_ex.choose_spec.1
@[simp] theorem leng_nil : leng (0 : 𝔐.N) = 0 := by rw [leng, leng_ex.choose_spec.2, if_pos rfl]
@[simp] theorem leng_cons (a l : 𝔐.N) : leng (cons a l) = leng l + 1 := by rw [leng, leng_ex.choose_spec.2, if_neg (cons_ne _ _), tl_cons]; rfl

/-! ### The operations on sums -/

theorem ofn_ST : OFn fun v : Fin 2 → 𝔐.N => ST cE (v 0) (v 1) := by simp only [ST]; odd [ofn_cE.app2, ofn_cN.app2, Fn.op, Fn.xp, Fn.ato]

section
attribute [local irreducible] ST
open Classical in
theorem son_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ x y, A x y = if x = 0 then y else sel (ST cE x y) y (cons (hd x) (A (tl x) y)) (cons (hd x) (A (tl x) y)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y s => if x = 0 then y else sel (ST cE x y) y (cons (hd x) (ent s (pair (tl x) y))) (cons (hd x) (ent s (pair (tl x) y)))) (by odd [Fn.sel, ofn_ST.app2])
  refine ⟨F, hF, fun x y => ?_⟩
  obtain ⟨s, h, val⟩ := e x y
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_left (tl_lt h) y)]
end
/-- x cut before its first term below the first term of y, then y. -/
noncomputable def son (x y : 𝔐.N) : 𝔐.N := son_ex.choose x y
theorem fn_son : Fn fun v : Fin 2 → 𝔐.N => son (v 0) (v 1) := son_ex.choose_spec.1
@[simp] theorem son_zero (y : 𝔐.N) : son 0 y = y := by rw [son, son_ex.choose_spec.2, if_pos rfl]
theorem son_tm (o e x y : 𝔐.N) : son (tm o e x) y = sel (ST cE (tm o e x) y) y (tm o e (son x y)) (tm o e (son x y)) := by
  rw [son, son_ex.choose_spec.2, if_neg (tm_ne _ _ _), tl_tm]; simp only [tm, hd_cons]; rfl
open Classical in
/-- **x ⊕ y.** -/
noncomputable def sadd (x y : 𝔐.N) : 𝔐.N := if y = 0 then x else son x y
theorem fn_sadd : Fn fun v : Fin 2 → 𝔐.N => sadd (v 0) (v 1) := by unfold sadd; odd [fn_son.app2]
@[simp] theorem sadd_nil (x : 𝔐.N) : sadd x 0 = x := if_pos rfl
theorem sadd_cons {y : 𝔐.N} (h : y ≠ 0) (x : 𝔐.N) : sadd x y = son x y := if_neg h
open Classical in
/-- **x ⊙ f.** -/
noncomputable def smul (x f : 𝔐.N) : 𝔐.N := if x = 0 then 0 else if f = 0 then x else tm (op x) (ad (xp x) f) 0
theorem fn_smul : Fn fun v : Fin 2 → 𝔐.N => smul (v 0) (v 1) := by unfold smul tm; odd [Fn.op, Fn.xp, fn_ad.app2]
@[simp] theorem smul_nil (f : 𝔐.N) : smul 0 f = 0 := if_pos rfl
theorem smul_zero' (x : 𝔐.N) : smul x 0 = x := by
  by_cases h : x = 0
  · rw [h, smul_nil]
  · rw [smul, if_neg h, if_pos rfl]
theorem smul_pos {f : 𝔐.N} (h : f ≠ 0) (o e x : 𝔐.N) : smul (tm o e x) f = tm o (ad e f) 0 := by rw [smul, if_neg (tm_ne _ _ _), if_neg h, op_tm, xp_tm]

/-! ### Scripts -/

def say (p : 𝔐.N) : 𝔐.N := cons 0 p
def seq (s t : 𝔐.N) : 𝔐.N := cons 1 (cons s t)
def loop (s a : 𝔐.N) : 𝔐.N := cons (1 + 1) (cons s a)
/-- The two parts of a script. -/
noncomputable def pa (t : 𝔐.N) : 𝔐.N := hd (tl t)
noncomputable def pb (t : 𝔐.N) : 𝔐.N := tl (tl t)
theorem pa_lt {t : 𝔐.N} (h : t ≠ 0) : pa t < t := (hd_le _).trans_lt (tl_lt h)
theorem pb_lt {t : 𝔐.N} (h : t ≠ 0) : pb t < t := (tl_le _).trans_lt (tl_lt h)

open Classical in
/-- Cases on the last constructor of the script t. -/
noncomputable def scr (t z a b c : 𝔐.N) : 𝔐.N := if t = 0 then z else if hd t = 0 then a else if hd t = 1 then b else c
section
variable (z a b c p s t : 𝔐.N)
theorem two_ne : (1 + 1 : 𝔐.N) ≠ 0 ∧ (1 + 1 : 𝔐.N) ≠ 1 := ⟨succ_ne_zero _, fun h => one_ne (𝔐 := 𝔐) (succ_inj _ _ (h.trans (_root_.zero_add _).symm))⟩
@[simp] theorem scr_nil : scr 0 z a b c = z := if_pos rfl
@[simp] theorem scr_say : scr (say p) z a b c = a := by rw [scr, say, if_neg (cons_ne _ _), hd_cons, if_pos rfl]
@[simp] theorem scr_seq : scr (seq s t) z a b c = b := by rw [scr, seq, if_neg (cons_ne _ _), hd_cons, if_neg one_ne, if_pos rfl]
@[simp] theorem scr_loop : scr (loop s t) z a b c = c := by rw [scr, loop, if_neg (cons_ne _ _), hd_cons, if_neg two_ne.1, if_neg two_ne.2]
@[simp] theorem tl_say : tl (say p) = p := tl_cons _ _
@[simp] theorem pa_seq : pa (seq s t) = s := by simp [pa, seq]
@[simp] theorem pb_seq : pb (seq s t) = t := by simp [pb, seq]
@[simp] theorem pa_loop : pa (loop s t) = s := by simp [pa, loop]
@[simp] theorem pb_loop : pb (loop s t) = t := by simp [pb, loop]
@[simp] theorem say_ne : say p ≠ 0 := cons_ne _ _
@[simp] theorem seq_ne : seq s t ≠ 0 := cons_ne _ _
@[simp] theorem loop_ne : loop s t ≠ 0 := cons_ne _ _
end
/-- Two values by cases agree if they agree at the parts. -/
theorem scr_congr {t z a b b' c c' : 𝔐.N} (hb : t ≠ 0 → b = b') (hc : t ≠ 0 → c = c') : scr t z a b c = scr t z a b' c' := by
  by_cases h : t = 0
  · simp [scr, h]
  · rw [hb h, hc h]
namespace Fn
variable {F G H K L : (Fin n → 𝔐.N) → 𝔐.N}
theorem say (h : Fn F) : Fn fun v => say (F v) := .cons (.const 0) h
theorem seq (h : Fn F) (k : Fn G) : Fn fun v => seq (F v) (G v) := .cons (.const 1) (.cons h k)
theorem loop (h : Fn F) (k : Fn G) : Fn fun v => loop (F v) (G v) := .cons (.const (1 + 1)) (.cons h k)
theorem pa (h : Fn F) : Fn fun v => pa (F v) := h.tl.hd
theorem pb (h : Fn F) : Fn fun v => pb (F v) := h.tl.tl
theorem scr (h : Fn F) (a : Fn G) (b : Fn H) (c : Fn K) (d : Fn L) : Fn fun v => scr (F v) (G v) (H v) (K v) (L v) :=
  .ite (Fn.eqF h (.const 0)) a (.ite (Fn.eqF h.hd (.const 0)) b (.ite (Fn.eqF h.hd (.const 1)) c d))
end Fn

/-- `odd` with the functions on scripts. -/
syntax "sdd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| sdd) => `(tactic| odd [Fn.scr, Fn.say, Fn.seq, Fn.loop, Fn.pa, Fn.pb])
  | `(tactic| sdd [$ts,*]) => `(tactic| odd [Fn.scr, Fn.say, Fn.seq, Fn.loop, Fn.pa, Fn.pb, $ts,*])

/-- Recursion on scripts, with a parameter. -/
theorem rec_scr {z a : 𝔐.N → 𝔐.N → 𝔐.N} {b c : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hz : Fn fun v : Fin 2 → 𝔐.N => z (v 0) (v 1)) (ha : Fn fun v : Fin 2 → 𝔐.N => a (v 0) (v 1))
    (hb : Fn fun v : Fin 4 → 𝔐.N => b (v 0) (v 1) (v 2) (v 3)) (hc : Fn fun v : Fin 4 → 𝔐.N => c (v 0) (v 1) (v 2) (v 3)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
      ∀ i t, F i t = scr t (z i t) (a i t) (b i t (F i (pa t)) (F i (pb t))) (c i t (F i (pa t)) (F i (pb t))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun i t s => scr t (z i t) (a i t) (b i t (ent s (pair i (pa t))) (ent s (pair i (pb t)))) (c i t (ent s (pair i (pa t))) (ent s (pair i (pb t)))))
    (by sdd [hz.app2, ha.app2, hb.app4, hc.app4])
  refine ⟨F, hF, fun i t => ?_⟩
  obtain ⟨s, h, val⟩ := e i t
  rw [h]
  have k (h : t ≠ 0) : ent s (pair i (pa t)) = F i (pa t) ∧ ent s (pair i (pb t)) = F i (pb t) := ⟨val _ _ (add_lt_add_right (pa_lt h) i), val _ _ (add_lt_add_right (pb_lt h) i)⟩
  exact scr_congr (fun h => by rw [(k h).1, (k h).2]) fun h => by rw [(k h).1, (k h).2]

open Classical in
theorem lv_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t (0) (1) (if F i (pa t) = 0 then F i (pb t) else F i (pa t)) (F i (pa t)) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ _ => 1) (b := fun _ _ x y => if x = 0 then y else x) (c := fun _ _ x _ => x) (.const _) (.const _) (by rdd) (by rdd)
/-- live: different from 0 for a script with a base letter. -/
noncomputable def lv (t : 𝔐.N) : 𝔐.N := lv_ex.choose 0 t
theorem fn_lv : Fn fun v : Fin 1 → 𝔐.N => lv (v 0) := (lv_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
section
variable (p s t i x : 𝔐.N)
theorem lv_def : open Classical in lv t = scr t 0 1 (if lv (pa t) = 0 then lv (pb t) else lv (pa t)) (lv (pa t)) := lv_ex.choose_spec.2 0 t
@[simp] theorem lv_nil : lv (0 : 𝔐.N) = 0 := by rw [lv_def, scr_nil]
@[simp] theorem lv_say : lv (say p) = 1 := by rw [lv_def, scr_say]
theorem lv_seq : lv (seq s t) ≠ 0 ↔ lv s ≠ 0 ∨ lv t ≠ 0 := by rw [lv_def, scr_seq, pa_seq, pb_seq]; by_cases h : lv s = 0 <;> simp [h]
@[simp] theorem lv_loop : lv (loop s t) = lv s := by rw [lv_def, scr_loop, pa_loop]

open Classical in
theorem sl_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t (0) (if (tl t = tl i ↔ hd i = 0) then t else 0) (seq (F i (pa t)) (F i (pb t))) (loop (F i (pa t)) (pb t)) :=
  rec_scr (z := fun _ _ => 0) (a := fun j t => if (tl t = tl j ↔ hd j = 0) then t else 0) (b := fun _ _ x y => seq x y) (c := fun _ t x _ => loop x (pb t)) (.const _) (by tdd) (by sdd) (by sdd)
/-- The letters equal to i. -/
noncomputable def sl (i t : 𝔐.N) : 𝔐.N := sl_ex.choose (cons 0 i) t
/-- The letters not equal to i. -/
noncomputable def sn (i t : 𝔐.N) : 𝔐.N := sl_ex.choose (cons 1 i) t
theorem fn_sl : Fn fun v : Fin 2 → 𝔐.N => sl (v 0) (v 1) := (sl_ex (𝔐 := 𝔐)).choose_spec.1.app2 (by tdd) (.var 1)
theorem fn_sn : Fn fun v : Fin 2 → 𝔐.N => sn (v 0) (v 1) := (sl_ex (𝔐 := 𝔐)).choose_spec.1.app2 (by tdd) (.var 1)
@[simp] theorem sl_nil : sl i 0 = 0 := by rw [sl, sl_ex.choose_spec.2, scr_nil]
open Classical in
theorem sl_say : sl i (say p) = if p = i then say p else 0 := by rw [sl, sl_ex.choose_spec.2, scr_say]; simp
@[simp] theorem sl_seq : sl i (seq s t) = seq (sl i s) (sl i t) := by rw [sl, sl_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem sl_loop : sl i (loop s t) = loop (sl i s) t := by rw [sl, sl_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl
@[simp] theorem sn_nil : sn i 0 = 0 := by rw [sn, sl_ex.choose_spec.2, scr_nil]
open Classical in
theorem sn_say : sn i (say p) = if p = i then 0 else say p := by rw [sn, sl_ex.choose_spec.2, scr_say]; by_cases h : p = i <;> simp [h, one_ne]
@[simp] theorem sn_seq : sn i (seq s t) = seq (sn i s) (sn i t) := by rw [sn, sl_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem sn_loop : sn i (loop s t) = loop (sn i s) t := by rw [sn, sl_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl

theorem cf_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t (0) (om 0 0 0) (ad (F i (pa t)) (F i (pb t))) (mp (F i (pa t)) (F i (pb t))) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ _ => om 0 0 0) (b := fun _ _ x y => ad x y) (c := fun _ _ x y => mp x y) (.const _) (.const _) (by rdd [fn_ad.app2]) (by rdd [fn_mp.app2])
/-- **cnf**: the notation of a script, with all letters counted as 1. -/
noncomputable def cf (t : 𝔐.N) : 𝔐.N := cf_ex.choose 0 t
theorem fn_cf : Fn fun v : Fin 1 → 𝔐.N => cf (v 0) := (cf_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
@[simp] theorem cf_nil : cf (0 : 𝔐.N) = 0 := by rw [cf, cf_ex.choose_spec.2, scr_nil]
@[simp] theorem cf_say : cf (say p) = om 0 0 0 := by rw [cf, cf_ex.choose_spec.2, scr_say]
@[simp] theorem cf_seq : cf (seq s t) = ad (cf s) (cf t) := by rw [cf, cf_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem cf_loop : cf (loop s t) = mp (cf s) (cf t) := by rw [cf, cf_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl

/-! ### The elimination of a letter -/

open Classical in
theorem items_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ i t, F i t = scr t (0) (cons t 0) (app (F i (pb t)) (F i (pa t))) (if lv (pb t) = 0 then F i (pa t) else cons t 0) :=
  rec_scr (z := fun _ _ => 0) (a := fun _ t => cons t 0) (b := fun _ _ x y => app y x) (c := fun _ t x _ => if lv (pb t) = 0 then x else cons t 0) (.const _) (by tdd) (by rdd [fn_app.app2])
  (by sdd [fn_lv.app1])
/-- The items of a script, **the last one first**: letters, and loops with a live exponent; a loop with a dead exponent is replaced by the items of its body. -/
noncomputable def items (t : 𝔐.N) : 𝔐.N := items_ex.choose 0 t
theorem fn_items : Fn fun v : Fin 1 → 𝔐.N => items (v 0) := (items_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
@[simp] theorem items_nil : items (0 : 𝔐.N) = 0 := by rw [items, items_ex.choose_spec.2, scr_nil]
@[simp] theorem items_say : items (say p) = cons (say p) 0 := by rw [items, items_ex.choose_spec.2, scr_say]
@[simp] theorem items_seq : items (seq s t) = app (items t) (items s) := by rw [items, items_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
open Classical in
theorem items_loop : items (loop s t) = if lv t = 0 then items s else cons (loop s t) 0 := by rw [items, items_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl

open Classical in
/-- One step: the item u at the script x. -/
noncomputable def stp (i x u : 𝔐.N) : 𝔐.N :=
  scr u x (if tl u = i then loop x (say 0) else seq x u) x (if lv (sl i (pa u)) = 0 then seq x (loop (sn i (pa u)) (pb u)) else loop (seq x (sn i (pa u))) (loop (sl i (pa u)) (pb u)))
theorem fn_stp : Fn fun v : Fin 3 → 𝔐.N => stp (v 0) (v 1) (v 2) := by unfold stp; sdd [fn_lv.app1, fn_sl.app2, fn_sn.app2]

open Classical in
theorem fold_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ p l, A p l = if l = 0 then snd p else stp (fst p) (A p (tl l)) (hd l) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p l s => if l = 0 then snd p else stp (fst p) (ent s (pair p (tl l))) (hd l)) (by tdd [fn_stp.app3])
  refine ⟨F, hF, fun p l => ?_⟩
  obtain ⟨s, h, val⟩ := e p l
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (tl_lt h) p)]
/-- The items of the list l, from its end to its start, at x. -/
noncomputable def fold (i x l : 𝔐.N) : 𝔐.N := fold_ex.choose (pair i x) l
theorem fn_fold : Fn fun v : Fin 3 → 𝔐.N => fold (v 0) (v 1) (v 2) := (fold_ex (𝔐 := 𝔐)).choose_spec.1.app2 (by rdd) (.var 2)
@[simp] theorem fold_nil : fold i x 0 = x := by rw [fold, fold_ex.choose_spec.2, if_pos rfl, snd_pair]
@[simp] theorem fold_cons (u l : 𝔐.N) : fold i x (cons u l) = stp i (fold i x l) u := by rw [fold, fold_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons, fst_pair]; rfl
theorem fold_app (l k : 𝔐.N) : fold i x (app l k) = fold i (fold i x k) l := by
  refine strong1 (R := fun l => fold i x (app l k) = fold i (fold i x k) l) (by rdd [fn_fold.app3, fn_app.app2]) (fun l ih => ?_) l
  by_cases h : l = 0
  · rw [h, app_nil, fold_nil]
  · have e := ih _ (tl_lt h)
    have hF := (fold_ex (𝔐 := 𝔐)).choose_spec.2
    have c : app l k = cons (hd l) (app (tl l) k) := by rw [app, app_ex.choose_spec.2, if_neg h]; rfl
    rw [c, fold_cons, e]
    conv_rhs => rw [fold, hF, if_neg h, fst_pair]
    rfl

/-- **process i x t.** -/
noncomputable def proc (i x t : 𝔐.N) : 𝔐.N := fold i x (items t)
theorem fn_proc : Fn fun v : Fin 3 → 𝔐.N => proc (v 0) (v 1) (v 2) := by unfold proc; rdd [fn_fold.app3, fn_items.app1]
@[simp] theorem proc_nil : proc i x 0 = x := by rw [proc, items_nil, fold_nil]
open Classical in
theorem proc_say : proc i x (say p) = if p = i then loop x (say 0) else seq x (say p) := by rw [proc, items_say, fold_cons, fold_nil, stp, scr_say, tl_say]
/-- The clause that feeds a value back. -/
theorem proc_seq : proc i x (seq s t) = proc i (proc i x s) t := by rw [proc, items_seq, fold_app]; rfl
open Classical in
theorem proc_loop (a : 𝔐.N) : proc i x (loop s a) = if lv a = 0 then proc i x s else if lv (sl i s) = 0 then seq x (loop (sn i s) a) else loop (seq x (sn i s)) (loop (sl i s) a) := by
  rw [proc, items_loop]
  split_ifs with h k
  · rfl
  · rw [fold_cons, fold_nil, stp, scr_loop, pa_loop, pb_loop, if_pos k]
  · rw [fold_cons, fold_nil, stp, scr_loop, pa_loop, pb_loop, if_neg k]
end

open Classical in
theorem rd_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ i w, A i w = if w = 0 then 0 else proc i (say (hd w)) (A (i + 1) (tl w)) := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun i w s => if w = 0 then 0 else proc i (say (hd w)) (ent s (pair (i + 1) (tl w)))) (by sdd [fn_proc.app3])
  refine ⟨F, hF, fun i w => ?_⟩
  obtain ⟨s, h, val⟩ := e i w
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ le_rfl (tl_lt h)]
/-- **read i w**: the script of the word w. -/
noncomputable def rd (i w : 𝔐.N) : 𝔐.N := rd_ex.choose i w
theorem fn_rd : Fn fun v : Fin 2 → 𝔐.N => rd (v 0) (v 1) := rd_ex.choose_spec.1
@[simp] theorem rd_nil (i : 𝔐.N) : rd i 0 = 0 := by rw [rd, rd_ex.choose_spec.2, if_pos rfl]
@[simp] theorem rd_cons (i p w : 𝔐.N) : rd i (cons p w) = proc i (say p) (rd (i + 1) w) := by rw [rd, rd_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.rd_cons
#print axioms LogicUnity.CrossRepo.WeakBase.proc_seq
