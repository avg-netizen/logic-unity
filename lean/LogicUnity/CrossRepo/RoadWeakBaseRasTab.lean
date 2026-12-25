import LogicUnity.CrossRepo.RoadWeakBaseRasSum
import LogicUnity.CrossRepo.RoadWeakBaseGtzTrm

/-!
# WEAK BASE: the comparator of the canonical codes as the solution of a finite system of equations, in every model of RCA₀

The function symbol χ of S + TI has to be fixed by finitely many clauses. For this the comparator, and "x is a sum" (`Vn`), are written as a finite system of recursion equations in a small language.
* `Pg`: expressions in the argument, numerals, S, pd, the code of a pair and its two parts, "if a < b then c else d", and calls of the functions number j. `evl F x e`: the value at x, with F j for the function number j.
* `bd j`, j < 12: the bodies. `Fs j`: the functions: `cE`, `cC`, `cN`, the scans, `ST`, `NF`, `Go`, `HP`, `HS`, and number 11: "x and y are sums and x is before y". **`fs_bd`**: they satisfy the equations.
* `cd e`: the code of e; `tab`: **the table**: `tab (cons (cd e) x) = evl Fs x e` for the expressions e that occur in the bodies (`tab_cd`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ras
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (L L_inj)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Expressions: the argument, a numeral, S, pd, a pair, its parts, "if a < b then c else d", a call. -/
inductive Pg where
  | a | n (k : ℕ) | s (e : Pg) | p (e : Pg) | c (e f : Pg) | h (e : Pg) | t (e : Pg) | l (a b c d : Pg) | f (j : ℕ) (e : Pg)
namespace Pg
open Classical in
/-- **The value.** -/
noncomputable def evl (F : ℕ → 𝔐.N → 𝔐.N) (x : 𝔐.N) : Pg → 𝔐.N
  | .a => x | .n k => L k | .s e => evl F x e + 1 | .p e => pd (evl F x e) | .c e q => cons (evl F x e) (evl F x q) | .h e => hd (evl F x e) | .t e => tl (evl F x e)
  | .l e1 e2 e3 e4 => if evl F x e1 < evl F x e2 then evl F x e3 else evl F x e4 | .f j e => F j (evl F x e)
/-- The expressions in e. -/
def sub : Pg → List Pg
  | .a => [.a] | .n k => [.n k] | .s e => .s e :: sub e | .p e => .p e :: sub e | .c e q => .c e q :: (sub e ++ sub q) | .h e => .h e :: sub e | .t e => .t e :: sub e
  | .l e1 e2 e3 e4 => .l e1 e2 e3 e4 :: (sub e1 ++ sub e2 ++ sub e3 ++ sub e4) | .f j e => .f j e :: sub e
theorem mem_sub (e : Pg) : e ∈ sub e := by cases e <;> simp [sub]
/-- If r = 0 then x else y; the case r = <, ≡, > (0, 1, 2); the case x = y; "and" for the values 0 and 1. -/
def z (r x y : Pg) : Pg := .l r (.n 1) x y
def se (r x y w : Pg) : Pg := .l r (.n 1) x (.l r (.n 2) y w)
def eq (x y v w : Pg) : Pg := .l x y w (.l y x w v)
def an (x y : Pg) : Pg := .l x (.n 1) (.n 0) y
def sw (r : Pg) : Pg := se r (.n 2) (.n 1) (.n 0)
def g (j : ℕ) (x y : Pg) : Pg := .f j (.c x y)
def e1 (x : Pg) : Pg := .h (.t x)
def e2 (x : Pg) : Pg := .h (.t (.t x))
def e3 (x : Pg) : Pg := .t (.t (.t x))
def o (x : Pg) : Pg := .h (.h x)
def x (y : Pg) : Pg := .t (.h y)
def at' (y : Pg) : Pg := .p (o y)
/-- The scans S3 and S1; S2 is number 4. -/
def b3 (u v : Pg) : Pg := z (e3 u) (.n 0) (z (o (e3 u)) (.n 0) (se (g 0 (at' (e3 u)) v) (.n 0) (z (x (e3 u)) (z (.t (e3 u)) (.n 1) (.n 2)) (.n 2)) (.n 2)))
def b1 (u v : Pg) : Pg := se (g 0 (e1 u) v) (g 4 u v) (.n 2) (.n 2)
/-- **The bodies.** For functions of two arguments these are the parts u, v of the argument. -/
def bd : ℕ → Pg
  | 0 => let u := .h .a; let v := .t .a
    z u (z v (.n 1) (.n 0)) (z v (.n 2) (.l (.h u) (.h v) (b1 u v) (.l (.h v) (.h u) (sw (b1 v u)) (se (g 0 (e1 u) (e1 v)) (g 4 u v) (se (g 0 (e2 u) (e2 v)) (g 3 u v) (g 1 (e3 u) (e3 v)) (sw (g 3 v u))) (sw (g 4 v u))))))
  | 1 => let u := .h .a; let v := .t .a
    z u (z v (.n 1) (.n 0)) (z v (.n 2) (se (g 5 u v) (.n 0) (g 1 (.t u) (.t v)) (.n 2)))
  | 2 => let u := .h .a; let v := .t .a
    z u (z v (.n 1) (.n 0)) (z v (.n 2) (se (g 2 (.h u) (.h v)) (.n 0) (.l (e1 u) (e1 v) (.n 0) (.l (e1 v) (e1 u) (.n 2) (g 2 (.t (.t u)) (.t (.t v))))) (.n 2)))
  | 3 => b3 (.h .a) (.t .a)
  | 4 => let u := .h .a; let v := .t .a
    se (g 0 (e2 u) v) (g 3 u v) (z (e3 u) (.n 1) (.n 2)) (.n 2)
  | 5 => let u := .h .a; let v := .t .a
    z (o u) (z (o v) (g 2 (x u) (x v)) (.n 0)) (z (o v) (.n 2) (se (g 0 (at' u) (at' v)) (.n 0) (g 2 (x u) (x v)) (.n 2)))
  | 6 => z .a (.n 1) (eq .a (.c (.h .a) (.c (.s (.p (e1 .a))) (.t (.t .a)))) (an (.f 6 (.h .a)) (an (.f 6 (.t (.t .a))) (g 7 (.h .a) (.t (.t .a))))) (.n 0))
  | 7 => let u := .h .a; let v := .t .a
    z v (.n 1) (se (g 2 (.h v) u) (.n 1) (.n 0) (.n 0))
  | 8 => z .a (.n 1) (eq .a (.c (.c (o .a) (x .a)) (.t .a)) (an (.f 6 (x .a)) (an (z (.t .a) (.n 1) (se (g 5 (.t .a) .a) (.n 1) (.n 1) (.n 0))) (.f 8 (.t .a)))) (.n 0))
  | 9 => let i := .h .a; let u := .t .a
    z u (.n 1) (eq u (.c (.h u) (.c (e1 u) (.c (e2 u) (e3 u)))) (.l (.h u) i (.n 0) (an (g 9 (.h u) (e1 u)) (an (g 9 (.h u) (e2 u)) (an (g 10 (.h u) (e3 u)) (.f 8 (e3 u)))))) (.n 0))
  | 10 => let j := .h .a; let s := .t .a
    z s (.n 1) (z (o s) (.n 0) (an (g 9 j (at' s)) (g 10 j (.t s))))
  | 11 => let u := .h .a; let v := .t .a
    an (g 10 (.n 0) u) (an (.f 8 u) (an (g 10 (.n 0) v) (an (.f 8 v) (se (g 1 u v) (.n 1) (.n 0) (.n 0)))))
  | _ => .n 0
end Pg
open Pg

open Classical in
/-- 1 if P, else 0. -/
noncomputable def ind (P : Prop) : 𝔐.N := if P then 1 else 0
/-- **The functions.** -/
noncomputable def Fs : ℕ → 𝔐.N → 𝔐.N
  | 0, x => onum (cE (hd x) (tl x)) | 1, x => onum (cC (hd x) (tl x)) | 2, x => onum (cN (hd x) (tl x)) | 3, x => onum (S3 cE (hd x) (tl x)) | 4, x => onum (S2 cE (hd x) (tl x)) | 5, x => onum (ST cE (hd x) (tl x))
  | 6, x => ind (NF x) | 7, x => ind (Below (hd x) (tl x)) | 8, x => ind (Go x) | 9, x => ind (HP (hd x) (tl x)) | 10, x => ind (HS (hd x) (tl x)) | 11, x => ind (Vn (hd x) ∧ Vn (tl x) ∧ vLt (hd x) (tl x))
  | _, _ => 0

section
variable {F : ℕ → 𝔐.N → 𝔐.N} {w : 𝔐.N} {P Q : Prop} {r : Ordering} {e x y v : Pg}
theorem L0 : (L 0 : 𝔐.N) = 0 := by simp [L]
theorem L1 : (L 1 : 𝔐.N) = 1 := by simp [L]
theorem L2 : (L 2 : 𝔐.N) = 1 + 1 := by simp only [L]; push_cast; norm_num
theorem lt1 {a : 𝔐.N} : a < 1 ↔ a = 0 := by rw [← zero_add (1 : 𝔐.N), lt_succ]; simp
@[simp] theorem evl_z : evl F w (z e x y) = if evl F w e = 0 then evl F w x else evl F w y := by simp only [z, evl, L1, lt1]
theorem evl_se (h : evl F w e = onum r) : evl F w (se e x y v) = sel r (evl F w x) (evl F w y) (evl F w v) := by
  have a : ¬ (1 + 1 : 𝔐.N) = 0 := succ_ne_zero _
  have b : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
  simp only [se, evl, h, L1, L2, lt1]; cases r <;> simp [onum, one_ne, a, b]
@[simp] theorem evl_eq : evl F w (Pg.eq x y e v) = if evl F w x = evl F w y then evl F w e else evl F w v := by
  simp only [Pg.eq, evl]
  rcases lt_trichotomy (evl F w x) (evl F w y) with h | h | h
  · rw [if_pos h, if_neg h.ne]
  · simp [h]
  · rw [if_neg h.not_gt, if_pos h, if_neg h.ne']
theorem evl_an (h : evl F w x = ind P) (k : evl F w y = ind Q) : evl F w (an x y) = ind (P ∧ Q) := by
  simp only [an, evl, h, k, L1, L0, lt1, ind]; by_cases p : P <;> by_cases q : Q <;> simp [p, q, one_ne]
theorem evl_sw (h : evl F w e = onum r) : evl F w (sw e) = onum r.swap := by rw [sw, evl_se h]; cases r <;> simp [evl, onum, L0, L1, L2]
theorem onum_sel {a b c : Ordering} : (onum (sel r a b c) : 𝔐.N) = sel r (onum a) (onum b) (onum c) := by cases r <;> rfl
end

section
variable {F : ℕ → 𝔐.N → 𝔐.N} {w : 𝔐.N} {P Q R : Prop} {r r1 r2 r3 : Ordering} {e e' x y v : Pg}
theorem ind_one : (ind P : 𝔐.N) = 1 ↔ P := by unfold ind; split_ifs with h; exacts [iff_of_true rfl h, iff_of_false one_ne.symm h]
-- the values as orderings
theorem on0 : evl F w (.n 0) = onum .lt := L0
theorem on1 : evl F w (.n 1) = onum .eq := L1
theorem on2 : evl F w (.n 2) = onum .gt := L2
open Classical in
theorem onz (h : evl F w x = onum r1) (k : evl F w y = onum r2) : evl F w (z e x y) = onum (if evl F w e = 0 then r1 else r2) := by rw [evl_z, h, k]; split_ifs <;> rfl
open Classical in
theorem onl (h : evl F w x = onum r1) (k : evl F w y = onum r2) : evl F w (.l e e' x y) = onum (if evl F w e < evl F w e' then r1 else r2) := by rw [evl, h, k]; split_ifs <;> rfl
theorem onse (h : evl F w e = onum r) (h1 : evl F w x = onum r1) (h2 : evl F w y = onum r2) (h3 : evl F w v = onum r3) : evl F w (se e x y v) = onum (sel r r1 r2 r3) := by rw [evl_se h, h1, h2, h3]; cases r <;> rfl
theorem og0 : evl Fs w (g 0 x y) = onum (cE (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem og1 : evl Fs w (g 1 x y) = onum (cC (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem og2 : evl Fs w (g 2 x y) = onum (cN (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem og3 : evl Fs w (g 3 x y) = onum (S3 cE (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem og4 : evl Fs w (g 4 x y) = onum (S2 cE (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem og5 : evl Fs w (g 5 x y) = onum (ST cE (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
-- the values as propositions
theorem in0 : evl F w (.n 0) = ind False := by rw [evl, L0, ind, if_neg id]
theorem in1 : evl F w (.n 1) = ind True := by rw [evl, L1, ind, if_pos trivial]
theorem inz (h : evl F w x = ind P) (k : evl F w y = ind Q) : evl F w (z e x y) = ind (evl F w e = 0 ∧ P ∨ evl F w e ≠ 0 ∧ Q) := by rw [evl_z, h, k]; split_ifs with c <;> simp [c]
theorem inq (h : evl F w x = ind P) (k : evl F w y = ind Q) : evl F w (Pg.eq e e' x y) = ind (evl F w e = evl F w e' ∧ P ∨ evl F w e ≠ evl F w e' ∧ Q) := by rw [evl_eq, h, k]; split_ifs with c <;> simp [c]
theorem inl' (h : evl F w x = ind P) (k : evl F w y = ind Q) : evl F w (.l e e' x y) = ind (evl F w e < evl F w e' ∧ P ∨ evl F w e' ≤ evl F w e ∧ Q) := by
  rw [evl, h, k]; split_ifs with c
  · simp [c, not_le.mpr c]
  · simp [c, not_lt.mp c]
theorem inse (h : evl F w e = onum r) (h1 : evl F w x = ind P) (h2 : evl F w y = ind Q) (h3 : evl F w v = ind R) : evl F w (se e x y v) = ind (sel r P Q R) := by rw [evl_se h, h1, h2, h3]; cases r <;> rfl
theorem ig6 : evl Fs w (.f 6 x) = ind (NF (evl Fs w x)) := by simp only [evl, Fs]
theorem ig7 : evl Fs w (g 7 x y) = ind (Below (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem ig8 : evl Fs w (.f 8 x) = ind (Go (evl Fs w x)) := by simp only [evl, Fs]
theorem ig9 : evl Fs w (g 9 x y) = ind (HP (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
theorem ig10 : evl Fs w (g 10 x y) = ind (HS (evl Fs w x) (evl Fs w y)) := by simp only [g, evl, Fs, hd_cons, tl_cons]
end
theorem via_onum {a : 𝔐.N} {r s : Ordering} (h : a = onum r) (k : r = s) : a = onum s := k ▸ h
theorem via_ind {a : 𝔐.N} {P Q : Prop} (h : a = ind P) (k : P ↔ Q) : a = ind Q := propext k ▸ h
/-- Finds the ordering, or the proposition, that is the value of an expression. -/
macro "onu" : tactic => `(tactic| repeat first | exact og0 | exact og1 | exact og2 | exact og3 | exact og4 | exact og5 | exact on0 | exact on1 | exact on2 | apply evl_sw | apply onse | apply onz | apply onl)
macro "inu" : tactic => `(tactic| repeat first | exact ig6 | exact ig7 | exact ig8 | exact ig9 | exact ig10 | exact in0 | exact in1 | with_reducible apply evl_an | with_reducible apply inse (by onu) | with_reducible apply inz | with_reducible apply inq | apply inl')

theorem evl_b3 (u v : Pg) (w : 𝔐.N) : evl Fs w (b3 u v) = onum (S3 cE (evl Fs w u) (evl Fs w v)) := by
  refine via_onum (by unfold b3; onu) ?_
  · simp only [S3, Pg.e3, Pg.o, Pg.x, Pg.at', evl]
    simp only [op, xp, ato, t3]; split_ifs <;> simp_all
theorem evl_b1 (u v : Pg) (w : 𝔐.N) : evl Fs w (b1 u v) = onum (S1 cE (evl Fs w u) (evl Fs w v)) := by
  refine via_onum (by unfold b1; onu) ?_
  · simp only [S1, Pg.e1, evl, t1]
/-- The unfolding of the parts. -/
macro "prt" : tactic => `(tactic| simp only [Pg.e1, Pg.e2, Pg.e3, Pg.o, Pg.x, Pg.at', evl, op, xp, ato, t1, t2, t3, ex, co, re])
/-- **The functions satisfy the equations.** -/
theorem fs_bd (j : ℕ) (w : 𝔐.N) : Fs j w = evl Fs w (bd j) := by
  symm
  match j with
  | 0 =>
    refine via_onum (by simp only [bd]; repeat first | exact evl_b1 _ _ _ | exact og0 | exact og1 | exact og3 | exact og4 | exact on0 | exact on1 | exact on2 | apply evl_sw | apply onse | apply onz | apply onl) ?_
    · rw [cE_def (hd w) (tl w), SE]; prt; split_ifs <;> rfl
  | 1 =>
    refine via_onum (by simp only [bd]; onu) ?_
    · rw [cC_def (hd w) (tl w), SC]; prt; split_ifs <;> rfl
  | 2 =>
    refine via_onum (by simp only [bd]; onu) ?_
    · rw [cN_def (hd w) (tl w)]; simp only [cO]; prt; split_ifs <;> rfl
  | 3 => exact evl_b3 _ _ _
  | 4 =>
    refine via_onum (by simp only [bd]; onu) ?_
    · rw [S2]; prt; split_ifs <;> rfl
  | 5 =>
    refine via_onum (by simp only [bd]; onu) ?_
    · rw [ST]; prt
  | 6 =>
    refine via_ind (by simp only [bd]; inu) ?_
    · rw [nf_iff (x := w)]; prt; simp only [om]; tauto
  | 7 =>
    refine via_ind (by simp only [bd]; inu) ?_
    · rw [Below]; prt; cases cN (hd (tl w)) (hd w) <;> simp [sel] <;> tauto
  | 8 =>
    refine via_ind (by simp only [bd]; inu) ?_
    · rw [go_iff (x := w)]; prt; simp only [tm]; cases ST cE (tl w) w <;> simp [sel] <;> tauto
  | 9 =>
    refine via_ind (by simp only [bd]; inu) ?_
    · rw [hp_iff (u := tl w)]; prt; simp only [mv]; tauto
  | 10 =>
    refine via_ind (by simp only [bd]; inu) ?_
    · rw [hs_iff (s := tl w)]; prt; tauto
  | 11 =>
    refine via_ind (by simp only [bd]; inu) ?_
    · simp only [Vn, vLt, evl, L0]; cases cC (hd w) (tl w) <;> simp [sel] <;> tauto
  | _ + 12 => exact L0

/-! ### Codes of expressions, and the table -/

/-- The code of an expression. -/
def cd : Pg → 𝔐.N
  | .a => cons (L 0) 0 | .n k => cons (L 1) (L k) | .s e => cons (L 2) (cd e) | .p e => cons (L 3) (cd e) | .c e q => cons (L 4) (cons (cd e) (cd q)) | .h e => cons (L 5) (cd e) | .t e => cons (L 6) (cd e)
  | .l x1 x2 x3 x4 => cons (L 7) (cons (cd x1) (cons (cd x2) (cons (cd x3) (cd x4)))) | .f j e => cons (L 8) (cons (L j) (cd e))
theorem cd_inj : ∀ {e e' : Pg}, (cd e : 𝔐.N) = cd e' → e = e' := by
  intro e
  induction e with
  | a => intro e' h; cases e' <;> simp_all [cd, cons_inj, L_inj]
  | n k => intro e' h; cases e' <;> simp_all [cd, cons_inj, L_inj]
  | s e i => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact i h
  | p e i => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact i h
  | h e i => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact i h
  | t e i => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact i h
  | c e q i j => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact ⟨i h.1, j h.2⟩
  | l x1 x2 x3 x4 i1 i2 i3 i4 => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2.1, i4 h.2.2.2⟩
  | f j e i => intro e' h; cases e' <;> simp [cd, cons_inj, L_inj] at h ⊢; exact ⟨h.1, i h.2⟩

theorem fn_ind {P : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : Fn fun v : Fin 1 → 𝔐.N => (ind (P (v 0)) : 𝔐.N) := by classical
  unfold ind; exact .ite h (.const 1) (.const 0)
theorem ofn_S3 : OFn fun v : Fin 2 → 𝔐.N => S3 cE (v 0) (v 1) := by unfold S3; odd [ofn_cE.app2, Fn.op, Fn.xp, Fn.ato]
theorem ofn_S2 : OFn fun v : Fin 2 → 𝔐.N => S2 cE (v 0) (v 1) := by unfold S2; odd [ofn_cE.app2, ofn_S3.app2]
theorem fn_Fs (j : ℕ) : Fn fun v : Fin 1 → 𝔐.N => (Fs j (v 0) : 𝔐.N) := by
  have hp : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => HP (v 0) (v 1) := hp_ex.choose_spec.choose_spec.1
  have hs : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => HS (v 0) (v 1) := hp_ex.choose_spec.choose_spec.2.1
  match j with
  | 0 => exact Fn.onum (ofn_cE.app2 (.hd (.var 0)) (.tl (.var 0)))
  | 1 => exact Fn.onum (ofn_cC.app2 (.hd (.var 0)) (.tl (.var 0)))
  | 2 => exact Fn.onum (ofn_cN.app2 (.hd (.var 0)) (.tl (.var 0)))
  | 3 => exact Fn.onum (ofn_S3.app2 (.hd (.var 0)) (.tl (.var 0)))
  | 4 => exact Fn.onum (ofn_S2.app2 (.hd (.var 0)) (.tl (.var 0)))
  | 5 => exact Fn.onum (ofn_ST.app2 (.hd (.var 0)) (.tl (.var 0)))
  | 6 => exact fn_ind sig_nf
  | 7 => exact fn_ind (P := fun x => Below (hd x) (tl x)) (sig_below.ap2 (.hd (.var 0)) (.tl (.var 0)))
  | 8 => exact fn_ind sig_go
  | 9 => exact fn_ind (P := fun x => HP (hd x) (tl x)) (hp.ap2 (.hd (.var 0)) (.tl (.var 0)))
  | 10 => exact fn_ind (P := fun x => HS (hd x) (tl x)) (hs.ap2 (.hd (.var 0)) (.tl (.var 0)))
  | 11 => exact fn_ind (P := fun x => Vn (hd x) ∧ Vn (tl x) ∧ vLt (hd x) (tl x)) (by tdd [sig_vn.ap1, sig_vLt.ap2])
  | _ + 12 => exact .const 0
theorem fn_evl (e : Pg) : Fn fun v : Fin 1 → 𝔐.N => (evl Fs (v 0) e : 𝔐.N) := by
  induction e with
  | a => exact .var 0
  | n k => exact .const _
  | s e h => simp only [evl]; tdd [h]
  | p e h => simp only [evl]; tdd [h]
  | h e h => simp only [evl]; tdd [h]
  | t e h => simp only [evl]; tdd [h]
  | c e q h k => simp only [evl]; tdd [h, k]
  | l x1 x2 x3 x4 h1 h2 h3 h4 => simp only [evl]; tdd [h1, h2, h3, h4]
  | f j e h => simp only [evl]; exact (fn_Fs j).app1 h

open Classical in
/-- The table of a list of expressions. -/
noncomputable def tbl : List Pg → 𝔐.N → 𝔐.N
  | [], _ => 0 | e :: es, y => if hd y = cd e then evl Fs (tl y) e else tbl es y
theorem fn_tbl (l : List Pg) : Fn fun v : Fin 1 → 𝔐.N => (tbl l (v 0) : 𝔐.N) := by
  induction l with
  | nil => exact .const 0
  | cons e l h => classical exact Fn.ite (by tdd : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => hd (v 0) = cd e) ((fn_evl e).app1 (F := fun x => evl Fs x e) (.tl (.var 0))) h
theorem tbl_cd {l : List Pg} {e : Pg} (h : e ∈ l) (x : 𝔐.N) : tbl l (cons (cd e) x) = evl Fs x e := by
  induction l with
  | nil => simp at h
  | cons q l i =>
    rw [tbl, hd_cons, tl_cons]
    split_ifs with c
    · rw [cd_inj c]
    · exact i ((List.mem_cons.mp h).resolve_left fun k => c (by rw [k]))
/-- **The expressions that occur in the bodies.** -/
def pgs : List Pg := (List.range 12).flatMap fun j => sub (bd j)
theorem bd_mem {j : ℕ} (h : j < 12) : bd j ∈ pgs := List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h, mem_sub _⟩
/-- **The table.** -/
noncomputable def tab (p : 𝔐.N) : 𝔐.N := tbl pgs p
theorem fn_tab : Fn fun v : Fin 1 → 𝔐.N => (tab (v 0) : 𝔐.N) := fn_tbl pgs
theorem tt_ne {x : 𝔐.N} : x + (1 + 1) ≠ 1 := by rw [← add_assoc]; exact fun h => absurd (succ_inj _ _ (h.trans (zero_add _).symm)) (succ_ne_zero _)
theorem tab_cd {e : Pg} (h : e ∈ pgs) (x : 𝔐.N) : tab (cons (cd e) x) = evl Fs x e := tbl_cd h x
/-- **What the last function says.** -/
theorem tab_lt (x y : 𝔐.N) : tab (cons (cd (bd 11)) (cons x y)) = ind (Vn x ∧ Vn y ∧ vLt x y) := by rw [tab_cd (bd_mem (by norm_num)), ← fs_bd]; simp only [Fs, hd_cons, tl_cons]
end LogicUnity.CrossRepo.WeakBase.Ras
