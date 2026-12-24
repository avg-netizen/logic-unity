import FinTree

/-!
# WEAK BASE, finite objects: the comparator in every model of RCA₀

* `OFn F`: F is a function of the model with values <, ≡, > (the type `Ordering`); `sel r a b c` = a, b, c for r = <, ≡, >.
* Notations below ε₀ as numbers: 0, or `cons e (cons n r)` for ω^e·n + r. `cN a b`: the comparison, by its clauses (`cN_def`).
* Expressions as numbers: 0 is the seed, `mv n p q c` = `cons n (cons p (cons q c))` the move ⟨n;p,q;c⟩. Sums: 0 is the empty sum, `tm o e s` = `cons (cons o e) s`, with o = 0 for "none" and o = a + 1 for the atom a.
  Each number is an expression and a sum (through its parts); so there is no condition "u is a code".
* `cE u v`, `cC c d`: the comparator on expressions and on sums, with the scans `s1`, `s2`, `s3`. `cE_def`, `cC_def` are the clauses of the paper proof (section 2), without fuel.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Functions with values <, ≡, > -/

/-- a, b, c for r = <, ≡, >. -/
def sel {A : Type*} (r : Ordering) (a b c : A) : A := match r with | .lt => a | .eq => b | .gt => c
@[simp, grind =] theorem sel_lt {A : Type*} (a b c : A) : sel .lt a b c = a := rfl
@[simp, grind =] theorem sel_eq {A : Type*} (a b c : A) : sel .eq a b c = b := rfl
@[simp, grind =] theorem sel_gt {A : Type*} (a b c : A) : sel .gt a b c = c := rfl

/-- The value as a number. -/
def onum (r : Ordering) : 𝔐.N := sel r 0 1 (1 + 1)
open Classical in
noncomputable def ofnum (x : 𝔐.N) : Ordering := if x = 0 then .lt else if x = 1 then .eq else .gt
theorem one_ne : (1 : 𝔐.N) ≠ 0 := fun h => succ_ne_zero (0 : 𝔐.N) (by rw [zero_add]; exact h)
@[simp] theorem ofnum_onum (r : Ordering) : ofnum (onum r : 𝔐.N) = r := by
  have a : (1 + 1 : 𝔐.N) ≠ 0 := succ_ne_zero _
  have b : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (𝔐 := 𝔐) (succ_inj _ _ (h.trans (zero_add _).symm))
  cases r <;> simp [ofnum, onum, one_ne, a, b]

/-- A function of the model with values in `Ordering`. -/
structure OFn (F : (Fin n → 𝔐.N) → Ordering) : Prop where
  sig : ∀ r, Sig0 𝔐 fun v => F v = r

theorem sig_const (p : Prop) : Sig0 𝔐 fun _ : Fin n → 𝔐.N => p := by
  by_cases h : p
  · exact (Sig0.eq (.const 0) (.const 0)).of_iff fun _ => iff_of_true h rfl
  · exact (Sig0.eq (.const 0) (.const 0)).not.of_iff fun _ => iff_of_false h fun k => k rfl

namespace OFn
variable {F G H K : (Fin n → 𝔐.N) → Ordering}
theorem const (r : Ordering) : OFn fun _ : Fin n → 𝔐.N => r := ⟨fun _ => sig_const _⟩
theorem sel (h : OFn F) (a : OFn G) (b : OFn H) (c : OFn K) : OFn fun v => sel (F v) (G v) (H v) (K v) :=
  ⟨fun r => (((h.sig .lt).and (a.sig r)).or (((h.sig .eq).and (b.sig r)).or ((h.sig .gt).and (c.sig r)))).of_iff fun v => by cases F v <;> simp⟩
theorem swap (h : OFn F) : OFn fun v => (F v).swap := (h.sel (.const .gt) (.const .eq) (.const .lt)).1 |> fun k => ⟨fun r => (k r).of_iff fun v => by cases F v <;> simp⟩
theorem ite {P : (Fin n → 𝔐.N) → Prop} [∀ v, Decidable (P v)] (p : Sig0 𝔐 P) (h : OFn F) (k : OFn G) : OFn fun v => if P v then F v else G v :=
  ⟨fun r => ((p.and (h.sig r)).or (p.not.and (k.sig r))).of_iff fun v => by split_ifs with c <;> simp [c]⟩
theorem eqO (h : OFn F) (k : OFn G) : Sig0 𝔐 fun v => F v = G v :=
  (((h.sig .lt).and (k.sig .lt)).or (((h.sig .eq).and (k.sig .eq)).or ((h.sig .gt).and (k.sig .gt)))).of_iff fun v => by cases F v <;> cases G v <;> simp
theorem ofnum {A : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn A) : OFn fun v => ofnum (A v) := .ite (Fn.eqF h (.const 0)) (.const _) (.ite (Fn.eqF h (.const 1)) (.const _) (.const _))
theorem up (h : OFn F) : OFn fun w : Fin (n+1) → 𝔐.N => F fun i => w i.succ := ⟨fun r => (h.sig r).up⟩
theorem app2 {F : 𝔐.N → 𝔐.N → Ordering} (k : OFn fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) : OFn fun v => F (a v) (b v) :=
  ⟨fun r => Sig0.ap2 (P := fun x y => F x y = r) (k.sig r) ha hb⟩
end OFn
theorem Fn.onum {F : (Fin n → 𝔐.N) → Ordering} (h : OFn F) : Fn fun v => (onum (F v) : 𝔐.N) := by
  refine ⟨((h.up.sig .lt).and (Fn.eqF (.var 0) (.const 0)) |>.or (((h.up.sig .eq).and (Fn.eqF (.var 0) (.const 1))).or ((h.up.sig .gt).and (Fn.eqF (.var 0) (.const (1 + 1)))))).of_iff fun w => ?_⟩
  cases F fun i => w i.succ <;> simp [WeakBase.onum]

/-- `tdd` with functions with values <, ≡, >. -/
syntax "odd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| odd) => `(tactic| tdd [OFn.const, OFn.sel, OFn.swap, OFn.ite, OFn.eqO, OFn.ofnum, Fn.onum])
  | `(tactic| odd [$ts,*]) => `(tactic| tdd [OFn.const, OFn.sel, OFn.swap, OFn.ite, OFn.eqO, OFn.ofnum, Fn.onum, $ts,*])

/-! ### Induction on sums of codes -/

theorem ind_sum2 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (s : ∀ x y, (∀ x' y', x' + y' < x + y → R x' y') → R x y) (x y : 𝔐.N) : R x y :=
  strong3 (R := fun k x y => x + y = k → R x y) (by rdd [h.ap2]) (fun k ih x y e => s x y fun x' y' l => ih _ (e ▸ l) x' y' rfl) _ x y rfl
theorem ind_sum3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (s : ∀ x y z, (∀ x' y' z', x' + y' + z' < x + y + z → R x' y' z') → R x y z) (x y z : 𝔐.N) :
    R x y z := by
  have := strong3 (R := fun k x p => x + fst p + snd p = k → R x (fst p) (snd p)) (by rdd [h.ap3]) (fun k ih x p e => s x _ _ fun x' y' z' l => by
    have := ih _ (e ▸ l) x' (pair y' z'); rw [fst_pair, snd_pair] at this; exact this rfl) (x + y + z) x (pair y z)
  rw [fst_pair, snd_pair] at this; exact this rfl

/-! ### Numbers and notations -/

open Classical in
/-- The comparison of numbers. -/
noncomputable def cO (x y : 𝔐.N) : Ordering := if x < y then .lt else if y < x then .gt else .eq
theorem ofn_cO : OFn fun v : Fin 2 → 𝔐.N => cO (v 0) (v 1) := by unfold cO; odd

open Classical in
theorem cN_ex : ∃ N : 𝔐.N → 𝔐.N → Ordering, OFn (fun v : Fin 2 → 𝔐.N => N (v 0) (v 1)) ∧
    ∀ a b, N a b = if a = 0 then (if b = 0 then .eq else .lt) else if b = 0 then .gt else sel (N (hd a) (hd b)) .lt (sel (cO (hd (tl a)) (hd (tl b))) .lt (N (tl (tl a)) (tl (tl b))) .gt) .gt := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a b w => onum (if a = 0 then (if b = 0 then .eq else .lt) else if b = 0 then .gt else
    sel (ofnum (ent w (pair (hd a) (hd b)))) .lt (sel (cO (hd (tl a)) (hd (tl b))) .lt (ofnum (ent w (pair (tl (tl a)) (tl (tl b))))) .gt) .gt)) (by odd [ofn_cO.app2])
  refine ⟨fun a b => ofnum (F a b), by odd [hF.app2], fun a b => ?_⟩
  obtain ⟨w, hw, val⟩ := e a b
  beta_reduce
  rw [hw, ofnum_onum]
  split_ifs with h k k
  · rfl
  · rfl
  · rfl
  · rw [val _ _ (add_lt_add (hd_lt h) (hd_lt k)), val _ _ (add_lt_add ((tl_le _).trans_lt (tl_lt h)) ((tl_le _).trans_lt (tl_lt k)))]

/-- **The comparison of notations.** -/
noncomputable def cN (a b : 𝔐.N) : Ordering := cN_ex.choose a b
theorem ofn_cN : OFn fun v : Fin 2 → 𝔐.N => cN (v 0) (v 1) := cN_ex.choose_spec.1
open Classical in
theorem cN_def (a b : 𝔐.N) : cN a b = if a = 0 then (if b = 0 then .eq else .lt) else if b = 0 then .gt else
    sel (cN (hd a) (hd b)) .lt (sel (cO (hd (tl a)) (hd (tl b))) .lt (cN (tl (tl a)) (tl (tl b))) .gt) .gt := cN_ex.choose_spec.2 a b

/-! ### Expressions and sums -/

/-- The move ⟨n; p, q; c⟩. Its parts are `hd`, `t1`, `t2`, `t3`. -/
def mv (n p q c : 𝔐.N) : 𝔐.N := cons n (cons p (cons q c))
/-- The sum with the first term (o,e) and the rest s. -/
def tm (o e s : 𝔐.N) : 𝔐.N := cons (cons o e) s
/-- The first atom (0: none; a+1: the atom a) and the first exponent of a sum. -/
noncomputable def op (c : 𝔐.N) : 𝔐.N := hd (hd c)
noncomputable def xp (c : 𝔐.N) : 𝔐.N := tl (hd c)
/-- The first atom as an expression. -/
noncomputable def ato (c : 𝔐.N) : 𝔐.N := pd (op c)

section
variable (n p q c o e s : 𝔐.N)
@[simp] theorem hd_mv : hd (mv n p q c) = n := by simp [mv]
@[simp] theorem t1_mv : t1 (mv n p q c) = p := by simp [mv, t1]
@[simp] theorem t2_mv : t2 (mv n p q c) = q := by simp [mv, t2]
@[simp] theorem t3_mv : t3 (mv n p q c) = c := by simp [mv, t3]
@[simp] theorem mv_ne : mv n p q c ≠ 0 := cons_ne _ _
@[simp] theorem tm_ne : tm o e s ≠ 0 := cons_ne _ _
@[simp] theorem op_tm : op (tm o e s) = o := by simp [op, tm]
@[simp] theorem xp_tm : xp (tm o e s) = e := by simp [xp, tm]
@[simp] theorem tl_tm : tl (tm o e s) = s := by simp [tm]
@[simp] theorem ato_tm : ato (tm o e s) = pd o := by simp [ato]
end
theorem pd_le (x : 𝔐.N) : pd x ≤ x := by
  by_cases h : x = 0
  · rw [h, pd_zero]
  · exact (pd_lt h).le
theorem ato_le (c : 𝔐.N) : ato c ≤ c := (pd_le _).trans ((hd_le _).trans (hd_le _))
theorem ato_lt {c : 𝔐.N} (h : c ≠ 0) : ato c < c := (pd_le _).trans_lt ((hd_le _).trans_lt (hd_lt h))
theorem ato3_lt {u : 𝔐.N} (h : u ≠ 0) : ato (t3 u) < u := (ato_le _).trans_lt (t3_lt h)

namespace Fn
variable {F : (Fin n → 𝔐.N) → 𝔐.N}
theorem op (h : Fn F) : Fn fun v => op (F v) := h.hd.hd
theorem xp (h : Fn F) : Fn fun v => xp (F v) := h.hd.tl
theorem ato (h : Fn F) : Fn fun v => ato (F v) := h.op.pd
end Fn

section
variable (E C : 𝔐.N → 𝔐.N → Ordering)
open Classical in
/-- The scan of the sum of the move u against x, for a comparison E. -/
noncomputable def S3 (u x : 𝔐.N) : Ordering := if t3 u = 0 ∨ op (t3 u) = 0 then .lt else sel (E (ato (t3 u)) x) .lt (if xp (t3 u) = 0 ∧ tl (t3 u) = 0 then .eq else .gt) .gt
open Classical in
noncomputable def S2 (u x : 𝔐.N) : Ordering := sel (E (t2 u) x) (S3 E u x) (if t3 u = 0 then .eq else .gt) .gt
noncomputable def S1 (u x : 𝔐.N) : Ordering := sel (E (t1 u) x) (S2 E u x) .gt .gt
open Classical in
/-- The clauses for expressions. -/
noncomputable def SE (u v : 𝔐.N) : Ordering :=
  if u = 0 then (if v = 0 then .eq else .lt) else if v = 0 then .gt else if hd u < hd v then S1 E u v else if hd v < hd u then (S1 E v u).swap else
    sel (E (t1 u) (t1 v)) (S2 E u v) (sel (E (t2 u) (t2 v)) (S3 E u v) (C (t3 u) (t3 v)) (S3 E v u).swap) (S2 E v u).swap
open Classical in
/-- The clauses for terms. -/
noncomputable def ST (c d : 𝔐.N) : Ordering :=
  if op c = 0 then (if op d = 0 then cN (xp c) (xp d) else .lt) else if op d = 0 then .gt else sel (E (ato c) (ato d)) .lt (cN (xp c) (xp d)) .gt
open Classical in
/-- The clauses for sums. -/
noncomputable def SC (c d : 𝔐.N) : Ordering := if c = 0 then (if d = 0 then .eq else .lt) else if d = 0 then .gt else sel (ST E c d) .lt (C (tl c) (tl d)) .gt
end

theorem S_congr {E E' C C' : 𝔐.N → 𝔐.N → Ordering} {u v : 𝔐.N} (h : ∀ a b, a + b < u + v → E a b = E' a b) (k : ∀ a b, a + b < u + v → C a b = C' a b) :
    SE E C u v = SE E' C' u v ∧ SC E C u v = SC E' C' u v := by
  by_cases u0 : u = 0
  · simp only [SE, SC, if_pos u0, and_self]
  by_cases v0 : v = 0
  · simp only [SE, SC, if_neg u0, if_pos v0, and_self]
  have L {a : 𝔐.N} (l : a < u) : E a v = E' a v := h _ _ (add_lt_add_left l v)
  have L' {a : 𝔐.N} (l : a < v) : E a u = E' a u := h _ _ (by rw [add_comm u v]; exact add_lt_add_left l u)
  have M {a b : 𝔐.N} (l : a < u) (l' : b < v) : E a b = E' a b := h _ _ (add_lt_add l l')
  constructor
  · simp only [SE, S1, S2, S3, L (t1_lt u0), L (t2_lt u0), L (ato3_lt u0), L' (t1_lt v0), L' (t2_lt v0), L' (ato3_lt v0), M (t1_lt u0) (t1_lt v0), M (t2_lt u0) (t2_lt v0),
      k _ _ (add_lt_add (t3_lt u0) (t3_lt v0))]
  · simp only [SC, ST, M (ato_lt u0) (ato_lt v0), k _ _ (add_lt_add (tl_lt u0) (tl_lt v0))]

theorem cmp_ex : ∃ E C : 𝔐.N → 𝔐.N → Ordering, OFn (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧ OFn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧
    ∀ u v, E u v = SE E C u v ∧ C u v = SC E C u v := by
  let e (w a b : 𝔐.N) : Ordering := ofnum (fst (ent w (pair a b)))
  let c (w a b : 𝔐.N) : Ordering := ofnum (snd (ent w (pair a b)))
  obtain ⟨F, hF, eq⟩ := rec_sum (𝔐 := 𝔐) (H := fun u v w => pair (onum (SE (e w) (c w) u v)) (onum (SC (e w) (c w) u v)))
    (by simp only [SE, SC, ST, S1, S2, S3, e, c]; odd [ofn_cN.app2, Fn.op, Fn.xp, Fn.ato])
  refine ⟨fun a b => ofnum (fst (F a b)), fun a b => ofnum (snd (F a b)), by odd [hF.app2], by odd [hF.app2], fun u v => ?_⟩
  obtain ⟨w, hw, val⟩ := eq u v
  have := S_congr (E := e w) (E' := fun a b => ofnum (fst (F a b))) (C := c w) (C' := fun a b => ofnum (snd (F a b))) (u := u) (v := v) (fun a b l => by simp only [e, val a b l]) (fun a b l => by simp only [c, val a b l])
  beta_reduce
  rw [← this.1, ← this.2, hw, fst_pair, snd_pair, ofnum_onum, ofnum_onum]
  exact ⟨rfl, rfl⟩

/-- **The comparator on expressions.** -/
noncomputable def cE (u v : 𝔐.N) : Ordering := cmp_ex.choose u v
/-- **The comparator on sums.** -/
noncomputable def cC (c d : 𝔐.N) : Ordering := cmp_ex.choose_spec.choose c d
theorem ofn_cE : OFn fun v : Fin 2 → 𝔐.N => cE (v 0) (v 1) := cmp_ex.choose_spec.choose_spec.1
theorem ofn_cC : OFn fun v : Fin 2 → 𝔐.N => cC (v 0) (v 1) := cmp_ex.choose_spec.choose_spec.2.1
/-- **The clauses, without fuel.** -/
theorem cE_def (u v : 𝔐.N) : cE u v = SE cE cC u v := (cmp_ex.choose_spec.choose_spec.2.2 u v).1
theorem cC_def (u v : 𝔐.N) : cC u v = SC cE cC u v := (cmp_ex.choose_spec.choose_spec.2.2 u v).2

/-- The scans of the paper proof. -/
noncomputable abbrev s3 (u x : 𝔐.N) : Ordering := S3 cE u x
noncomputable abbrev s2 (u x : 𝔐.N) : Ordering := S2 cE u x
noncomputable abbrev s1 (u x : 𝔐.N) : Ordering := S1 cE u x
theorem ofn_s1 : OFn fun v : Fin 2 → 𝔐.N => s1 (v 0) (v 1) := by simp only [s1, S1, S2, S3]; odd [ofn_cE.app2, Fn.op, Fn.xp, Fn.ato]

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.cE_def
