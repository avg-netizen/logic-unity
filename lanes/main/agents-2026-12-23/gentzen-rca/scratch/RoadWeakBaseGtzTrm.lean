import LogicUnity.CrossRepo.RoadWeakBaseLoeMap

/-!
# WEAK BASE, the system PAT: terms and formulas as codes, in every model of RCA₀

* `nd j x y`: the node with label j and two parts. Terms: `cst n` (a constant for the number n; PAT itself has only 0 = `cst 0`), `fv a` (free variable), `bv i` (bound variable, de Bruijn), `Sc t`, `Ad s t`, `Mu s t`.
  Formulas: `Eq' s t`, `Ne' s t`, `An A B`, `Or' A B`, `Al F`, `Ex' F`.
* `sub_ex`: recursion on such codes, with a number that grows by one below a quantifier. From it: `ins t k x`, the term t in place of the bound variable k; `ev ρ x`, x with the values of ρ for the free variables and closed
  terms replaced by their values; `num n k x`, the number n in place of the bound variable k in such an evaluated formula. `ng`: negation. `rk`: the rank. `oc a x`: the free variable a occurs in x.
* The laws, for all numbers x: `ev_ins`, `ev_upd`, `ev_ng`, `num_ng`, `rk_ev`, `rk_num`, `rk_ng`.
* `Tm k t`: t is a term of PAT with bound variables below k; `ev_tm`: closed terms have a value. `Tru`, `Fls`: true and false closed equations and inequations.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Labels and nodes -/

/-- The number j of the model, for a label j. -/
def L (j : ℕ) : 𝔐.N := (j : 𝔐.N)
theorem L_lt : ∀ (j : ℕ) (d : ℕ), (L j : 𝔐.N) < L (j + d + 1)
  | j, 0 => by change (j : 𝔐.N) < ((j + 0 + 1 : ℕ) : 𝔐.N); rw [Nat.cast_add, Nat.cast_one]; exact lt_succ_self _
  | j, d+1 => (L_lt j d).trans (by change ((j + d + 1 : ℕ) : 𝔐.N) < ((j + (d + 1) + 1 : ℕ) : 𝔐.N); rw [Nat.cast_add (j + (d + 1)), Nat.cast_one]; exact lt_succ_self _)
@[simp] theorem L_inj {i j : ℕ} : (L i : 𝔐.N) = L j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy i j with l | l | l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l; exact absurd h (L_lt i d).ne
  · exact l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l; exact absurd h (L_lt j d).ne'

/-- The node with label j and the parts x, y. -/
def nd (j : ℕ) (x y : 𝔐.N) : 𝔐.N := cons (L j) (cons x y)
/-- The two parts. -/
noncomputable def p1 (x : 𝔐.N) : 𝔐.N := hd (tl x)
noncomputable def p2 (x : 𝔐.N) : 𝔐.N := tl (tl x)
section
variable (j : ℕ) (x y : 𝔐.N)
@[simp] theorem hd_nd : hd (nd j x y) = L j := hd_cons _ _
@[simp] theorem p1_nd : p1 (nd j x y) = x := by simp [p1, nd]
@[simp] theorem p2_nd : p2 (nd j x y) = y := by simp [p2, nd]
@[simp] theorem nd_ne : nd j x y ≠ 0 := cons_ne _ _
end
@[simp] theorem nd_inj {i j : ℕ} {x y x' y' : 𝔐.N} : nd i x y = nd j x' y' ↔ i = j ∧ x = x' ∧ y = y' := by simp only [nd, cons_inj, L_inj]
theorem p1_lt {x : 𝔐.N} (h : x ≠ 0) : p1 x < x := (hd_le _).trans_lt (tl_lt h)
theorem p2_lt {x : 𝔐.N} (h : x ≠ 0) : p2 x < x := (tl_le _).trans_lt (tl_lt h)
namespace _root_.LogicUnity.CrossRepo.WeakBase.Fn
variable {F G : (Fin n → 𝔐.N) → 𝔐.N}
theorem nd (j : ℕ) (h : Fn F) (k : Fn G) : Fn fun v => Gtz.nd j (F v) (G v) := .cons (.const _) (.cons h k)
theorem p1 (h : Fn F) : Fn fun v => Gtz.p1 (F v) := h.tl.hd
theorem p2 (h : Fn F) : Fn fun v => Gtz.p2 (F v) := h.tl.tl
end _root_.LogicUnity.CrossRepo.WeakBase.Fn

/-- `odd` with the functions on nodes. -/
syntax "gdd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| gdd) => `(tactic| rdd [Fn.p1, Fn.p2, Fn.nd, Fn.hd, Fn.tl, Fn.cons, Fn.pd])
  | `(tactic| gdd [$ts,*]) => `(tactic| rdd [$ts,*, Fn.p1, Fn.p2, Fn.nd, Fn.hd, Fn.tl, Fn.cons, Fn.pd])

/-! ### Terms and formulas -/

abbrev cst (n : 𝔐.N) : 𝔐.N := nd 0 n 0
abbrev fv (a : 𝔐.N) : 𝔐.N := nd 1 a 0
abbrev bv (i : 𝔐.N) : 𝔐.N := nd 2 i 0
abbrev Sc (t : 𝔐.N) : 𝔐.N := nd 3 t 0
abbrev Ad (s t : 𝔐.N) : 𝔐.N := nd 4 s t
abbrev Mu (s t : 𝔐.N) : 𝔐.N := nd 5 s t
abbrev Eq' (s t : 𝔐.N) : 𝔐.N := nd 6 s t
abbrev Ne' (s t : 𝔐.N) : 𝔐.N := nd 7 s t
abbrev An (A B : 𝔐.N) : 𝔐.N := nd 8 A B
abbrev Or' (A B : 𝔐.N) : 𝔐.N := nd 9 A B
abbrev Al (F : 𝔐.N) : 𝔐.N := nd 10 F 0
abbrev Ex' (F : 𝔐.N) : 𝔐.N := nd 11 F 0

/-- The label l is one of the numbers from 3 to 9: the parts are read with the same bound variables. -/
def Bin (l : 𝔐.N) : Prop := l = L 3 ∨ l = L 4 ∨ l = L 5 ∨ l = L 6 ∨ l = L 7 ∨ l = L 8 ∨ l = L 9
/-- The label l is 10 or 11: a quantifier. -/
def Qu (l : 𝔐.N) : Prop := l = L 10 ∨ l = L 11
/-- The label l is 0, 1 or 2. -/
def Lf (l : 𝔐.N) : Prop := l = L 0 ∨ l = L 1 ∨ l = L 2
section
variable {F : (Fin n → 𝔐.N) → 𝔐.N}
theorem sig_bin (h : Fn F) : Sig0 𝔐 fun v => Bin (F v) := by unfold Bin; gdd
theorem sig_qu (h : Fn F) : Sig0 𝔐 fun v => Qu (F v) := by unfold Qu; gdd
theorem sig_lf (h : Fn F) : Sig0 𝔐 fun v => Lf (F v) := by unfold Lf; gdd
end
theorem Bin.nlf {l : 𝔐.N} (h : Bin l) : ¬ Lf l := by unfold Lf; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem Qu.nlf {l : 𝔐.N} (h : Qu l) : ¬ Lf l := by unfold Lf; rcases h with rfl | rfl <;> simp
theorem Qu.nbin {l : 𝔐.N} (h : Qu l) : ¬ Bin l := by unfold Bin; rcases h with rfl | rfl <;> simp

theorem one_le {x : 𝔐.N} (h : x ≠ 0) : 1 ≤ x := by rcases zero_or_succ x with e | ⟨y, rfl⟩; exacts [absurd e h, le_add_self]
open Classical in
/-- **Recursion on terms and formulas**: G on leaves, M at the inner nodes; the number k grows by one below a quantifier. -/
theorem sub_ex {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {M : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)) (hM : Fn fun v : Fin 3 → 𝔐.N => M (v 0) (v 1) (v 2)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧ ∀ q k x, F q k x =
      if x = 0 then 0 else if Lf (hd x) then G q k x else if Bin (hd x) then M (hd x) (F q k (p1 x)) (F q k (p2 x)) else if Qu (hd x) then M (hd x) (F q (k + 1) (p1 x)) 0 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun q k x s => if x = 0 then 0 else if Lf (hd x) then G q k x else
    if Bin (hd x) then M (hd x) (ent s (pair q (pair k (p1 x)))) (ent s (pair q (pair k (p2 x)))) else if Qu (hd x) then M (hd x) (ent s (pair q (pair (k + 1) (p1 x)))) 0 else 0) (by gdd [sig_lf, sig_bin, sig_qu, hG.app3, hM.app3])
  refine ⟨F, hF, fun q k x => ?_⟩
  obtain ⟨s, h, val⟩ := e q k x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  have o : k + 1 ≤ k + x := add_le_add_right (one_le x0) k
  rw [val _ _ le_self_add (p1_lt x0), val _ _ le_self_add (p2_lt x0), val _ _ o (p1_lt x0)]

/-- The node with label l. -/
def ndN (l x y : 𝔐.N) : 𝔐.N := cons l (cons x y)
@[simp] theorem ndN_L (j : ℕ) (x y : 𝔐.N) : ndN (L j) x y = nd j x y := rfl
open Classical in
/-- The node with label l, where a term S t, s + t, s·t of constants is replaced by its value. -/
noncomputable def mk (l x y : 𝔐.N) : 𝔐.N :=
  if l = L 3 ∧ x = cst (p1 x) then cst (p1 x + 1) else if l = L 4 ∧ x = cst (p1 x) ∧ y = cst (p1 y) then cst (p1 x + p1 y)
  else if l = L 5 ∧ x = cst (p1 x) ∧ y = cst (p1 y) then cst (p1 x * p1 y) else ndN l x y
theorem fn_ndN : Fn fun v : Fin 3 → 𝔐.N => ndN (v 0) (v 1) (v 2) := by unfold ndN; gdd
theorem fn_mk : Fn fun v : Fin 3 → 𝔐.N => mk (v 0) (v 1) (v 2) := by unfold mk cst; gdd [fn_ndN.app3]

/-! ### Assignments -/

/-- The assignment ρ with the value m at a. -/
def upd (ρ a m : 𝔐.N) : 𝔐.N := cons (pair a m) ρ
open Classical in
theorem get_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ ρ a, F ρ a = if ρ = 0 then 0 else if fst (hd ρ) = a then snd (hd ρ) else F (tl ρ) a := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun ρ a s => if ρ = 0 then 0 else if fst (hd ρ) = a then snd (hd ρ) else ent s (pair (tl ρ) a)) (by gdd)
  refine ⟨F, hF, fun ρ a => ?_⟩
  obtain ⟨s, h, val⟩ := e ρ a
  rw [h]; split_ifs with h
  · rfl
  · rfl
  · rw [val _ _ (add_lt_add_left (tl_lt h) a)]
/-- The value of the assignment ρ at a. -/
noncomputable def get (ρ a : 𝔐.N) : 𝔐.N := get_ex.choose ρ a
theorem fn_get : Fn fun v : Fin 2 → 𝔐.N => get (v 0) (v 1) := get_ex.choose_spec.1
theorem get_same (ρ a m : 𝔐.N) : get (upd ρ a m) a = m := by rw [get, get_ex.choose_spec.2, upd, if_neg (cons_ne _ _), hd_cons, fst_pair, if_pos rfl, snd_pair]
theorem get_other {ρ a b m : 𝔐.N} (h : a ≠ b) : get (upd ρ a m) b = get ρ b := by
  rw [get, get_ex.choose_spec.2, upd, if_neg (cons_ne _ _), hd_cons, fst_pair, if_neg h, tl_cons]; rfl

/-! ### The operations -/

section
open Classical
/-- What the three operations do at a leaf. -/
noncomputable def insG (t k x : 𝔐.N) : 𝔐.N := if hd x = L 2 ∧ p1 x = k then t else x
noncomputable def evG (ρ x : 𝔐.N) : 𝔐.N := if hd x = L 0 then cst (p1 x) else if hd x = L 1 then cst (get ρ (p1 x)) else bv (p1 x)
noncomputable def numG (n k x : 𝔐.N) : 𝔐.N := if hd x = L 2 ∧ p1 x = k then cst n else x
theorem fn_insG : Fn fun v : Fin 3 → 𝔐.N => insG (v 0) (v 1) (v 2) := by unfold insG; gdd
theorem fn_evG : Fn fun v : Fin 2 → 𝔐.N => evG (v 0) (v 1) := by unfold evG cst bv; gdd [fn_get.app2]
/-- The same with a number that is not used. -/
noncomputable def evL (ρ _k x : 𝔐.N) : 𝔐.N := evG ρ x
theorem fn_evL : Fn fun v : Fin 3 → 𝔐.N => evL (v 0) (v 1) (v 2) := fn_evG.app2 (.var 0) (.var 2)
theorem fn_numG : Fn fun v : Fin 3 → 𝔐.N => numG (v 0) (v 1) (v 2) := by unfold numG cst; gdd
end
/-- **The operation with G at the leaves and M at the inner nodes.** -/
noncomputable def sbR {G M : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)) (hM : Fn fun v : Fin 3 → 𝔐.N => M (v 0) (v 1) (v 2)) : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N := (sub_ex hG hM).choose
section
variable {G M : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)} {hM : Fn fun v : Fin 3 → 𝔐.N => M (v 0) (v 1) (v 2)} {q k x : 𝔐.N}
theorem fn_sbR : Fn fun v : Fin 3 → 𝔐.N => sbR hG hM (v 0) (v 1) (v 2) := (sub_ex hG hM).choose_spec.1
theorem sbR_zero : sbR hG hM q k 0 = 0 := by rw [sbR, (sub_ex hG hM).choose_spec.2, if_pos rfl]
theorem sbR_lf (x0 : x ≠ 0) (h : Lf (hd x)) : sbR hG hM q k x = G q k x := by rw [sbR, (sub_ex hG hM).choose_spec.2, if_neg x0, if_pos h]
theorem sbR_bin (x0 : x ≠ 0) (h : Bin (hd x)) : sbR hG hM q k x = M (hd x) (sbR hG hM q k (p1 x)) (sbR hG hM q k (p2 x)) := by
  conv_lhs => rw [sbR, (sub_ex hG hM).choose_spec.2, if_neg x0, if_neg h.nlf, if_pos h]
  rfl
theorem sbR_qu (x0 : x ≠ 0) (h : Qu (hd x)) : sbR hG hM q k x = M (hd x) (sbR hG hM q (k + 1) (p1 x)) 0 := by
  conv_lhs => rw [sbR, (sub_ex hG hM).choose_spec.2, if_neg x0, if_neg h.nlf, if_neg h.nbin, if_pos h]
  rfl
theorem sbR_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : sbR hG hM q k x = 0 := by
  rw [sbR, (sub_ex hG hM).choose_spec.2, if_neg h, if_neg h', if_neg h'']; split_ifs <;> rfl
end
/-- **Induction on codes**, with a number that may grow: 0, leaves, the two kinds of nodes, other numbers. -/
theorem sb_ind {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (z : ∀ k, R 0 k) (lf : ∀ x k, x ≠ 0 → Lf (hd x) → R x k)
    (bin : ∀ x k, x ≠ 0 → Bin (hd x) → R (p1 x) k → R (p2 x) k → R x k) (qu : ∀ x k, x ≠ 0 → Qu (hd x) → R (p1 x) (k + 1) → R x k)
    (junk : ∀ x k, ¬ Lf (hd x) → ¬ Bin (hd x) → ¬ Qu (hd x) → R x k) : ∀ x k, R x k := by
  refine strong2 h fun x ih k => ?_
  by_cases x0 : x = 0
  · exact x0 ▸ z k
  by_cases h1 : Lf (hd x)
  · exact lf x k x0 h1
  by_cases h2 : Bin (hd x)
  · exact bin x k x0 h2 (ih _ (p1_lt x0) k) (ih _ (p2_lt x0) k)
  by_cases h3 : Qu (hd x)
  · exact qu x k x0 h3 (ih _ (p1_lt x0) _)
  · exact junk x k h1 h2 h3

/-- **The term t in place of the bound variable k in x.** -/
noncomputable def ins (t k x : 𝔐.N) : 𝔐.N := sbR fn_insG fn_ndN t k x
/-- The same as `ev`; the number k is not used. -/
noncomputable def evk (ρ k x : 𝔐.N) : 𝔐.N := sbR fn_evL fn_mk ρ k x
/-- **x with the values of the assignment ρ**, closed terms replaced by their values. -/
noncomputable def ev (ρ x : 𝔐.N) : 𝔐.N := evk ρ 0 x
/-- The number n in place of the bound variable k in x, closed terms replaced by their values. -/
noncomputable def num (n k x : 𝔐.N) : 𝔐.N := sbR fn_numG fn_mk n k x
theorem fn_ins : Fn fun v : Fin 3 → 𝔐.N => ins (v 0) (v 1) (v 2) := fn_sbR
theorem fn_evk : Fn fun v : Fin 3 → 𝔐.N => evk (v 0) (v 1) (v 2) := fn_sbR
theorem fn_ev : Fn fun v : Fin 2 → 𝔐.N => ev (v 0) (v 1) := fn_evk.app3 (.var 0) (.const 0) (.var 1)
theorem fn_num : Fn fun v : Fin 3 → 𝔐.N => num (v 0) (v 1) (v 2) := fn_sbR
theorem evk_eq (ρ x k : 𝔐.N) : evk ρ k x = ev ρ x := by
  refine strong2 (R := fun x k => evk ρ k x = evk ρ 0 x) (by gdd [fn_evk.app3]) (fun x ih k => ?_) x k
  by_cases x0 : x = 0
  · subst x0; exact sbR_zero.trans sbR_zero.symm
  unfold evk at *
  by_cases h1 : Lf (hd x)
  · rw [sbR_lf x0 h1, sbR_lf x0 h1]; rfl
  by_cases h2 : Bin (hd x)
  · rw [sbR_bin x0 h2, sbR_bin x0 h2, ih _ (p1_lt x0) k, ih _ (p2_lt x0) k]
  by_cases h3 : Qu (hd x)
  · rw [sbR_qu x0 h3, sbR_qu x0 h3, ih _ (p1_lt x0) (k + 1), ih _ (p1_lt x0) (0 + 1)]
  · rw [sbR_junk h1 h2 h3, sbR_junk h1 h2 h3]

section
variable {ρ t k n x y l a b : 𝔐.N}
@[simp] theorem ins_zero : ins t k 0 = 0 := sbR_zero
@[simp] theorem num_zero : num n k 0 = 0 := sbR_zero
@[simp] theorem ev_zero : ev ρ 0 = 0 := sbR_zero (hG := fn_evL) (hM := fn_mk)
theorem ins_lf (x0 : x ≠ 0) (h : Lf (hd x)) : ins t k x = insG t k x := sbR_lf x0 h
theorem num_lf (x0 : x ≠ 0) (h : Lf (hd x)) : num n k x = numG n k x := sbR_lf x0 h
theorem ev_lf (x0 : x ≠ 0) (h : Lf (hd x)) : ev ρ x = evG ρ x := sbR_lf (hG := fn_evL) (hM := fn_mk) x0 h
theorem ins_bin (x0 : x ≠ 0) (h : Bin (hd x)) : ins t k x = ndN (hd x) (ins t k (p1 x)) (ins t k (p2 x)) := sbR_bin x0 h
theorem num_bin (x0 : x ≠ 0) (h : Bin (hd x)) : num n k x = mk (hd x) (num n k (p1 x)) (num n k (p2 x)) := sbR_bin x0 h
theorem ev_bin (x0 : x ≠ 0) (h : Bin (hd x)) : ev ρ x = mk (hd x) (ev ρ (p1 x)) (ev ρ (p2 x)) := sbR_bin (hG := fn_evL) (hM := fn_mk) x0 h
theorem ins_qu (x0 : x ≠ 0) (h : Qu (hd x)) : ins t k x = ndN (hd x) (ins t (k + 1) (p1 x)) 0 := sbR_qu x0 h
theorem num_qu (x0 : x ≠ 0) (h : Qu (hd x)) : num n k x = mk (hd x) (num n (k + 1) (p1 x)) 0 := sbR_qu x0 h
theorem ev_qu (x0 : x ≠ 0) (h : Qu (hd x)) : ev ρ x = mk (hd x) (ev ρ (p1 x)) 0 := by rw [← evk_eq ρ (p1 x) (0 + 1)]; exact sbR_qu x0 h
theorem ins_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : ins t k x = 0 := sbR_junk h h' h''
theorem num_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : num n k x = 0 := sbR_junk h h' h''
theorem ev_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : ev ρ x = 0 := sbR_junk (hG := fn_evL) (hM := fn_mk) h h' h''

@[simp] theorem lf_L {j : ℕ} : Lf (L j : 𝔐.N) ↔ j = 0 ∨ j = 1 ∨ j = 2 := by simp [Lf]
@[simp] theorem bin_L {j : ℕ} : Bin (L j : 𝔐.N) ↔ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by simp [Bin]
@[simp] theorem qu_L {j : ℕ} : Qu (L j : 𝔐.N) ↔ j = 10 ∨ j = 11 := by simp [Qu]
@[simp] theorem ndN_ne : ndN l x y ≠ 0 := cons_ne _ _
@[simp] theorem hd_ndN : hd (ndN l x y) = l := hd_cons _ _
@[simp] theorem p1_ndN : p1 (ndN l x y) = x := by simp [p1, ndN]
@[simp] theorem p2_ndN : p2 (ndN l x y) = y := by simp [p2, ndN]
@[simp] theorem p1_cst : p1 (cst n) = n := p1_nd _ _ _
@[simp] theorem cst_inj : cst a = cst b ↔ a = b := by simp
@[simp] theorem mk_S : mk (L 3) (cst a) y = cst (a + 1) := by simp [mk]
@[simp] theorem mk_A : mk (L 4) (cst a) (cst b) = cst (a + b) := by simp [mk]
@[simp] theorem mk_M : mk (L 5) (cst a) (cst b) = cst (a * b) := by simp [mk]
theorem mk_ndN {j : ℕ} (h : 6 ≤ j) : mk (L j) x y = nd j x y := by
  rw [mk, if_neg (fun e => by have := L_inj.mp e.1; omega), if_neg (fun e => by have := L_inj.mp e.1; omega), if_neg (fun e => by have := L_inj.mp e.1; omega), ndN_L]
@[simp] theorem num_cst : num n k (cst a) = cst a := by rw [num_lf (nd_ne _ _ _) (by simp), numG, if_neg (by simp)]
/-- The three possible values of `mk`. -/
theorem mk_cases (l x y : 𝔐.N) : (∃ c, mk l x y = cst c ∧ (l = L 3 ∨ l = L 4 ∨ l = L 5)) ∨ mk l x y = ndN l x y := by
  unfold mk; split_ifs with h1 h2 h3
  exacts [.inl ⟨_, rfl, .inl h1.1⟩, .inl ⟨_, rfl, .inr (.inl h2.1)⟩, .inl ⟨_, rfl, .inr (.inr h3.1)⟩, .inr rfl]

/-! ### The laws -/

theorem num_mk (h : Bin l) : num n k (mk l x y) = mk l (num n k x) (num n k y) := by
  by_cases h1 : l = L 3 ∧ x = cst (p1 x)
  · rw [h1.1, h1.2, mk_S, num_cst, num_cst, mk_S]
  by_cases h2 : l = L 4 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h2.1, h2.2.1, h2.2.2, mk_A, num_cst, num_cst, num_cst, mk_A]
  by_cases h3 : l = L 5 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h3.1, h3.2.1, h3.2.2, mk_M, num_cst, num_cst, num_cst, mk_M]
  · rw [mk, if_neg h1, if_neg h2, if_neg h3, num_bin ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, p2_ndN]
theorem mk_qu (h : Qu l) : mk l x y = ndN l x y := by rcases h with rfl | rfl <;> exact mk_ndN (by norm_num)
theorem hd_cst : hd (cst a) = L 0 := hd_nd _ _ _

/-- **A term in place of a bound variable, and then the values**: the value of the term in place of the variable. -/
theorem ev_ins {t v : 𝔐.N} (ht : ev ρ t = cst v) (x k : 𝔐.N) : ev ρ (ins t k x) = num v k (ev ρ x) := by
  refine sb_ind (R := fun x k => ev ρ (ins t k x) = num v k (ev ρ x)) (by gdd [fn_ev.app2, fn_ins.app3, fn_num.app3]) ?_ ?_ ?_ ?_ ?_ x k
  · intro k; simp
  · intro x k x0 h
    rw [ins_lf x0 h, ev_lf x0 h, insG]
    by_cases c : hd x = L 2 ∧ p1 x = k
    · rw [if_pos c, ht, evG, if_neg (by rw [c.1]; simp), if_neg (by rw [c.1]; simp), num_lf (nd_ne _ _ _) (by simp), numG, if_pos ⟨hd_nd _ _ _, by rw [p1_nd]; exact c.2⟩]
    · rw [if_neg c, ev_lf x0 h, evG]
      split_ifs with c1 c2
      · rw [num_cst]
      · rw [num_cst]
      · have : hd x = L 2 := (h.resolve_left c1).resolve_left c2
        rw [num_lf (nd_ne _ _ _) (by simp), numG, if_neg (by simpa [this] using c)]
  · intro x k x0 h a b
    rw [ins_bin x0 h, ev_bin ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, p2_ndN, a, b, ev_bin x0 h, num_mk h]
  · intro x k x0 h a
    rw [ins_qu x0 h, ev_qu ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, a, ev_qu x0 h, mk_qu h, mk_qu h, num_qu ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, mk_qu h]
  · intro x k h1 h2 h3; rw [ins_junk h1 h2 h3, ev_junk h1 h2 h3]; simp
end

/-! ### Relations by recursion -/

open Classical in
/-- **A relation given by recursion on codes**, with a fixed number q and a number k that may grow. -/
theorem rel_ex {T : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hT : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => T (v 0) (v 1) (v 2) (v 3)) :
    ∃ R : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) ∧
      ∀ q k x, ∃ s, (R q k x ↔ T q k x s) ∧ ∀ k' x', k' ≤ k + x → x' < x → (ent s (pair q (pair k' x')) = 1 ↔ R q k' x') := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun q k x s => if T q k x s then 1 else 0) (.ite hT (.const _) (.const _))
  refine ⟨fun q k x => F q k x = 1, by gdd [hF.app3], fun q k x => ?_⟩
  obtain ⟨s, h, val⟩ := e q k x
  refine ⟨s, ?_, fun k' x' l l' => by rw [val k' x' l l']⟩
  beta_reduce; rw [h]; split_ifs with c
  · exact iff_of_true rfl c
  · exact iff_of_false one_ne.symm c

/-! ### Occurrence of a free variable -/

theorem oc_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧
    ∀ a x, R a x ↔ x ≠ 0 ∧ ((hd x = L 1 ∧ p1 x = a) ∨ (Bin (hd x) ∧ (R a (p1 x) ∨ R a (p2 x))) ∨ (Qu (hd x) ∧ R a (p1 x))) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun a _ x s => x ≠ 0 ∧ ((hd x = L 1 ∧ p1 x = a) ∨ (Bin (hd x) ∧ (ent s (pair a (pair 0 (p1 x))) = 1 ∨ ent s (pair a (pair 0 (p2 x))) = 1)) ∨ (Qu (hd x) ∧ ent s (pair a (pair 0 (p1 x))) = 1)))
    (by simp only [ne_eq]; gdd [sig_bin, sig_qu])
  refine ⟨fun a x => R a 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun a x => ?_⟩
  obtain ⟨s, h, val⟩ := e a 0 x
  beta_reduce; rw [h]
  refine and_congr_right fun x0 => ?_
  rw [val _ _ zero_le (p1_lt x0), val _ _ zero_le (p2_lt x0)]
/-- **The free variable a occurs in x.** -/
def Oc (a x : 𝔐.N) : Prop := oc_ex.choose a x
theorem sig_oc : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Oc (v 0) (v 1) := oc_ex.choose_spec.1
theorem oc_iff {a x : 𝔐.N} : Oc a x ↔ x ≠ 0 ∧ ((hd x = L 1 ∧ p1 x = a) ∨ (Bin (hd x) ∧ (Oc a (p1 x) ∨ Oc a (p2 x))) ∨ (Qu (hd x) ∧ Oc a (p1 x))) := oc_ex.choose_spec.2 a x

/-- **The value of a variable that does not occur does not matter.** -/
theorem ev_upd {ρ a m : 𝔐.N} (x : 𝔐.N) : ¬ Oc a x → ev (upd ρ a m) x = ev ρ x := by
  refine sb_ind (R := fun x _ => ¬ Oc a x → ev (upd ρ a m) x = ev ρ x) (by gdd [fn_ev.app2, sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ x 0
  · intro _ _; simp
  · intro x _ x0 h o
    rw [ev_lf x0 h, ev_lf x0 h, evG, evG]
    split_ifs with c1 c2
    · rfl
    · rw [get_other fun e => o (oc_iff.mpr ⟨x0, .inl ⟨c2, e.symm⟩⟩)]
    · rfl
  · intro x _ x0 h a b o
    rw [ev_bin x0 h, ev_bin x0 h, a fun k => o (oc_iff.mpr ⟨x0, .inr (.inl ⟨h, .inl k⟩)⟩), b fun k => o (oc_iff.mpr ⟨x0, .inr (.inl ⟨h, .inr k⟩)⟩)]
  · intro x _ x0 h a o
    rw [ev_qu x0 h, ev_qu x0 h, a fun k => o (oc_iff.mpr ⟨x0, .inr (.inr ⟨h, k⟩)⟩)]
  · intro x _ h1 h2 h3 _; rw [ev_junk h1 h2 h3, ev_junk h1 h2 h3]
@[simp] theorem ev_fv (ρ a : 𝔐.N) : ev ρ (fv a) = cst (get ρ a) := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
@[simp] theorem ev_cst (ρ a : 𝔐.N) : ev ρ (cst a) = cst a := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
theorem ev_Sc {ρ t v : 𝔐.N} (h : ev ρ t = cst v) : ev ρ (Sc t) = cst (v + 1) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [h]
theorem ev_Ad {ρ s t u v : 𝔐.N} (h : ev ρ s = cst u) (k : ev ρ t = cst v) : ev ρ (Ad s t) = cst (u + v) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [h, k]
theorem ev_Mu {ρ s t u v : 𝔐.N} (h : ev ρ s = cst u) (k : ev ρ t = cst v) : ev ρ (Mu s t) = cst (u * v) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [h, k]
section
variable (ρ n k A B F : 𝔐.N)
@[simp] theorem ev_Eq : ev ρ (Eq' A B) = Eq' (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem ev_Ne : ev ρ (Ne' A B) = Ne' (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem ev_An : ev ρ (An A B) = An (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem ev_Or : ev ρ (Or' A B) = Or' (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem ev_Al : ev ρ (Al F) = Al (ev ρ F) := by rw [ev_qu (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem ev_Ex : ev ρ (Ex' F) = Ex' (ev ρ F) := by rw [ev_qu (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem num_Eq : num n k (Eq' A B) = Eq' (num n k A) (num n k B) := by rw [num_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem num_Ne : num n k (Ne' A B) = Ne' (num n k A) (num n k B) := by rw [num_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem num_An : num n k (An A B) = An (num n k A) (num n k B) := by rw [num_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem num_Or : num n k (Or' A B) = Or' (num n k A) (num n k B) := by rw [num_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem num_Al : num n k (Al F) = Al (num n (k + 1) F) := by rw [num_qu (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
@[simp] theorem num_Ex : num n k (Ex' F) = Ex' (num n (k + 1) F) := by rw [num_qu (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
end

/-! ### Negation and rank -/

open Classical in
theorem ng_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else
    if hd x = L 8 then Or' (F (p1 x)) (F (p2 x)) else if hd x = L 9 then An (F (p1 x)) (F (p2 x)) else if hd x = L 10 then Ex' (F (p1 x)) else if hd x = L 11 then Al (F (p1 x)) else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else
    if hd x = L 8 then Or' (ent s (p1 x)) (ent s (p2 x)) else if hd x = L 9 then An (ent s (p1 x)) (ent s (p2 x)) else if hd x = L 10 then Ex' (ent s (p1 x)) else if hd x = L 11 then Al (ent s (p1 x)) else 0) (by gdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [val _ (p1_lt x0), val _ (p2_lt x0)]
/-- **The negation**: = and ≠, ∧ and ∨, ∀ and ∃ are exchanged. -/
noncomputable def ng (x : 𝔐.N) : 𝔐.N := ng_ex.choose x
theorem fn_ng : Fn fun v : Fin 1 → 𝔐.N => ng (v 0) := ng_ex.choose_spec.1
open Classical in
theorem ng_def (x : 𝔐.N) : ng x = if x = 0 then 0 else if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else
    if hd x = L 8 then Or' (ng (p1 x)) (ng (p2 x)) else if hd x = L 9 then An (ng (p1 x)) (ng (p2 x)) else if hd x = L 10 then Ex' (ng (p1 x)) else if hd x = L 11 then Al (ng (p1 x)) else 0 := ng_ex.choose_spec.2 x
open Classical in
theorem rk_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else
    if hd x = L 8 ∨ hd x = L 9 then (if F (p1 x) ≤ F (p2 x) then F (p2 x) else F (p1 x)) + 1 else if hd x = L 10 ∨ hd x = L 11 then F (p1 x) + 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else
    if hd x = L 8 ∨ hd x = L 9 then (if ent s (p1 x) ≤ ent s (p2 x) then ent s (p2 x) else ent s (p1 x)) + 1 else if hd x = L 10 ∨ hd x = L 11 then ent s (p1 x) + 1 else 0) (by gdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [val _ (p1_lt x0), val _ (p2_lt x0)]
/-- **The rank of a formula.** -/
noncomputable def rk (x : 𝔐.N) : 𝔐.N := rk_ex.choose x
theorem fn_rk : Fn fun v : Fin 1 → 𝔐.N => rk (v 0) := rk_ex.choose_spec.1
open Classical in
theorem rk_def (x : 𝔐.N) : rk x = if x = 0 then 0 else if hd x = L 8 ∨ hd x = L 9 then max (rk (p1 x)) (rk (p2 x)) + 1 else if hd x = L 10 ∨ hd x = L 11 then rk (p1 x) + 1 else 0 := by
  rw [rk, rk_ex.choose_spec.2, max_def]; rfl
section
variable (x y F n : 𝔐.N)
@[simp] theorem ng_zero : ng (0 : 𝔐.N) = 0 := by rw [ng_def, if_pos rfl]
@[simp] theorem ng_Eq : ng (Eq' x y) = Ne' x y := by rw [ng_def]; simp
@[simp] theorem ng_Ne : ng (Ne' x y) = Eq' x y := by rw [ng_def]; simp
@[simp] theorem ng_An : ng (An x y) = Or' (ng x) (ng y) := by rw [ng_def]; simp
@[simp] theorem ng_Or : ng (Or' x y) = An (ng x) (ng y) := by rw [ng_def]; simp
@[simp] theorem ng_Al : ng (Al F) = Ex' (ng F) := by rw [ng_def]; simp
@[simp] theorem ng_Ex : ng (Ex' F) = Al (ng F) := by rw [ng_def]; simp
@[simp] theorem ng_cst : ng (cst n) = 0 := by rw [ng_def]; simp
@[simp] theorem rk_zero : rk (0 : 𝔐.N) = 0 := by rw [rk_def, if_pos rfl]
@[simp] theorem rk_An : rk (An x y) = max (rk x) (rk y) + 1 := by rw [rk_def]; simp
@[simp] theorem rk_Or : rk (Or' x y) = max (rk x) (rk y) + 1 := by rw [rk_def]; simp
@[simp] theorem rk_Al : rk (Al F) = rk F + 1 := by rw [rk_def]; simp
@[simp] theorem rk_Ex : rk (Ex' F) = rk F + 1 := by rw [rk_def]; simp
@[simp] theorem rk_cst : rk (cst n) = 0 := by rw [rk_def]; simp
end
theorem ng_low {x : 𝔐.N} {j : ℕ} (h : hd x = L j) (l : j < 6) : ng x = 0 := by
  rw [ng_def]; simp only [h, L_inj, show j ≠ 6 by omega, show j ≠ 7 by omega, show j ≠ 8 by omega, show j ≠ 9 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega, if_false, ite_self]
theorem rk_low {x : 𝔐.N} {j : ℕ} (h : hd x = L j) (l : j < 8) : rk x = 0 := by
  rw [rk_def]; simp only [h, L_inj, show j ≠ 8 by omega, show j ≠ 9 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega, or_self, if_false, ite_self]
theorem lab_mk {j : ℕ} (x y : 𝔐.N) (h : j < 6) : ∃ i, i < 6 ∧ hd (mk (L j) x y) = L i := by
  rcases mk_cases (L j) x y with ⟨c, e, -⟩ | e
  · exact ⟨0, by omega, by rw [e, hd_nd]⟩
  · exact ⟨j, h, by rw [e, hd_ndN]⟩
theorem junk_lab {x : 𝔐.N} (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) (j : ℕ) (l : j < 12) : hd x ≠ L j := by
  intro e; rw [e] at h h' h''; simp only [lf_L, bin_L, qu_L] at h h' h''; omega

theorem ev_ng (ρ x : 𝔐.N) : ev ρ (ng x) = ng (ev ρ x) := by
  refine sb_ind (R := fun x _ => ev ρ (ng x) = ng (ev ρ x)) (by gdd [fn_ev.app2, fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ x 0
  · intro _; simp
  · intro x _ x0 h
    have e : ng x = 0 := by rcases h with h | h | h <;> exact ng_low h (by omega)
    rw [e, ev_zero, ev_lf x0 h, evG]
    split_ifs
    exacts [(ng_cst _).symm, (ng_cst _).symm, (ng_low (hd_nd _ _ _) (by omega)).symm]
  · intro x _ x0 h a b
    have low (j : ℕ) (l : j < 6) (e : hd x = L j) : ev ρ (ng x) = ng (ev ρ x) := by
      obtain ⟨i, li, hi⟩ := lab_mk (ev ρ (p1 x)) (ev ρ (p2 x)) l
      rw [ng_low e l, ev_zero, ev_bin x0 h, e, ng_low hi li]
    have h' := h
    rcases h with h | h | h | h | h | h | h
    · exact low 3 (by omega) h
    · exact low 4 (by omega) h
    · exact low 5 (by omega) h
    all_goals rw [ng_def, ev_bin x0 h', h, mk_ndN (by norm_num)]; simp [x0, h, a, b]
  · intro x _ x0 h a
    have h' := h
    rcases h with h | h
    all_goals rw [ng_def, ev_qu x0 h', h, mk_ndN (by norm_num)]; simp [x0, h, a]
  · intro x _ h1 h2 h3
    have n := junk_lab h1 h2 h3
    have e : ng x = 0 := by rw [ng_def]; simp [n]
    rw [e, ev_junk h1 h2 h3]; simp
theorem num_ng (m x k : 𝔐.N) : num m k (ng x) = ng (num m k x) := by
  refine sb_ind (R := fun x k => num m k (ng x) = ng (num m k x)) (by gdd [fn_num.app3, fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _; simp
  · intro x k x0 h
    have e : ng x = 0 := by rcases h with h | h | h <;> exact ng_low h (by omega)
    rw [e, num_zero, num_lf x0 h, numG]
    split_ifs
    exacts [(ng_cst _).symm, e.symm]
  · intro x k x0 h a b
    have low (j : ℕ) (l : j < 6) (e : hd x = L j) : num m k (ng x) = ng (num m k x) := by
      obtain ⟨i, li, hi⟩ := lab_mk (num m k (p1 x)) (num m k (p2 x)) l
      rw [ng_low e l, num_zero, num_bin x0 h, e, ng_low hi li]
    have h' := h
    rcases h with h | h | h | h | h | h | h
    · exact low 3 (by omega) h
    · exact low 4 (by omega) h
    · exact low 5 (by omega) h
    all_goals rw [ng_def, num_bin x0 h', h, mk_ndN (by norm_num)]; simp [x0, h, a, b]
  · intro x k x0 h a
    have h' := h
    rcases h with h | h
    all_goals rw [ng_def, num_qu x0 h', h, mk_ndN (by norm_num)]; simp [x0, h, a]
  · intro x _ h1 h2 h3
    have n := junk_lab h1 h2 h3
    have e : ng x = 0 := by rw [ng_def]; simp [n]
    rw [e, num_junk h1 h2 h3]; simp
theorem rk_ng (x : 𝔐.N) : rk (ng x) = rk x := by
  refine sb_ind (R := fun x _ => rk (ng x) = rk x) (by gdd [fn_rk.app1, fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ x 0
  · intro _; simp
  · intro x _ x0 h
    rcases h with h | h | h <;> rw [ng_low h (by omega), rk_low h (by omega), rk_zero]
  · intro x _ x0 h a b
    rcases h with h | h | h | h | h | h | h
    iterate 3 rw [ng_low h (by omega), rk_low h (by omega), rk_zero]
    · rw [rk_low h (by omega), ng_def]; simp only [x0, h, if_false, if_true]; exact rk_low (hd_nd _ _ _) (by omega)
    · rw [rk_low h (by omega), ng_def]; simp only [x0, h, L_inj, if_false, if_true]; exact rk_low (hd_nd _ _ _) (by omega)
    all_goals rw [ng_def, rk_def x]; simp [x0, h, a, b]
  · intro x _ x0 h a
    rcases h with h | h <;> rw [ng_def, rk_def x] <;> simp [x0, h, a]
  · intro x _ h1 h2 h3
    have n := junk_lab h1 h2 h3
    rw [ng_def, rk_def x]; simp [n]
theorem rk_mk {l x y x' y' : 𝔐.N} (h : Bin l ∨ Qu l) (a : rk x = rk x') (b : rk y = rk y') : rk (mk l x y) = rk (ndN l x' y') := by
  have low (j : ℕ) (hj : j < 6) (e : l = L j) : rk (mk l x y) = rk (ndN l x' y') := by
    obtain ⟨i, li, hi⟩ := lab_mk x y hj
    rw [e, rk_low hi (by omega), rk_low (hd_ndN) (by omega)]
  rcases h with (h | h | h | h | h | h | h) | h | h
  · exact low 3 (by omega) h
  · exact low 4 (by omega) h
  · exact low 5 (by omega) h
  all_goals rw [h, mk_ndN (by norm_num), ndN_L, rk_def, rk_def (nd _ x' y')]; simp [a, b]
theorem rk_part {x : 𝔐.N} (x0 : x ≠ 0) : rk x = rk (ndN (hd x) (p1 x) (p2 x)) := by rw [rk_def, rk_def (ndN _ _ _)]; simp [x0]
theorem rk_qu {l x y y' : 𝔐.N} (h : Qu l) : rk (ndN l x y) = rk (ndN l x y') := by rcases h with rfl | rfl <;> rw [rk_def, rk_def (ndN _ x y')] <;> simp
theorem rk_ev (ρ x : 𝔐.N) : rk (ev ρ x) = rk x := by
  refine sb_ind (R := fun x _ => rk (ev ρ x) = rk x) (by gdd [fn_ev.app2, fn_rk.app1]) ?_ ?_ ?_ ?_ ?_ x 0
  · intro _; simp
  · intro x _ x0 h
    have e : rk x = 0 := by rcases h with h | h | h <;> exact rk_low h (by omega)
    rw [e, ev_lf x0 h, evG]
    split_ifs <;> exact rk_low (hd_nd _ _ _) (by omega)
  · intro x _ x0 h a b; rw [ev_bin x0 h, rk_part x0, rk_mk (.inl h) a b]
  · intro x _ x0 h a; rw [ev_qu x0 h, rk_part x0, rk_mk (.inr h) a (y' := 0) rfl, rk_qu h]
  · intro x _ h1 h2 h3
    have n := junk_lab h1 h2 h3
    rw [ev_junk h1 h2 h3, rk_zero, rk_def]; simp [n]
theorem rk_num (m x k : 𝔐.N) : rk (num m k x) = rk x := by
  refine sb_ind (R := fun x k => rk (num m k x) = rk x) (by gdd [fn_num.app3, fn_rk.app1]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _; simp
  · intro x k x0 h
    have e : rk x = 0 := by rcases h with h | h | h <;> exact rk_low h (by omega)
    rw [num_lf x0 h, numG]
    split_ifs
    exacts [(rk_cst _).trans e.symm, rfl]
  · intro x _ x0 h a b; rw [num_bin x0 h, rk_part x0, rk_mk (.inl h) a b]
  · intro x _ x0 h a; rw [num_qu x0 h, rk_part x0, rk_mk (.inr h) a (y' := 0) rfl, rk_qu h]
  · intro x _ h1 h2 h3
    have n := junk_lab h1 h2 h3
    rw [num_junk h1 h2 h3, rk_zero, rk_def]; simp [n]

/-! ### The terms and formulas of PAT -/

theorem tm_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ k t, R k t ↔
    t = cst 0 ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t)) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ k t s => t = cst 0 ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ ent s (pair 0 (pair k (p1 t))) = 1) ∨
    ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t)) ∧ ent s (pair 0 (pair k (p1 t))) = 1 ∧ ent s (pair 0 (pair k (p2 t))) = 1)) (by gdd)
  refine ⟨fun k t => R 0 k t, hR.ap3 (.const 0) (.var 0) (.var 1), fun k t => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 k t
  beta_reduce; rw [h]
  by_cases t0 : t = 0
  · subst t0; simp [eq_comm (a := (0 : 𝔐.N))]
  rw [val _ _ le_self_add (p1_lt t0), val _ _ le_self_add (p2_lt t0)]
/-- **t is a term of PAT**: built from 0, free variables and bound variables below k by S, + and ·. -/
def Tm (k t : 𝔐.N) : Prop := tm_ex.choose k t
theorem sig_tm : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Tm (v 0) (v 1) := tm_ex.choose_spec.1
theorem tm_iff {k t : 𝔐.N} : Tm k t ↔ t = cst 0 ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ Tm k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t)) ∧ Tm k (p1 t) ∧ Tm k (p2 t)) :=
  tm_ex.choose_spec.2 k t
theorem fm_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ k A, R k A ↔
    ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ R k (p1 A) ∧ R k (p2 A)) ∨ ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ R (k + 1) (p1 A)) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ k A s => ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨
    ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ ent s (pair 0 (pair k (p1 A))) = 1 ∧ ent s (pair 0 (pair k (p2 A))) = 1) ∨ ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ ent s (pair 0 (pair (k + 1) (p1 A))) = 1)) (by gdd [sig_tm.ap2])
  refine ⟨fun k A => R 0 k A, hR.ap3 (.const 0) (.var 0) (.var 1), fun k A => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 k A
  beta_reduce; rw [h]
  by_cases t0 : A = 0
  · subst t0; simp [eq_comm (a := (0 : 𝔐.N))]
  rw [val _ _ le_self_add (p1_lt t0), val _ _ le_self_add (p2_lt t0), val _ _ (add_le_add_right (one_le t0) k) (p1_lt t0)]
/-- **A is a formula of PAT** with bound variables below k. -/
def Fm (k A : 𝔐.N) : Prop := fm_ex.choose k A
theorem sig_fm : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Fm (v 0) (v 1) := fm_ex.choose_spec.1
theorem fm_iff {k A : 𝔐.N} : Fm k A ↔ ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ Fm k (p1 A) ∧ Fm k (p2 A)) ∨
    ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ Fm (k + 1) (p1 A)) := fm_ex.choose_spec.2 k A

section
variable {k s t A B F a : 𝔐.N}
/-- The clauses for terms. -/
@[simp] theorem tm_zero : Tm k (cst 0) := tm_iff.mpr (.inl rfl)
@[simp] theorem tm_fv : Tm k (fv a) := tm_iff.mpr (by simp)
@[simp] theorem tm_bv : Tm k (bv a) ↔ a < k := by rw [tm_iff]; simp
@[simp] theorem tm_Sc : Tm k (Sc t) ↔ Tm k t := by rw [tm_iff]; simp
@[simp] theorem tm_Ad : Tm k (Ad s t) ↔ Tm k s ∧ Tm k t := by rw [tm_iff]; simp
@[simp] theorem tm_Mu : Tm k (Mu s t) ↔ Tm k s ∧ Tm k t := by rw [tm_iff]; simp
/-- The clauses for formulas. -/
@[simp] theorem fm_Eq : Fm k (Eq' s t) ↔ Tm k s ∧ Tm k t := by rw [fm_iff]; simp
@[simp] theorem fm_Ne : Fm k (Ne' s t) ↔ Tm k s ∧ Tm k t := by rw [fm_iff]; simp
@[simp] theorem fm_An : Fm k (An A B) ↔ Fm k A ∧ Fm k B := by rw [fm_iff]; simp
@[simp] theorem fm_Or : Fm k (Or' A B) ↔ Fm k A ∧ Fm k B := by rw [fm_iff]; simp
@[simp] theorem fm_Al : Fm k (Al F) ↔ Fm (k + 1) F := by rw [fm_iff]; simp
@[simp] theorem fm_Ex : Fm k (Ex' F) ↔ Fm (k + 1) F := by rw [fm_iff]; simp
end
/-- **A term without bound variables has a value.** -/
theorem ev_tm {ρ t : 𝔐.N} (h : Tm 0 t) : ∃ v, ev ρ t = cst v := by
  refine ⟨p1 (ev ρ t), ?_⟩
  revert h
  refine strong1 (R := fun t => Tm 0 t → ev ρ t = cst (p1 (ev ρ t))) (by gdd [fn_ev.app2, sig_tm.ap2]) (fun t ih h => ?_) t
  by_cases t0 : t = 0
  · subst t0; rw [tm_iff] at h; simp [eq_comm (a := (0 : 𝔐.N))] at h
  have i1 := ih _ (p1_lt t0)
  have i2 := ih _ (p2_lt t0)
  rcases tm_iff.mp h with e | e | ⟨-, e⟩ | ⟨e, h1⟩ | ⟨e | e, h1, h2⟩
  · rw [e]; simp
  · rw [e]; simp
  · exact absurd e (not_lt_zero _)
  · rw [e, ev_Sc (i1 h1)]; simp
  · rw [e, ev_Ad (i1 h1) (i2 h2)]; simp
  · rw [e, ev_Mu (i1 h1) (i2 h2)]; simp

/-! ### True and false closed equations -/

/-- x is a true equation or inequation of two numbers. -/
def Tru (x : 𝔐.N) : Prop := (x = Eq' (cst (p1 (p1 x))) (cst (p1 (p2 x))) ∧ p1 (p1 x) = p1 (p2 x)) ∨ (x = Ne' (cst (p1 (p1 x))) (cst (p1 (p2 x))) ∧ p1 (p1 x) ≠ p1 (p2 x))
/-- x is a false equation or inequation of two numbers. -/
def Fls (x : 𝔐.N) : Prop := (x = Eq' (cst (p1 (p1 x))) (cst (p1 (p2 x))) ∧ p1 (p1 x) ≠ p1 (p2 x)) ∨ (x = Ne' (cst (p1 (p1 x))) (cst (p1 (p2 x))) ∧ p1 (p1 x) = p1 (p2 x))
section
variable {F : (Fin n → 𝔐.N) → 𝔐.N}
theorem sig_tru (h : Fn F) : Sig0 𝔐 fun v => Tru (F v) := by unfold Tru; simp only [ne_eq]; gdd
theorem sig_fls (h : Fn F) : Sig0 𝔐 fun v => Fls (F v) := by unfold Fls; simp only [ne_eq]; gdd
end
@[simp] theorem tru_Eq {a b : 𝔐.N} : Tru (Eq' (cst a) (cst b)) ↔ a = b := by simp [Tru]
@[simp] theorem tru_Ne {a b : 𝔐.N} : Tru (Ne' (cst a) (cst b)) ↔ a ≠ b := by simp [Tru]
theorem tru_cases {x : 𝔐.N} (h : Tru x) : (∃ a, x = Eq' (cst a) (cst a)) ∨ ∃ a b, a ≠ b ∧ x = Ne' (cst a) (cst b) := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [← h] at e; exact .inl ⟨_, e⟩
  · exact .inr ⟨_, _, h, e⟩
theorem Tru.nfls {x : 𝔐.N} (h : Tru x) : ¬ Fls x := by rcases tru_cases h with ⟨a, rfl⟩ | ⟨a, b, n, rfl⟩ <;> simp [Fls, *]
theorem Tru.ng {x : 𝔐.N} (h : Tru x) : Fls (ng x) := by rcases tru_cases h with ⟨a, rfl⟩ | ⟨a, b, n, rfl⟩ <;> simp [Fls, *]
theorem nfls_hd {x : 𝔐.N} {j : ℕ} (h : hd x = L j) (l : 8 ≤ j) : ¬ Fls x := by
  rintro (⟨e, -⟩ | ⟨e, -⟩) <;> · rw [e, hd_nd, L_inj] at h; omega
end LogicUnity.CrossRepo.WeakBase.Gtz
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ev_ins
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ev_tm
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.rk_num
