import FinRec
import LogicUnity.CrossRepo.RoadFiniteProofAudScope

/-!
# WEAK BASE, finite objects: trees as codes, the embedding relation, KT(Σ)

* `cons x y` = pair x y + 1, with parts `hd`, `tl`; for each number x ≠ 0 the parts are smaller than x.
* Trees over Σ = (P constants, Q labels with three branches): `atom i` (i < P), `node j x y z` (j < Q). `Tr P Q` is the set of their codes, `Emb P Q s t` the embedding relation; both exist in every model of RCA₀
  and are fixed by their clauses (`tr_atom`, `tr_node`, `tr_cases`, `emb_atom`, `emb_node`). `tr_ind`: induction on trees.
* `KT P Q`: each sequence of trees of the model has i < j with t_i embedded in t_j.
* On ℕ: `cd : Four → ℕ` is a bijection with `Tr 4 4`, `emb_std` says that `Emb` is `Four.Emb`, `kt_std` that `KT 4 4` is `WellQuasiOrdered Four.Emb`; `no_descent_std`: with `wo_of_tree_wqo_free`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Cells -/

def cons (x y : 𝔐.N) : 𝔐.N := pair x y + 1
noncomputable def hd (x : 𝔐.N) : 𝔐.N := fst (pd x)
noncomputable def tl (x : 𝔐.N) : 𝔐.N := snd (pd x)

@[simp] theorem hd_cons (x y : 𝔐.N) : hd (cons x y) = x := by rw [hd, cons, pd_succ, fst_pair]
@[simp] theorem tl_cons (x y : 𝔐.N) : tl (cons x y) = y := by rw [tl, cons, pd_succ, snd_pair]
@[simp] theorem cons_ne (x y : 𝔐.N) : cons x y ≠ 0 := succ_ne_zero _
theorem hd_lt {x : 𝔐.N} (h : x ≠ 0) : hd x < x := (fst_le _).trans_lt (pd_lt h)
theorem tl_lt {x : 𝔐.N} (h : x ≠ 0) : tl x < x := (snd_le _).trans_lt (pd_lt h)
theorem hd_le (x : 𝔐.N) : hd x ≤ x := by
  by_cases h : x = 0
  · rw [h, hd, pd_zero]; exact fst_le _
  · exact (hd_lt h).le
theorem tl_le (x : 𝔐.N) : tl x ≤ x := by
  by_cases h : x = 0
  · rw [h, tl, pd_zero]; exact snd_le _
  · exact (tl_lt h).le
theorem cons_inj {x y x' y' : 𝔐.N} : cons x y = cons x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨by rw [← hd_cons x y, h, hd_cons], by rw [← tl_cons x y, h, tl_cons]⟩, fun h => by rw [h.1, h.2]⟩

namespace Fn
variable {F G : (Fin n → 𝔐.N) → 𝔐.N}
theorem pd (h : Fn F) : Fn fun v => pd (F v) := fn_pd.app1 h
theorem cons (h : Fn F) (k : Fn G) : Fn fun v => cons (F v) (G v) := (h.pair k).add (.const 1)
theorem hd (h : Fn F) : Fn fun v => hd (F v) := h.pd.fst
theorem tl (h : Fn F) : Fn fun v => tl (F v) := h.pd.snd
end Fn

/-! ### Trees -/

def atom (i : 𝔐.N) : 𝔐.N := cons 0 i
def node (j x y z : 𝔐.N) : 𝔐.N := cons (j + 1) (cons x (cons y z))
/-- The label and the three branches. -/
noncomputable def lb (t : 𝔐.N) : 𝔐.N := pd (hd t)
noncomputable def t1 (t : 𝔐.N) : 𝔐.N := hd (tl t)
noncomputable def t2 (t : 𝔐.N) : 𝔐.N := hd (tl (tl t))
noncomputable def t3 (t : 𝔐.N) : 𝔐.N := tl (tl (tl t))

section
variable (j x y z : 𝔐.N)
@[simp] theorem lb_node : lb (node j x y z) = j := by simp [lb, node]
@[simp] theorem t1_node : t1 (node j x y z) = x := by simp [t1, node]
@[simp] theorem t2_node : t2 (node j x y z) = y := by simp [t2, node]
@[simp] theorem t3_node : t3 (node j x y z) = z := by simp [t3, node]
@[simp] theorem tl_atom : tl (atom j) = j := tl_cons _ _
@[simp] theorem node_ne : node j x y z ≠ 0 := cons_ne _ _
@[simp] theorem atom_ne_node (i : 𝔐.N) : atom i ≠ node j x y z := fun h => succ_ne_zero _ (cons_inj.mp h).1.symm
@[simp] theorem node_ne_atom (i : 𝔐.N) : node j x y z ≠ atom i := fun h => atom_ne_node _ _ _ _ _ h.symm
theorem atom_inj {i j : 𝔐.N} : atom i = atom j ↔ i = j := cons_inj.trans (and_iff_right rfl)
theorem node_inj {j x y z j' x' y' z' : 𝔐.N} : node j x y z = node j' x' y' z' ↔ j = j' ∧ x = x' ∧ y = y' ∧ z = z' := by
  simp only [node, cons_inj, add_left_inj]
end
theorem t1_lt {t : 𝔐.N} (h : t ≠ 0) : t1 t < t := (hd_le _).trans_lt (tl_lt h)
theorem t2_lt {t : 𝔐.N} (h : t ≠ 0) : t2 t < t := (hd_le _).trans_lt ((tl_le _).trans_lt (tl_lt h))
theorem t3_lt {t : 𝔐.N} (h : t ≠ 0) : t3 t < t := (tl_le _).trans_lt ((tl_le _).trans_lt (tl_lt h))

namespace Fn
variable {F G H K : (Fin n → 𝔐.N) → 𝔐.N}
theorem atom (h : Fn F) : Fn fun v => atom (F v) := .cons (.const 0) h
theorem node (h : Fn F) (k : Fn G) (l : Fn H) (m : Fn K) : Fn fun v => node (F v) (G v) (H v) (K v) := .cons (h.add (.const 1)) (.cons k (.cons l m))
theorem lb (h : Fn F) : Fn fun v => lb (F v) := h.hd.pd
theorem t1 (h : Fn F) : Fn fun v => t1 (F v) := h.tl.hd
theorem t2 (h : Fn F) : Fn fun v => t2 (F v) := h.tl.tl.hd
theorem t3 (h : Fn F) : Fn fun v => t3 (F v) := h.tl.tl.tl
end Fn

/-- `rdd` with the functions on trees. -/
syntax "tdd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| tdd) => `(tactic| rdd [Fn.lb, Fn.t1, Fn.t2, Fn.t3, Fn.atom, Fn.node, Fn.cons, Fn.hd, Fn.tl, Fn.pd])
  | `(tactic| tdd [$ts,*]) => `(tactic| rdd [Fn.lb, Fn.t1, Fn.t2, Fn.t3, Fn.atom, Fn.node, Fn.cons, Fn.hd, Fn.tl, Fn.pd, $ts,*])

open Classical in
theorem tr_ex (P Q : 𝔐.N) : ∃ T : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧
    ∀ t, T t ↔ (t = atom (tl t) ∧ tl t < P) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ lb t < Q ∧ T (t1 t) ∧ T (t2 t) ∧ T (t3 t)) := by
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun t s => if (t = atom (tl t) ∧ tl t < P) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ lb t < Q ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1) then 1 else 0)
    (by tdd)
  refine ⟨fun t => F t = 1, by rdd [hF.app1], fun t => ?_⟩
  beta_reduce
  have key : F t = 1 ↔ (t = atom (tl t) ∧ tl t < P) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ lb t < Q ∧ ent (mkS t F) (t1 t) = 1 ∧ ent (mkS t F) (t2 t) = 1 ∧ ent (mkS t F) (t3 t) = 1) := by
    conv_lhs => rw [e]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h => succ_ne_zero (0 : 𝔐.N) (by rw [zero_add]; exact h.symm)) h
  rw [key]
  refine or_congr_right (and_congr_right fun h => ?_)
  have h0 : t ≠ 0 := by rw [h]; exact node_ne _ _ _ _
  rw [(mkS_spec hF t).2.2 _ (t1_lt h0), (mkS_spec hF t).2.2 _ (t2_lt h0), (mkS_spec hF t).2.2 _ (t3_lt h0)]

/-- The codes of trees with P constants and Q labels. -/
def Tr (P Q t : 𝔐.N) : Prop := (tr_ex P Q).choose t

section
variable {P Q : 𝔐.N}
theorem sig_tr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Tr P Q (v 0) := (tr_ex P Q).choose_spec.1
theorem tr_iff {t : 𝔐.N} : Tr P Q t ↔ (t = atom (tl t) ∧ tl t < P) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ lb t < Q ∧ Tr P Q (t1 t) ∧ Tr P Q (t2 t) ∧ Tr P Q (t3 t)) := (tr_ex P Q).choose_spec.2 t

@[simp] theorem tr_atom {i : 𝔐.N} : Tr P Q (atom i) ↔ i < P := by rw [tr_iff]; simp
@[simp] theorem tr_node {j x y z : 𝔐.N} : Tr P Q (node j x y z) ↔ j < Q ∧ Tr P Q x ∧ Tr P Q y ∧ Tr P Q z := by rw [tr_iff]; simp
theorem tr_cases {t : 𝔐.N} (h : Tr P Q t) : (∃ i, i < P ∧ t = atom i) ∨ ∃ j x y z, j < Q ∧ Tr P Q x ∧ Tr P Q y ∧ Tr P Q z ∧ t = node j x y z := by
  rcases tr_iff.mp h with ⟨a, b⟩ | ⟨a, b, c, d, e⟩
  · exact .inl ⟨_, b, a⟩
  · exact .inr ⟨_, _, _, _, b, c, d, e, a⟩

/-- **Induction on trees**, for Π⁰₁ formulas. -/
theorem tr_ind {R : 𝔐.N → Prop} (h : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (a : ∀ i, i < P → R (atom i)) (b : ∀ j x y z, j < Q → Tr P Q x → Tr P Q y → Tr P Q z → R x → R y → R z → R (node j x y z)) :
    ∀ t, Tr P Q t → R t := by
  have h' : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => Tr P Q (v 0) → R (v 0) := by
    obtain ⟨θ, k, e⟩ := h
    exact ⟨_, (Sig0.ap1 (P := Tr P Q) sig_tr (.var 1)).imp k, fun v => (imp_congr_right fun _ => e v).trans ⟨fun h x k => h k x, fun h k x => h x k⟩⟩
  refine pi_strong h' fun t ih ht => ?_
  rcases tr_cases ht with ⟨i, hi, rfl⟩ | ⟨j, x, y, z, hj, hx, hy, hz, rfl⟩
  · exact a i hi
  · have n := node_ne j x y z
    exact b j x y z hj hx hy hz (ih x ((t1_node j x y z).symm.trans_lt (t1_lt n)) hx) (ih y ((t2_node j x y z).symm.trans_lt (t2_lt n)) hy) (ih z ((t3_node j x y z).symm.trans_lt (t3_lt n)) hz)
end

/-! ### The embedding relation -/

open Classical in
theorem emb_ex : ∃ E : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧
    ∀ s t, E s t ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (E s (t1 t) ∨ E s (t2 t) ∨ E s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ E (t1 s) (t1 t) ∧ E (t2 s) (t2 t) ∧ E (t3 s) (t3 t)))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun s t w => if (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (ent w (pair s (t1 t)) = 1 ∨ ent w (pair s (t2 t)) = 1 ∨ ent w (pair s (t3 t)) = 1 ∨
        (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ent w (pair (t1 s) (t1 t)) = 1 ∧ ent w (pair (t2 s) (t2 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1))) then 1 else 0) (by tdd)
  refine ⟨fun s t => F s t = 1, by rdd [hF.app2], fun s t => ?_⟩
  obtain ⟨w, hw, val⟩ := e s t
  beta_reduce
  have key : F s t = 1 ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (ent w (pair s (t1 t)) = 1 ∨ ent w (pair s (t2 t)) = 1 ∨ ent w (pair s (t3 t)) = 1 ∨
        (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ent w (pair (t1 s) (t1 t)) = 1 ∧ ent w (pair (t2 s) (t2 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1))) := by
    conv_lhs => rw [hw]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h => succ_ne_zero (0 : 𝔐.N) (by rw [zero_add]; exact h.symm)) h
  rw [key]
  refine or_congr_right (and_congr_right fun h => ?_)
  have h0 : t ≠ 0 := by rw [h]; exact node_ne _ _ _ _
  rw [val _ _ (add_lt_add_right (t1_lt h0) s), val _ _ (add_lt_add_right (t2_lt h0) s), val _ _ (add_lt_add_right (t3_lt h0) s)]
  refine or_congr_right (or_congr_right (or_congr_right (and_congr_right fun k => ?_)))
  have k0 : s ≠ 0 := by rw [k]; exact node_ne _ _ _ _
  rw [val _ _ (add_lt_add (t1_lt k0) (t1_lt h0)), val _ _ (add_lt_add (t2_lt k0) (t2_lt h0)), val _ _ (add_lt_add (t3_lt k0) (t3_lt h0))]

/-- **The embedding relation**, on all numbers. -/
def Emb (s t : 𝔐.N) : Prop := emb_ex.choose s t
theorem sig_emb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Emb (v 0) (v 1) := emb_ex.choose_spec.1
theorem emb_iff {s t : 𝔐.N} : Emb s t ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (Emb s (t1 t) ∨ Emb s (t2 t) ∨ Emb s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ Emb (t1 s) (t1 t) ∧ Emb (t2 s) (t2 t) ∧ Emb (t3 s) (t3 t)))) := emb_ex.choose_spec.2 s t

theorem emb_atom {s i : 𝔐.N} : Emb s (atom i) ↔ s = atom i := by rw [emb_iff]; simp
theorem emb_node {s j x y z : 𝔐.N} : Emb s (node j x y z) ↔ Emb s x ∨ Emb s y ∨ Emb s z ∨ ∃ x' y' z', s = node j x' y' z' ∧ Emb x' x ∧ Emb y' y ∧ Emb z' z := by
  rw [emb_iff]
  simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and]
  refine or_congr_right (or_congr_right (or_congr_right ⟨fun ⟨a, b⟩ => ⟨_, _, _, a, b⟩, ?_⟩))
  rintro ⟨x', y', z', rfl, h⟩
  simpa using h

/-- The principle KT for P constants and Q labels with three branches, in the model. -/
def KT (𝔐 : Model.{u}) [RCA0 𝔐] (P Q : 𝔐.N) : Prop := GoodPairs {t : 𝔐.N | Tr P Q t} Emb

/-! ### On ℕ -/

namespace Std
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

/-- The number 4 of ℕ, as an element of the model. -/
def four : standard.N := (4 : ℕ)

/-- The code of a tree of the chain in Lean. -/
def cd : Four → standard.N
  | .atom p => WeakBase.atom (𝔐 := standard) (p : ℕ)
  | .branch j x y z => WeakBase.node (𝔐 := standard) (j : ℕ) (cd x) (cd y) (cd z)

theorem cd_tr (s : Four) : Tr four four (cd s) := by
  induction s with
  | atom p => exact tr_atom.mpr p.isLt
  | branch j x y z a b c => exact tr_node.mpr ⟨j.isLt, a, b, c⟩
theorem cd_inj {s t : Four} (h : cd s = cd t) : s = t := by
  induction s generalizing t with
  | atom p =>
    cases t with
    | atom q => exact congrArg _ (Fin.ext (atom_inj.mp h))
    | branch => exact absurd h (atom_ne_node _ _ _ _ _)
  | branch j x y z a b c =>
    cases t with
    | atom q => exact absurd h (node_ne_atom _ _ _ _ _)
    | branch =>
      obtain ⟨e, f, g, k⟩ := node_inj.mp h
      rw [Fin.ext e, a f, b g, c k]
theorem cd_onto (t : standard.N) (h : Tr four four t) : ∃ s, cd s = t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases tr_cases h with ⟨i, hi, rfl⟩ | ⟨j, x, y, z, hj, hx, hy, hz, rfl⟩
    · exact ⟨.atom ⟨i, hi⟩, rfl⟩
    · have n := node_ne j x y z
      obtain ⟨a, rfl⟩ := ih x ((t1_node j x y z).symm.trans_lt (t1_lt n)) hx
      obtain ⟨b, rfl⟩ := ih y ((t2_node j _ y z).symm.trans_lt (t2_lt n)) hy
      obtain ⟨c, rfl⟩ := ih z ((t3_node j _ _ z).symm.trans_lt (t3_lt n)) hz
      exact ⟨.branch ⟨j, hj⟩ a b c, rfl⟩

/-- **On ℕ the embedding relation is the one of the chain.** -/
theorem emb_std {s t : Four} : WeakBase.Emb (cd s) (cd t) ↔ Four.Emb s t := by
  induction t generalizing s with
  | atom p =>
    refine emb_atom.trans ⟨fun h => ?_, fun h => by cases h; rfl⟩
    rw [cd_inj (t := .atom p) h]; exact .atom p
  | branch j x y z a b c =>
    refine emb_node.trans ?_
    rw [a, b, c]
    constructor
    · rintro (h | h | h | ⟨x', y', z', h, k⟩)
      · exact .one h
      · exact .two h
      · exact .three h
      · cases s with
        | atom q => exact absurd h (atom_ne_node _ _ _ _ _)
        | branch i u v w =>
          obtain ⟨e, rfl, rfl, rfl⟩ := node_inj.mp h
          obtain rfl : i = j := Fin.ext e
          exact .match3 (a.mp k.1) (b.mp k.2.1) (c.mp k.2.2)
    · intro h
      cases h with
      | match3 e f g => exact .inr (.inr (.inr ⟨_, _, _, rfl, a.mpr e, b.mpr f, c.mpr g⟩))
      | one e => exact .inl e
      | two e => exact .inr (.inl e)
      | three e => exact .inr (.inr (.inl e))

/-- **KT in the model ℕ is the principle of the chain.** -/
theorem kt_std : KT standard four four ↔ WellQuasiOrdered Four.Emb := by
  constructor
  · intro h f
    let G : Set ℕ := relSet (𝔐 := standard) fun x y => y = cd (f x)
    have g : IsFun (𝔐 := standard) G := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (x : ℕ) : g.val x = cd (f x) := mem_relSet (R := fun x y => y = cd (f x)).mp (g.pair_val x)
    obtain ⟨i, j, l, e⟩ := h G g fun x => by rw [v]; exact cd_tr _
    rw [v, v] at e
    exact ⟨i, j, l, emb_std.mp e⟩
  · intro h G g t
    choose f hf using fun x => cd_onto _ (t x)
    obtain ⟨i, j, l, e⟩ := h f
    exact ⟨i, j, l, by rw [← hf i, ← hf j]; exact emb_std.mpr e⟩

/-- The chain in Lean (`wo_of_tree_wqo_free`), from KT of the model ℕ. -/
theorem no_descent_std (w : KT standard four four) : ¬ ∃ a : ℕ → QiCode, ∀ n, before (a (n + 1)) (a n) := fun ⟨a, h⟩ =>
  RoadFiniteProof.Aud.wo_of_tree_wqo_free Set.univ Set.univ (fun _ _ => Set.mem_univ _) (fun f _ => kt_std.mp w f) ⟨a, Set.mem_univ _, h⟩
end Std

end LogicUnity.CrossRepo.WeakBase

#print axioms LogicUnity.CrossRepo.WeakBase.Std.no_descent_std
