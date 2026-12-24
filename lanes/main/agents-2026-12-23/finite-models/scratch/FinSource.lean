import FinScript

/-!
# WEAK BASE, finite objects: sources, their expressions and trees, in every model of RCA₀ (sections 2 and 3 of the paper proof)

* Sources: 0 (the seed), `rai t` (raise t), `mov p q K w` (K a list of sources, w a word); each number is a source.
* `sm E s`: the sum of the script s over the list E of expressions. `sA T s`: the tree of the script s over the list T of trees (for the empty list: the function E of the paper proof).
* `cp n p`: the expression p⟨n⟩, `cpl n K` the list of the K_i⟨n⟩; `sh p`: the tree of p, `shl K` the list of the trees. All with their clauses.
* `sLt p q`: the comparison p⟨0⟩ < q⟨0⟩; it is a strict order with transitivity (L1 for sources). `sh_tr`: sh p is a tree of the signature Σ (four constants, four labels).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The sum of a script -/

open Classical in
theorem sm_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ i t, F i t = scr t 0 (if tl t < leng i then tm (nth i (tl t) + 1) 0 0 else tm 0 0 0) (sadd (F i (pa t)) (F i (pb t))) (smul (F i (pa t)) (cf (pb t))) :=
  rec_scr (z := fun _ _ => 0) (a := fun i t => if tl t < leng i then tm (nth i (tl t) + 1) 0 0 else tm 0 0 0) (b := fun _ _ x y => sadd x y) (c := fun _ t x _ => smul x (cf (pb t)))
    (.const _) (by simp only [tm]; odd [fn_leng.app1, fn_nth.app2]) (by rdd [fn_sadd.app2]) (by sdd [fn_smul.app2, fn_cf.app1])
/-- **sum_K s**, for the list E of the expressions of K. -/
noncomputable def sm (E s : 𝔐.N) : 𝔐.N := sm_ex.choose E s
theorem fn_sm : Fn fun v : Fin 2 → 𝔐.N => sm (v 0) (v 1) := sm_ex.choose_spec.1
section
variable (E p s t : 𝔐.N)
@[simp] theorem sm_nil : sm E 0 = 0 := by rw [sm, sm_ex.choose_spec.2, scr_nil]
open Classical in
theorem sm_say : sm E (say p) = if p < leng E then tm (nth E p + 1) 0 0 else tm 0 0 0 := by rw [sm, sm_ex.choose_spec.2, scr_say, tl_say]
@[simp] theorem sm_seq : sm E (seq s t) = sadd (sm E s) (sm E t) := by rw [sm, sm_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
@[simp] theorem sm_loop : sm E (loop s t) = smul (sm E s) (cf t) := by rw [sm, sm_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl
end

/-! ### The tree of a script -/

open Classical in
theorem sA_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ T t, F T t = scr t (atom 0) (if tl t < leng T then nth T (tl t) else atom 1) (node 0 (F T (pa t)) (F T (pb t)) (atom 0)) (if lv (pa t) = 0 then atom 0 else node 1 (F T (pa t)) (F 0 (pb t)) (atom 0)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun T t s => scr t (atom 0) (if tl t < leng T then nth T (tl t) else atom 1) (node 0 (ent s (pair T (pa t))) (ent s (pair T (pb t))) (atom 0))
    (if lv (pa t) = 0 then atom 0 else node 1 (ent s (pair T (pa t))) (ent s (pair 0 (pb t))) (atom 0))) (by sdd [fn_leng.app1, fn_nth.app2, fn_lv.app1])
  refine ⟨F, hF, fun i t => ?_⟩
  obtain ⟨s, h, val⟩ := e i t
  rw [h]
  exact scr_congr (fun h => by rw [val _ _ (add_lt_add_right (pa_lt h) i), val _ _ (add_lt_add_right (pb_lt h) i)])
    fun h => by rw [val _ _ (add_lt_add_right (pa_lt h) i), val 0 _ (add_lt_add_of_le_of_lt (_root_.zero_le (a := i)) (pb_lt h))]
/-- The tree of a script over a list T of trees. -/
noncomputable def sA (T s : 𝔐.N) : 𝔐.N := sA_ex.choose T s
theorem fn_sA : Fn fun v : Fin 2 → 𝔐.N => sA (v 0) (v 1) := sA_ex.choose_spec.1
section
variable (T p s t : 𝔐.N)
@[simp] theorem sA_nil : sA T 0 = atom 0 := by rw [sA, sA_ex.choose_spec.2, scr_nil]
open Classical in
theorem sA_say : sA T (say p) = if p < leng T then nth T p else atom 1 := by rw [sA, sA_ex.choose_spec.2, scr_say, tl_say]
/-- In an exponent each letter gives the constant 1. -/
theorem sA_say' : sA 0 (say p) = atom 1 := by rw [sA_say, leng_nil, if_neg (not_lt_zero p)]
@[simp] theorem sA_seq : sA T (seq s t) = node 0 (sA T s) (sA T t) (atom 0) := by rw [sA, sA_ex.choose_spec.2, scr_seq, pa_seq, pb_seq]; rfl
open Classical in
theorem sA_loop : sA T (loop s t) = if lv s = 0 then atom 0 else node 1 (sA T s) (sA 0 t) (atom 0) := by rw [sA, sA_ex.choose_spec.2, scr_loop, pa_loop, pb_loop]; rfl
end

/-! ### Sources -/

def rai (t : 𝔐.N) : 𝔐.N := cons 0 t
def mov (p q K w : 𝔐.N) : 𝔐.N := cons 1 (cons p (cons q (cons K w)))
/-- The parts of a move. -/
noncomputable def mp1 (x : 𝔐.N) : 𝔐.N := hd (tl x)
noncomputable def mp2 (x : 𝔐.N) : 𝔐.N := hd (tl (tl x))
noncomputable def mpk (x : 𝔐.N) : 𝔐.N := hd (tl (tl (tl x)))
noncomputable def mpw (x : 𝔐.N) : 𝔐.N := tl (tl (tl (tl x)))
section
variable (p q K w t : 𝔐.N)
@[simp] theorem mp1_mov : mp1 (mov p q K w) = p := by simp [mp1, mov]
@[simp] theorem mp2_mov : mp2 (mov p q K w) = q := by simp [mp2, mov]
@[simp] theorem mpk_mov : mpk (mov p q K w) = K := by simp [mpk, mov]
@[simp] theorem mpw_mov : mpw (mov p q K w) = w := by simp [mpw, mov]
@[simp] theorem tl_rai : tl (rai t) = t := tl_cons _ _
end
theorem mp_lt {x : 𝔐.N} (h : x ≠ 0) : mp1 x < x ∧ mp2 x < x ∧ mpk x < x ∧ mpw x < x :=
  ⟨(hd_le _).trans_lt (tl_lt h), (hd_le _).trans_lt ((tl_le _).trans_lt (tl_lt h)), (hd_le _).trans_lt ((tl_le _).trans_lt ((tl_le _).trans_lt (tl_lt h))),
    (tl_le _).trans_lt ((tl_le _).trans_lt ((tl_le _).trans_lt (tl_lt h)))⟩
open Classical in
/-- Cases on the last constructor of the source x. -/
noncomputable def src (x z a b : 𝔐.N) : 𝔐.N := if x = 0 then z else if hd x = 0 then a else b
section
variable (z a b p q K w t : 𝔐.N)
@[simp] theorem src_seed : src 0 z a b = z := if_pos rfl
@[simp] theorem src_rai : src (rai t) z a b = a := by rw [src, rai, if_neg (cons_ne _ _), hd_cons, if_pos rfl]
@[simp] theorem src_mov : src (mov p q K w) z a b = b := by rw [src, mov, if_neg (cons_ne _ _), hd_cons, if_neg one_ne]
end
theorem src_congr {x z a a' b b' : 𝔐.N} (ha : x ≠ 0 → a = a') (hb : x ≠ 0 → b = b') : src x z a b = src x z a' b' := by
  by_cases h : x = 0
  · simp [src, h]
  · rw [ha h, hb h]
namespace Fn
variable {F G H K : (Fin n → 𝔐.N) → 𝔐.N}
theorem src (h : Fn F) (a : Fn G) (b : Fn H) (c : Fn K) : Fn fun v => src (F v) (G v) (H v) (K v) := .ite (Fn.eqF h (.const 0)) a (.ite (Fn.eqF h.hd (.const 0)) b c)
theorem mp1 (h : Fn F) : Fn fun v => mp1 (F v) := h.tl.hd
theorem mp2 (h : Fn F) : Fn fun v => mp2 (F v) := h.tl.tl.hd
theorem mpk (h : Fn F) : Fn fun v => mpk (F v) := h.tl.tl.tl.hd
theorem mpw (h : Fn F) : Fn fun v => mpw (F v) := h.tl.tl.tl.tl
theorem mv (h : Fn F) (a : Fn G) (b : Fn H) (c : Fn K) : Fn fun v => mv (F v) (G v) (H v) (K v) := .cons h (.cons a (.cons b c))
end Fn

/-! ### The expression of a source -/

open Classical in
theorem cp_ex : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    (∀ n x, C n x = src x 0 (C (n + 1) (tl x)) (mv n (C n (mp1 x)) (C n (mp2 x)) (sm (L n (mpk x)) (rd (leng (mpk x)) (mpw x))))) ∧ ∀ n l, L n l = if l = 0 then 0 else cons (C n (hd l)) (L n (tl l)) := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun n x s => pair
      (src x 0 (fst (ent s (pair (n + 1) (tl x)))) (mv n (fst (ent s (pair n (mp1 x)))) (fst (ent s (pair n (mp2 x)))) (sm (snd (ent s (pair n (mpk x)))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (ent s (pair n (hd x)))) (snd (ent s (pair n (tl x))))))
    (by tdd [Fn.src, Fn.mv, Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw, fn_sm.app2, fn_rd.app2, fn_leng.app1])
  refine ⟨fun n x => fst (F n x), fun n x => snd (F n x), by rdd [hF.app2], by rdd [hF.app2], fun n x => ?_, fun n l => ?_⟩
  · obtain ⟨s, h, val⟩ := e n x
    beta_reduce
    rw [h, fst_pair]
    refine src_congr (fun h => by rw [val _ _ le_rfl (tl_lt h)]) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [val _ _ le_self_add a, val _ _ le_self_add b, val _ _ le_self_add c]
  · obtain ⟨s, h, val⟩ := e n l
    beta_reduce
    rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ _ le_self_add (hd_lt h), val _ _ le_self_add (tl_lt h)]
/-- **The expression p⟨n⟩ of the source p at the stage n.** -/
noncomputable def cp (n p : 𝔐.N) : 𝔐.N := cp_ex.choose n p
/-- The expressions of a list of sources. -/
noncomputable def cpl (n l : 𝔐.N) : 𝔐.N := cp_ex.choose_spec.choose n l
theorem fn_cp : Fn fun v : Fin 2 → 𝔐.N => cp (v 0) (v 1) := cp_ex.choose_spec.choose_spec.1
theorem fn_cpl : Fn fun v : Fin 2 → 𝔐.N => cpl (v 0) (v 1) := cp_ex.choose_spec.choose_spec.2.1
section
variable (n p q K w t a l : 𝔐.N)
@[simp] theorem cp_seed : cp n 0 = 0 := by rw [cp, cp_ex.choose_spec.choose_spec.2.2.1, src_seed]
/-- The clause in which the stage changes. -/
@[simp] theorem cp_rai : cp n (rai t) = cp (n + 1) t := by rw [cp, cp_ex.choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem cp_mov : cp n (mov p q K w) = mv n (cp n p) (cp n q) (sm (cpl n K) (rd (leng K) w)) := by
  rw [cp, cp_ex.choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem cpl_nil : cpl n 0 = 0 := by rw [cpl, cp_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem cpl_cons : cpl n (cons a l) = cons (cp n a) (cpl n l) := by rw [cpl, cp_ex.choose_spec.choose_spec.2.2.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
end

/-! ### The tree of a source -/

open Classical in
theorem sh_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ x, C x = src x (atom (1 + 1)) (node (1 + 1 + 1) (atom 0) (atom 0) (C (tl x))) (node (1 + 1) (C (mp1 x)) (C (mp2 x)) (sA (L (mpk x)) (rd (leng (mpk x)) (mpw x))))) ∧
    ∀ l, L l = if l = 0 then 0 else cons (C (hd l)) (L (tl l)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => pair
      (src x (atom (1 + 1)) (node (1 + 1 + 1) (atom 0) (atom 0) (fst (ent s (tl x)))) (node (1 + 1) (fst (ent s (mp1 x))) (fst (ent s (mp2 x))) (sA (snd (ent s (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (ent s (hd x))) (snd (ent s (tl x)))))
    (by tdd [Fn.src, Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw, fn_sA.app2, fn_rd.app2, fn_leng.app1])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun x => ?_, fun l => ?_⟩
  · obtain ⟨s, h, val⟩ := e x
    beta_reduce
    rw [h, fst_pair]
    refine src_congr (fun h => by rw [val _ (tl_lt h)]) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [val _ a, val _ b, val _ c]
  · obtain ⟨s, h, val⟩ := e l
    beta_reduce
    rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ (hd_lt h), val _ (tl_lt h)]
/-- **The tree of a source.** -/
noncomputable def sh (p : 𝔐.N) : 𝔐.N := sh_ex.choose p
/-- The trees of a list of sources. -/
noncomputable def shl (l : 𝔐.N) : 𝔐.N := sh_ex.choose_spec.choose l
theorem fn_sh : Fn fun v : Fin 1 → 𝔐.N => sh (v 0) := sh_ex.choose_spec.choose_spec.1
theorem fn_shl : Fn fun v : Fin 1 → 𝔐.N => shl (v 0) := sh_ex.choose_spec.choose_spec.2.1
section
variable (p q K w t a l : 𝔐.N)
@[simp] theorem sh_seed : sh (0 : 𝔐.N) = atom (1 + 1) := by rw [sh, sh_ex.choose_spec.choose_spec.2.2.1, src_seed]
@[simp] theorem sh_rai : sh (rai t) = node (1 + 1 + 1) (atom 0) (atom 0) (sh t) := by rw [sh, sh_ex.choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem sh_mov : sh (mov p q K w) = node (1 + 1) (sh p) (sh q) (sA (shl K) (rd (leng K) w)) := by
  rw [sh, sh_ex.choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem shl_nil : shl (0 : 𝔐.N) = 0 := by rw [shl, sh_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem shl_cons : shl (cons a l) = cons (sh a) (shl l) := by rw [shl, sh_ex.choose_spec.choose_spec.2.2.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
end

/-! ### The trees are trees of Σ -/

/-- The number 4 of the model. -/
def sig4 : 𝔐.N := 1 + 1 + 1 + 1
theorem lt_sig4 : (0 : 𝔐.N) < sig4 ∧ (1 : 𝔐.N) < sig4 ∧ (1 + 1 : 𝔐.N) < sig4 ∧ (1 + 1 + 1 : 𝔐.N) < sig4 := by
  have a := lt_succ_self (1 + 1 + 1 : 𝔐.N); have b := lt_succ_self (1 + 1 : 𝔐.N); have c := lt_succ_self (1 : 𝔐.N)
  have d : (0 : 𝔐.N) < 1 := (lt_succ_self (0 : 𝔐.N)).trans_eq (_root_.zero_add _)
  exact ⟨d.trans (c.trans (b.trans a)), c.trans (b.trans a), b.trans a, a⟩

/-- Cases for a script: nil, or one of the three constructors with smaller parts, as far as `scr` can see. -/
theorem sA_tr (T s : 𝔐.N) (hT : ∀ i, i < leng T → Tr sig4 sig4 (nth T i)) : Tr sig4 sig4 (sA T s) := by
  obtain ⟨a0, a1, a2, a3⟩ := lt_sig4 (𝔐 := 𝔐)
  have hE := (sA_ex (𝔐 := 𝔐)).choose_spec.2
  have key : ∀ s, Tr sig4 sig4 (sA T s) ∧ Tr sig4 sig4 (sA 0 s) := by
    refine strong1 (by tdd [sig_tr.ap1, fn_sA.app2]) fun s ih => ?_
    have one (T' : 𝔐.N) (hT' : ∀ i, i < leng T' → Tr sig4 sig4 (nth T' i)) (ih' : ∀ y, y < s → Tr sig4 sig4 (sA T' y)) : Tr sig4 sig4 (sA T' s) := by
      rw [sA, hE]; unfold scr
      split_ifs with h h1 h2 h3 h4
      · exact tr_atom.mpr a0
      · exact hT' _ h2
      · exact tr_atom.mpr a1
      · exact tr_node.mpr ⟨a0, ih' _ (pa_lt h), ih' _ (pb_lt h), tr_atom.mpr a0⟩
      · exact tr_atom.mpr a0
      · exact tr_node.mpr ⟨a1, ih' _ (pa_lt h), (ih _ (pb_lt h)).2, tr_atom.mpr a0⟩
    exact ⟨one T hT fun y l => (ih y l).1, one 0 (fun i h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)) fun y l => (ih y l).2⟩
  exact (key s).1

/-- **The tree of each source is a tree of Σ.** -/
theorem sh_tr (p : 𝔐.N) : Tr sig4 sig4 (sh p) := by
  obtain ⟨a0, a1, a2, a3⟩ := lt_sig4 (𝔐 := 𝔐)
  have hE := (sh_ex (𝔐 := 𝔐)).choose_spec.choose_spec.2.2
  have key : ∀ x : 𝔐.N, ∀ i, Tr sig4 sig4 (sh x) ∧ (i < leng (shl x) → Tr sig4 sig4 (nth (shl x) i)) := by
    refine strong2 (by tdd [sig_tr.ap1, fn_sh.app1, fn_shl.app1, fn_nth.app2, fn_leng.app1]) fun x ih i => ⟨?_, ?_⟩
    · rw [sh, hE.1]; unfold src
      split_ifs with h h1
      · exact tr_atom.mpr a2
      · exact tr_node.mpr ⟨a3, tr_atom.mpr a0, tr_atom.mpr a0, (ih _ (tl_lt h) 0).1⟩
      · obtain ⟨a, b, c, -⟩ := mp_lt h
        exact tr_node.mpr ⟨a2, (ih _ a 0).1, (ih _ b 0).1, sA_tr _ _ fun i => (ih _ c i).2⟩
    · have e : shl x = if x = 0 then 0 else cons (sh (hd x)) (shl (tl x)) := hE.2 x
      rw [e]
      split_ifs with h
      · intro l; rw [leng_nil] at l; exact absurd l (not_lt_zero _)
      · rcases zero_or_succ i with rfl | ⟨j, rfl⟩
        · intro _; rw [nth_zero]; exact (ih _ (hd_lt h) 0).1
        · rw [leng_cons, nth_succ]; exact fun l => (ih _ (tl_lt h) j).2 (lt_of_add_lt_add_right l)
  exact (key p 0).1

/-! ### The order of sources -/

/-- p⟨0⟩ < q⟨0⟩. -/
def sLt (p q : 𝔐.N) : Prop := cE (cp 0 p) (cp 0 q) = .lt
theorem sig_sLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => sLt (v 0) (v 1) := OFn.sig (by odd [ofn_cE.app2, fn_cp.app2]) .lt
/-- **L1 for sources**: transitivity and irreflexivity. -/
theorem sLt_trans {p q r : 𝔐.N} (h : sLt p q) (k : sLt q r) : sLt p r := cE_lt_trans h k
theorem sLt_irrefl (p : 𝔐.N) : ¬ sLt p p := cE_irrefl _

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.sh_tr
#print axioms LogicUnity.CrossRepo.WeakBase.cp_mov
