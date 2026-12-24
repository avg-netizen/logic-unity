import FinSum

/-!
# WEAK BASE, finite objects: an embedding of the trees does not lower the value, in every model of RCA₀ (section 7 of the paper proof)

* `od x`, `vl n x`: the notation and the sum of a tree x at the stage n; `lT x` (live).
* `Ex`, `Am`, `Sr`: exponent, amount, tree of a source, as Δ⁰₁ classes given by recursion on the tree.
* (V1) `lT_iff`, (V2) `sr_val`, (V3) `ex_am`, `ex_pb`, (V4) `go_vl`.
* **(C0)** `sr_sh`, `vl_sh`: the tree of each source p is in `Sr`, and its value at the stage n is [(p⟨n⟩,0)].
* **(7)** `stage_mono`, **(Ord)** `od_mono`, **(b\*)** `emb_mono`, and **(b)** `cover_mono`: sh p ⊴ sh q ⇒ p⟨n⟩ ≤ q⟨n⟩.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Cases on a tree -/

theorem three_ne : (1 + 1 + 1 : 𝔐.N) ≠ 0 ∧ (1 + 1 + 1 : 𝔐.N) ≠ 1 ∧ (1 + 1 + 1 : 𝔐.N) ≠ 1 + 1 :=
  ⟨succ_ne_zero _, fun h => two_ne.1 (succ_inj _ _ (h.trans (_root_.zero_add _).symm)), fun h => two_ne.2 (succ_inj _ _ h)⟩

open Classical in
/-- Cases on x: the constants 1 and 2, the labels 0 to 3; z for all else. -/
noncomputable def kn (x z a b c0 c1 c2 c3 : 𝔐.N) : 𝔐.N :=
  if x = 0 then z else if hd x = 0 then (if tl x = 1 then a else if tl x = 1 + 1 then b else z) else if lb x = 0 then c0 else if lb x = 1 then c1 else if lb x = 1 + 1 then c2 else c3
section
variable (z a b c0 c1 c2 c3 p q r : 𝔐.N)
@[simp] theorem hd_atom : hd (atom p) = 0 := hd_cons _ _
@[simp] theorem hd_node (j : 𝔐.N) : hd (node j p q r) = j + 1 := hd_cons _ _
@[simp] theorem atom_ne : atom p ≠ 0 := cons_ne _ _
@[simp] theorem kn_a0 : kn (atom 0) z a b c0 c1 c2 c3 = z := by rw [kn, if_neg (atom_ne _), if_pos (hd_atom _), tl_atom, if_neg one_ne.symm, if_neg two_ne.1.symm]
@[simp] theorem kn_a1 : kn (atom 1) z a b c0 c1 c2 c3 = a := by rw [kn, if_neg (atom_ne _), if_pos (hd_atom _), tl_atom, if_pos rfl]
@[simp] theorem kn_a2 : kn (atom (1 + 1)) z a b c0 c1 c2 c3 = b := by rw [kn, if_neg (atom_ne _), if_pos (hd_atom _), tl_atom, if_neg two_ne.2, if_pos rfl]
@[simp] theorem kn_n0 : kn (node 0 p q r) z a b c0 c1 c2 c3 = c0 := by rw [kn, if_neg (node_ne _ _ _ _), hd_node, if_neg (succ_ne_zero _), lb_node, if_pos rfl]
@[simp] theorem kn_n1 : kn (node 1 p q r) z a b c0 c1 c2 c3 = c1 := by rw [kn, if_neg (node_ne _ _ _ _), hd_node, if_neg (succ_ne_zero _), lb_node, if_neg one_ne, if_pos rfl]
@[simp] theorem kn_n2 : kn (node (1 + 1) p q r) z a b c0 c1 c2 c3 = c2 := by
  rw [kn, if_neg (node_ne _ _ _ _), hd_node, if_neg (succ_ne_zero _), lb_node, if_neg two_ne.1, if_neg two_ne.2, if_pos rfl]
@[simp] theorem kn_n3 : kn (node (1 + 1 + 1) p q r) z a b c0 c1 c2 c3 = c3 := by
  rw [kn, if_neg (node_ne _ _ _ _), hd_node, if_neg (succ_ne_zero _), lb_node, if_neg three_ne.1, if_neg three_ne.2.1, if_neg three_ne.2.2]
end
theorem kn_congr {x z a b c0 c1 c2 c3 d0 d1 d2 d3 : 𝔐.N} (h : x ≠ 0 → c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3) : kn x z a b c0 c1 c2 c3 = kn x z a b d0 d1 d2 d3 := by
  by_cases k : x = 0
  · simp [kn, k]
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h k; rfl
theorem kn_cases (x : 𝔐.N) : (∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = z) ∨ (∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = a) ∨ (∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = b) ∨
    x ≠ 0 ∧ ((∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = c0) ∨ (∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = c1) ∨ (∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = c2) ∨
      ∀ z a b c0 c1 c2 c3 : 𝔐.N, kn x z a b c0 c1 c2 c3 = c3) := by
  by_cases h : x = 0
  · exact .inl fun _ _ _ _ _ _ _ => by rw [kn, if_pos h]
  by_cases h1 : hd x = 0
  · by_cases h2 : tl x = 1
    · exact .inr (.inl fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_pos h1, if_pos h2])
    by_cases h3 : tl x = 1 + 1
    · exact .inr (.inr (.inl fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_pos h1, if_neg h2, if_pos h3]))
    · exact .inl fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_pos h1, if_neg h2, if_neg h3]
  refine .inr (.inr (.inr ⟨h, ?_⟩))
  by_cases h2 : lb x = 0
  · exact .inl fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_neg h1, if_pos h2]
  by_cases h3 : lb x = 1
  · exact .inr (.inl fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_neg h1, if_neg h2, if_pos h3])
  by_cases h4 : lb x = 1 + 1
  · exact .inr (.inr (.inl fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_neg h1, if_neg h2, if_neg h3, if_pos h4]))
  · exact .inr (.inr (.inr fun _ _ _ _ _ _ _ => by rw [kn, if_neg h, if_neg h1, if_neg h2, if_neg h3, if_neg h4]))
theorem Fn.kn {X Z A B C0 C1 C2 C3 : (Fin n → 𝔐.N) → 𝔐.N} (x : Fn X) (z : Fn Z) (a : Fn A) (b : Fn B) (c0 : Fn C0) (c1 : Fn C1) (c2 : Fn C2) (c3 : Fn C3) :
    Fn fun v => kn (X v) (Z v) (A v) (B v) (C0 v) (C1 v) (C2 v) (C3 v) :=
  .ite (Fn.eqF x (.const 0)) z (.ite (Fn.eqF x.hd (.const 0)) (.ite (Fn.eqF x.tl (.const 1)) a (.ite (Fn.eqF x.tl (.const (1 + 1))) b z))
    (.ite (Fn.eqF x.lb (.const 0)) c0 (.ite (Fn.eqF x.lb (.const 1)) c1 (.ite (Fn.eqF x.lb (.const (1 + 1))) c2 c3))))

/-! ### Values -/

theorem od_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = kn x 0 (om 0 0 0) 0 (ad (F (t1 x)) (F (t2 x))) (mp (F (t1 x)) (F (t2 x))) 0 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => kn x 0 (om 0 0 0) 0 (ad (ent s (t1 x)) (ent s (t2 x))) (mp (ent s (t1 x)) (ent s (t2 x))) 0 0) (by tdd [Fn.kn, fn_ad.app2, fn_mp.app2])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; exact kn_congr fun h => by rw [val _ (t1_lt h), val _ (t2_lt h)]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- **The notation of a tree.** -/
noncomputable def od (x : 𝔐.N) : 𝔐.N := od_ex.choose x
theorem fn_od : Fn fun v : Fin 1 → 𝔐.N => od (v 0) := od_ex.choose_spec.1
theorem od_def (x : 𝔐.N) : od x = kn x 0 (om 0 0 0) 0 (ad (od (t1 x)) (od (t2 x))) (mp (od (t1 x)) (od (t2 x))) 0 0 := od_ex.choose_spec.2 x

open Classical in
theorem lT_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = kn x 0 1 1 (if F (t1 x) = 0 then F (t2 x) else F (t1 x)) (F (t1 x)) 1 (F (t3 x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => kn x 0 1 1 (if ent s (t1 x) = 0 then ent s (t2 x) else ent s (t1 x)) (ent s (t1 x)) 1 (ent s (t3 x))) (by tdd [Fn.kn])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; exact kn_congr fun h => by rw [val _ (t1_lt h), val _ (t2_lt h), val _ (t3_lt h)]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- live: different from 0. -/
noncomputable def lT (x : 𝔐.N) : 𝔐.N := lT_ex.choose x
theorem fn_lT : Fn fun v : Fin 1 → 𝔐.N => lT (v 0) := lT_ex.choose_spec.1
open Classical in
theorem lT_def (x : 𝔐.N) : lT x = kn x 0 1 1 (if lT (t1 x) = 0 then lT (t2 x) else lT (t1 x)) (lT (t1 x)) 1 (lT (t3 x)) := lT_ex.choose_spec.2 x

theorem vl_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ n x, F n x = kn x 0 (tm 0 0 0) (tm (0 + 1) 0 0) (sadd (F n (t1 x)) (F n (t2 x))) (smul (F n (t1 x)) (od (t2 x)))
    (tm (mv n (ato (F n (t1 x))) (ato (F n (t2 x))) (F n (t3 x)) + 1) 0 0) (F (n + 1) (t3 x)) := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun n x s => kn x 0 (tm 0 0 0) (tm (0 + 1) 0 0) (sadd (ent s (pair n (t1 x))) (ent s (pair n (t2 x)))) (smul (ent s (pair n (t1 x))) (od (t2 x)))
    (tm (mv n (ato (ent s (pair n (t1 x)))) (ato (ent s (pair n (t2 x)))) (ent s (pair n (t3 x))) + 1) 0 0) (ent s (pair (n + 1) (t3 x)))) (by simp only [tm]; tdd [Fn.kn, fn_sadd.app2, fn_smul.app2, fn_od.app1, Fn.mv, Fn.ato])
  refine ⟨F, hF, fun n x => ?_⟩
  obtain ⟨s, h, val⟩ := e n x
  rw [h]
  exact kn_congr fun h => by rw [val _ _ le_self_add (t1_lt h), val _ _ le_self_add (t2_lt h), val _ _ le_self_add (t3_lt h), val _ _ le_rfl (t3_lt h)]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- **The value of the tree x at the stage n**, a sum. -/
noncomputable def vl (n x : 𝔐.N) : 𝔐.N := vl_ex.choose n x
theorem fn_vl : Fn fun v : Fin 2 → 𝔐.N => vl (v 0) (v 1) := vl_ex.choose_spec.1
theorem vl_def (n x : 𝔐.N) : vl n x = kn x 0 (tm 0 0 0) (tm (0 + 1) 0 0) (sadd (vl n (t1 x)) (vl n (t2 x))) (smul (vl n (t1 x)) (od (t2 x)))
    (tm (mv n (ato (vl n (t1 x))) (ato (vl n (t2 x))) (vl n (t3 x)) + 1) 0 0) (vl (n + 1) (t3 x)) := vl_ex.choose_spec.2 n x
section
variable (n a b c : 𝔐.N)
@[simp] theorem od_a0 : od (atom 0 : 𝔐.N) = 0 := by rw [od_def, kn_a0]
@[simp] theorem od_a1 : od (atom 1 : 𝔐.N) = om 0 0 0 := by rw [od_def, kn_a1]
@[simp] theorem od_n0 : od (node 0 a b c) = ad (od a) (od b) := by rw [od_def, kn_n0, t1_node, t2_node]
@[simp] theorem od_n1 : od (node 1 a b c) = mp (od a) (od b) := by rw [od_def, kn_n1, t1_node, t2_node]
@[simp] theorem vl_a0 : vl n (atom 0) = 0 := by rw [vl_def, kn_a0]
@[simp] theorem vl_a1 : vl n (atom 1) = tm 0 0 0 := by rw [vl_def, kn_a1]
@[simp] theorem vl_a2 : vl n (atom (1 + 1)) = tm (0 + 1) 0 0 := by rw [vl_def, kn_a2]
@[simp] theorem vl_n0 : vl n (node 0 a b c) = sadd (vl n a) (vl n b) := by rw [vl_def, kn_n0, t1_node, t2_node]
@[simp] theorem vl_n1 : vl n (node 1 a b c) = smul (vl n a) (od b) := by rw [vl_def, kn_n1, t1_node, t2_node]
@[simp] theorem vl_n2 : vl n (node (1 + 1) a b c) = tm (mv n (ato (vl n a)) (ato (vl n b)) (vl n c) + 1) 0 0 := by rw [vl_def, kn_n2, t1_node, t2_node, t3_node]
@[simp] theorem vl_n3 : vl n (node (1 + 1 + 1) a b c) = vl (n + 1) c := by rw [vl_def, kn_n3, t3_node]
end

theorem nf_od (x : 𝔐.N) : NF (od x) := by
  refine strong1 (R := fun x => NF (od x)) (by odd [sig_nf.ap1, fn_od.app1]) (fun x ih => ?_) x
  rw [od_def]
  rcases kn_cases x with h | h | h | ⟨x0, h | h | h | h⟩ <;> rw [h]
  · exact nf_zero
  · exact nf_one
  · exact nf_zero
  · exact nf_ad (ih _ (t1_lt x0)) (ih _ (t2_lt x0))
  · exact nf_mp (ih _ (t1_lt x0)) (ih _ (t2_lt x0))
  · exact nf_zero
  · exact nf_zero
/-- The notation of a tree, as an element of the order. -/
noncomputable def oN (x : 𝔐.N) : NT 𝔐 := ⟨od x, nf_od x⟩
theorem oN_a0 : oN (atom 0 : 𝔐.N) = 0 := NT.ext od_a0
theorem oN_n0 (a b c : 𝔐.N) : oN (node 0 a b c) = oN a + oN b := NT.ext (od_n0 _ _ _)
theorem oN_n1 (a b c : 𝔐.N) : oN (node 1 a b c) = NT.mw (oN a) (oN b) := NT.ext (od_n1 _ _ _)

/-- **(V4)**, for all numbers. -/
theorem go_vl (n x : 𝔐.N) : Go (vl n x) := by
  refine strong2 (R := fun x n => Go (vl n x)) (by odd [sig_go.ap1, fn_vl.app2]) (fun x ih n => ?_) x n
  rw [vl_def]
  rcases kn_cases x with h | h | h | ⟨x0, h | h | h | h⟩ <;> rw [h]
  · exact go_nil
  · exact go_one nf_zero
  · exact go_one nf_zero
  · exact go_sadd (ih _ (t1_lt x0) _) (ih _ (t2_lt x0) _)
  · exact go_smul (ih _ (t1_lt x0) _) (nf_od _)
  · exact go_one nf_zero
  · exact ih _ (t3_lt x0) _
/-- **(V1)**, for all numbers. -/
theorem lT_iff (n x : 𝔐.N) : lT x ≠ 0 ↔ vl n x ≠ 0 := by
  refine strong2 (R := fun x n => lT x ≠ 0 ↔ vl n x ≠ 0) (by odd [fn_lT.app1, fn_vl.app2]) (fun x ih n => ?_) x n
  rw [lT_def, vl_def]
  rcases kn_cases x with h | h | h | ⟨x0, h | h | h | h⟩ <;> rw [h, h]
  · exact iff_of_true one_ne (tm_ne _ _ _)
  · exact iff_of_true one_ne (tm_ne _ _ _)
  · rw [sadd_ne, ← ih _ (t1_lt x0), ← ih _ (t2_lt x0)]; by_cases k : lT (t1 x) = 0 <;> simp [k]
  · rw [smul_ne]; exact ih _ (t1_lt x0) _
  · exact iff_of_true one_ne (tm_ne _ _ _)
  · exact ih _ (t3_lt x0) _

/-! ### The three tests -/

section
variable (e a c : 𝔐.N → Prop) (x : 𝔐.N)
/-- The clauses of the three tests. -/
def CE : Prop := x = atom 0 ∨ x = atom 1 ∨ x = node 0 (t1 x) (t2 x) (atom 0) ∧ e (t1 x) ∧ e (t2 x) ∨ x = node 1 (t1 x) (t2 x) (atom 0) ∧ e (t1 x) ∧ e (t2 x) ∧ lT (t1 x) ≠ 0
def CS : Prop := x = atom (1 + 1) ∨ x = node (1 + 1) (t1 x) (t2 x) (t3 x) ∧ c (t1 x) ∧ c (t2 x) ∧ a (t3 x) ∨ x = node (1 + 1 + 1) (atom 0) (atom 0) (t3 x) ∧ c (t3 x)
def CA : Prop := CS a c x ∨ x = atom 0 ∨ x = atom 1 ∨ x = node 0 (t1 x) (t2 x) (atom 0) ∧ a (t1 x) ∧ a (t2 x) ∨ x = node 1 (t1 x) (t2 x) (atom 0) ∧ a (t1 x) ∧ e (t2 x) ∧ lT (t1 x) ≠ 0
end
theorem C_congr {e a c e' a' c' : 𝔐.N → Prop} {x : 𝔐.N} (h : ∀ y, y < x → (e y ↔ e' y) ∧ (a y ↔ a' y) ∧ (c y ↔ c' y)) : (CE e x ↔ CE e' x) ∧ (CS a c x ↔ CS a' c' x) ∧ (CA e a c x ↔ CA e' a' c' x) := by
  by_cases x0 : x = 0
  · subst x0; simp [CE, CS, CA, (atom_ne _).symm, (node_ne _ _ _ _).symm]
  · obtain ⟨a1, a2, a3⟩ := h _ (t1_lt x0); obtain ⟨b1, b2, b3⟩ := h _ (t2_lt x0); obtain ⟨c1, c2, c3⟩ := h _ (t3_lt x0)
    simp only [CE, CS, CA, a1, a2, a3, b1, b2, b3, c2, c3, and_self]
open Classical in
theorem cl_ex : ∃ E A S : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => E (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => A (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧
    (∀ x, E x ↔ CE E x) ∧ (∀ x, S x ↔ CS A S x) ∧ ∀ x, A x ↔ CA E A S x := by
  let e (s y : 𝔐.N) : Prop := fst (ent s y) = 1
  let a (s y : 𝔐.N) : Prop := fst (snd (ent s y)) = 1
  let c (s y : 𝔐.N) : Prop := snd (snd (ent s y)) = 1
  have s1 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => CE (e (v 1)) (v 0) := by simp only [CE, e]; tdd [fn_lT.app1]
  have s2 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => CS (a (v 1)) (c (v 1)) (v 0) := by simp only [CS, a, c]; tdd
  have s3 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => CA (e (v 1)) (a (v 1)) (c (v 1)) (v 0) := by simp only [CA, CS, e, a, c]; tdd [fn_lT.app1]
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => pair (if CE (e s) x then 1 else 0) (pair (if CA (e s) (a s) (c s) x then 1 else 0) (if CS (a s) (c s) x then 1 else 0)))
    (.pair (.ite s1 (.const _) (.const _)) (.pair (.ite s3 (.const _) (.const _)) (.ite s2 (.const _) (.const _))))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  have all (x : 𝔐.N) : (fst (F x) = 1 ↔ CE (fun x => fst (F x) = 1) x) ∧ (snd (snd (F x)) = 1 ↔ CS (fun x => fst (snd (F x)) = 1) (fun x => snd (snd (F x)) = 1) x) ∧
      (fst (snd (F x)) = 1 ↔ CA (fun x => fst (F x) = 1) (fun x => fst (snd (F x)) = 1) (fun x => snd (snd (F x)) = 1) x) := by
    obtain ⟨s, h, val⟩ := eq x
    have := C_congr (e := e s) (a := a s) (c := c s) (e' := fun x => fst (F x) = 1) (a' := fun x => fst (snd (F x)) = 1) (c' := fun x => snd (snd (F x)) = 1) (x := x) fun y l => by simp only [e, a, c, val y l, and_self]
    have H : (fst (F x) = 1 ↔ CE (e s) x) ∧ (fst (snd (F x)) = 1 ↔ CA (e s) (a s) (c s) x) ∧ (snd (snd (F x)) = 1 ↔ CS (a s) (c s) x) := by rw [h]; simp only [fst_pair, snd_pair, key, and_self]
    exact And.intro (H.1.trans this.1) (And.intro (H.2.2.trans this.2.1) (H.2.1.trans this.2.2))
  exact ⟨fun x => fst (F x) = 1, fun x => fst (snd (F x)) = 1, fun x => snd (snd (F x)) = 1, by rdd [hF.app1], by rdd [hF.app1], by rdd [hF.app1], fun x => (all x).1, fun x => (all x).2.1, fun x => (all x).2.2⟩
/-- **Exponent.** -/
def Ex (x : 𝔐.N) : Prop := cl_ex.choose x
/-- **Amount.** -/
def Am (x : 𝔐.N) : Prop := cl_ex.choose_spec.choose x
/-- **Tree of a source**, as a test. -/
def Sr (x : 𝔐.N) : Prop := cl_ex.choose_spec.choose_spec.choose x
theorem sig_ex : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ex (v 0) := cl_ex.choose_spec.choose_spec.choose_spec.1
theorem sig_am : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Am (v 0) := cl_ex.choose_spec.choose_spec.choose_spec.2.1
theorem sig_sr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Sr (v 0) := cl_ex.choose_spec.choose_spec.choose_spec.2.2.1
theorem lt_node (j a b c : 𝔐.N) : a < node j a b c ∧ b < node j a b c ∧ c < node j a b c := by
  have n := node_ne j a b c
  exact ⟨(t1_node j a b c).symm.trans_lt (t1_lt n), (t2_node j a b c).symm.trans_lt (t2_lt n), (t3_node j a b c).symm.trans_lt (t3_lt n)⟩
theorem ex_iff {x : 𝔐.N} : Ex x ↔ x = atom 0 ∨ x = atom 1 ∨ (∃ a b, x = node 0 a b (atom 0) ∧ Ex a ∧ Ex b) ∨ ∃ a b, x = node 1 a b (atom 0) ∧ Ex a ∧ Ex b ∧ lT a ≠ 0 := by
  refine (cl_ex.choose_spec.choose_spec.choose_spec.2.2.2.1 x).trans (or_congr_right (or_congr_right (or_congr ⟨fun h => ⟨_, _, h⟩, ?_⟩ ⟨fun h => ⟨_, _, h⟩, ?_⟩)))
  all_goals rintro ⟨a, b, rfl, h⟩; rw [t1_node, t2_node]; exact ⟨rfl, h⟩
theorem sr_iff {x : 𝔐.N} : Sr x ↔ x = atom (1 + 1) ∨ (∃ a b c, x = node (1 + 1) a b c ∧ Sr a ∧ Sr b ∧ Am c) ∨ ∃ c, x = node (1 + 1 + 1) (atom 0) (atom 0) c ∧ Sr c := by
  refine (cl_ex.choose_spec.choose_spec.choose_spec.2.2.2.2.1 x).trans (or_congr_right (or_congr ⟨fun h => ⟨_, _, _, h⟩, ?_⟩ ⟨fun h => ⟨_, h⟩, ?_⟩))
  · rintro ⟨a, b, c, rfl, h⟩; rw [t1_node, t2_node, t3_node]; exact ⟨rfl, h⟩
  · rintro ⟨c, rfl, h⟩; rw [t3_node]; exact ⟨rfl, h⟩
theorem am_iff {x : 𝔐.N} : Am x ↔ Sr x ∨ x = atom 0 ∨ x = atom 1 ∨ (∃ a b, x = node 0 a b (atom 0) ∧ Am a ∧ Am b) ∨ ∃ a b, x = node 1 a b (atom 0) ∧ Am a ∧ Ex b ∧ lT a ≠ 0 := by
  refine (cl_ex.choose_spec.choose_spec.choose_spec.2.2.2.2.2 x).trans (or_congr (cl_ex.choose_spec.choose_spec.choose_spec.2.2.2.2.1 x).symm (or_congr_right (or_congr_right (or_congr ⟨fun h => ⟨_, _, h⟩, ?_⟩ ⟨fun h => ⟨_, _, h⟩, ?_⟩))))
  all_goals rintro ⟨a, b, rfl, h⟩; rw [t1_node, t2_node]; exact ⟨rfl, h⟩

section
variable {a b c : 𝔐.N}
theorem lab_ne : (0 : 𝔐.N) ≠ 1 ∧ (0 : 𝔐.N) ≠ 1 + 1 ∧ (0 : 𝔐.N) ≠ 1 + 1 + 1 ∧ (1 : 𝔐.N) ≠ 1 + 1 ∧ (1 : 𝔐.N) ≠ 1 + 1 + 1 ∧ (1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 :=
  ⟨one_ne.symm, two_ne.1.symm, three_ne.1.symm, two_ne.2.symm, three_ne.2.1.symm, three_ne.2.2.symm⟩
theorem ex_n0 (h : Ex (node 0 a b c)) : Ex a ∧ Ex b := by
  obtain ⟨n1, n2, n3, -⟩ := lab_ne (𝔐 := 𝔐)
  rcases ex_iff.mp h with h | h | ⟨a', b', h, k⟩ | ⟨a', b', h, k⟩
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · obtain ⟨-, rfl, rfl, -⟩ := node_inj.mp h; exact k
  · exact absurd (node_inj.mp h).1 n1
theorem ex_n1 (h : Ex (node 1 a b c)) : Ex a ∧ Ex b ∧ lT a ≠ 0 := by
  obtain ⟨n1, n2, n3, -⟩ := lab_ne (𝔐 := 𝔐)
  rcases ex_iff.mp h with h | h | ⟨a', b', h, k⟩ | ⟨a', b', h, k⟩
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · exact absurd (node_inj.mp h).1.symm n1
  · obtain ⟨-, rfl, rfl, -⟩ := node_inj.mp h; exact k
theorem sr_n2 (h : Sr (node (1 + 1) a b c)) : Sr a ∧ Sr b ∧ Am c := by
  obtain ⟨-, -, -, -, -, n⟩ := lab_ne (𝔐 := 𝔐)
  rcases sr_iff.mp h with h | ⟨a', b', c', h, k⟩ | ⟨c', h, k⟩
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · obtain ⟨-, rfl, rfl, rfl⟩ := node_inj.mp h; exact k
  · exact absurd (node_inj.mp h).1 n
theorem sr_n3 (h : Sr (node (1 + 1 + 1) a b c)) : Sr c := by
  obtain ⟨-, -, -, -, -, n⟩ := lab_ne (𝔐 := 𝔐)
  rcases sr_iff.mp h with h | ⟨a', b', c', h, k⟩ | ⟨c', h, k⟩
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · exact absurd (node_inj.mp h).1.symm n
  · obtain ⟨-, -, -, rfl⟩ := node_inj.mp h; exact k
theorem sr_lab {j : 𝔐.N} (h : Sr (node j a b c)) : j = 1 + 1 ∨ j = 1 + 1 + 1 := by
  rcases sr_iff.mp h with h | ⟨a', b', c', h, k⟩ | ⟨c', h, k⟩
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · exact .inl (node_inj.mp h).1
  · exact .inr (node_inj.mp h).1
theorem am_node {j : 𝔐.N} (h : Am (node j a b c)) : Sr (node j a b c) ∨ j = 0 ∧ Am a ∧ Am b ∨ j = 1 ∧ Am a ∧ Ex b ∧ lT a ≠ 0 := by
  rcases am_iff.mp h with h | h | h | ⟨a', b', h, k⟩ | ⟨a', b', h, k⟩
  · exact .inl h
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · exact absurd h (node_ne_atom _ _ _ _ _)
  · obtain ⟨e, rfl, rfl, -⟩ := node_inj.mp h; exact .inr (.inl ⟨e, k⟩)
  · obtain ⟨e, rfl, rfl, -⟩ := node_inj.mp h; exact .inr (.inr ⟨e, k⟩)
theorem am_n0 (h : Am (node 0 a b c)) : Am a ∧ Am b := by
  obtain ⟨n1, n2, n3, -⟩ := lab_ne (𝔐 := 𝔐)
  rcases am_node h with h | ⟨-, h⟩ | ⟨h, -⟩
  · rcases sr_lab h with h | h
    · exact absurd h n2
    · exact absurd h n3
  · exact h
  · exact absurd h n1
theorem am_n1 (h : Am (node 1 a b c)) : Am a ∧ Ex b ∧ lT a ≠ 0 := by
  obtain ⟨n1, -, -, n2, n3, -⟩ := lab_ne (𝔐 := 𝔐)
  rcases am_node h with h | ⟨h, -⟩ | ⟨-, h⟩
  · rcases sr_lab h with h | h
    · exact absurd h n2
    · exact absurd h n3
  · exact absurd h.symm n1
  · exact h
theorem am_sr {j : 𝔐.N} (h : Am (node j a b c)) (h0 : j ≠ 0) (h1 : j ≠ 1) : Sr (node j a b c) := by
  rcases am_node h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h h0
  · exact absurd h h1
end

/-! ### (V2), (V3) -/

/-- **(V2)** The value of a tree of a source is one term with the exponent 0. -/
theorem sr_val {x : 𝔐.N} (h : Sr x) (n : 𝔐.N) : vl n x = tm (ato (vl n x) + 1) 0 0 := by
  refine strong2 (R := fun x n => Sr x → vl n x = tm (ato (vl n x) + 1) 0 0) (by simp only [tm]; odd [sig_sr.ap1, fn_vl.app2, Fn.ato]) (fun x ih n h => ?_) x n h
  rcases sr_iff.mp h with rfl | ⟨a, b, c, rfl, -⟩ | ⟨c, rfl, k⟩
  · rw [vl_a2, ato_tm, pd_succ]
  · rw [vl_n2, ato_tm, pd_succ]
  · rw [vl_n3]; exact ih _ (lt_node _ _ _ _).2.2 _ k
/-- **(V3)**, first part. -/
theorem ex_am {x : 𝔐.N} (h : Ex x) : Am x := by
  refine strong1 (R := fun x => Ex x → Am x) (by odd [sig_ex.ap1, sig_am.ap1]) (fun x ih h => ?_) x h
  rcases ex_iff.mp h with rfl | rfl | ⟨a, b, rfl, k⟩ | ⟨a, b, rfl, k⟩
  · exact am_iff.mpr (.inr (.inl rfl))
  · exact am_iff.mpr (.inr (.inr (.inl rfl)))
  · exact am_iff.mpr (.inr (.inr (.inr (.inl ⟨a, b, rfl, ih _ (lt_node _ _ _ _).1 k.1, ih _ (lt_node _ _ _ _).2.1 k.2⟩))))
  · exact am_iff.mpr (.inr (.inr (.inr (.inr ⟨a, b, rfl, ih _ (lt_node _ _ _ _).1 k.1, k.2⟩))))
/-- **(V3)**, second part. -/
theorem ex_pb {x : 𝔐.N} (h : Ex x) (n : 𝔐.N) : PB (vl n x) (od x) := by
  refine strong1 (R := fun x => Ex x → PB (vl n x) (od x)) (by odd [sig_ex.ap1, sig_pb.ap2, fn_vl.app2, fn_od.app1]) (fun x ih h => ?_) x h
  rcases ex_iff.mp h with rfl | rfl | ⟨a, b, rfl, k⟩ | ⟨a, b, rfl, k⟩
  · rw [vl_a0, od_a0]; exact pb_nil
  · rw [vl_a1, od_a1]; exact pb_one
  · rw [vl_n0, od_n0]; exact pb_sadd (nf_od _) (nf_od _) (ih _ (lt_node _ _ _ _).1 k.1) (ih _ (lt_node _ _ _ _).2.1 k.2)
  · rw [vl_n1, od_n1]; exact pb_smul (nf_od _) (nf_od _) (ih _ (lt_node _ _ _ _).1 k.1)
/-- A live exponent has a notation different from 0. -/
theorem ex_pos {x : 𝔐.N} (h : Ex x) (l : lT x ≠ 0) : 0 < oN x := NT.pos_iff.mpr (NT.ne_iff.mp fun e => (lT_iff 0 x).mp l ((ex_pb h 0).1.mpr e))

/-! ### (C0): the tree of a source has the value of the source -/

open Classical in
theorem sA_def (T t : 𝔐.N) : sA T t = scr t (atom 0) (if tl t < leng T then nth T (tl t) else atom 1) (node 0 (sA T (pa t)) (sA T (pb t)) (atom 0)) (if lv (pa t) = 0 then atom 0 else node 1 (sA T (pa t)) (sA 0 (pb t)) (atom 0)) :=
  sA_ex.choose_spec.2 T t
theorem cf_live (t : 𝔐.N) : cf t ≠ 0 ↔ lv t ≠ 0 := by
  refine strong1 (R := fun t => cf t ≠ 0 ↔ lv t ≠ 0) (by odd [fn_lv.app1, fn_cf.app1]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, h | h | h⟩
  · rw [cf_nil, lv_nil]
  · rw [cf_def, lv_def, h, h]; exact iff_of_true (om_ne _ _ _) one_ne
  · rw [cf_def, lv_def, h, h]
    let A : NT 𝔐 := ⟨cf (pa t), nf_cf _⟩; let B : NT 𝔐 := ⟨cf (pb t), nf_cf _⟩
    have e : ad (cf (pa t)) (cf (pb t)) ≠ 0 ↔ cf (pa t) ≠ 0 ∨ cf (pb t) ≠ 0 := by
      have := NT.add_pos_iff (a := A) (b := B)
      rw [NT.pos_iff, NT.pos_iff, NT.pos_iff, ← NT.ne_iff, ← NT.ne_iff, ← NT.ne_iff] at this; exact this
    rw [e, ih _ (pa_lt t0), ih _ (pb_lt t0)]; by_cases k : lv (pa t) = 0 <;> simp [k]
  · rw [cf_def, lv_def, h, h, ← ih _ (pa_lt t0)]
    unfold mp; split_ifs with a b <;> simp [a]
theorem od_sA (t : 𝔐.N) : od (sA 0 t) = cf t := by
  refine strong1 (R := fun t => od (sA 0 t) = cf t) (by odd [fn_od.app1, fn_sA.app2, fn_cf.app1]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, k | k | k⟩
  · rw [sA_nil, cf_nil, od_a0]
  · rw [sA_def, cf_def, k, k, leng_nil, if_neg (not_lt_zero _), od_a1]
  · rw [sA_def, cf_def, k, k, od_n0, ih _ (pa_lt t0), ih _ (pb_lt t0)]
  · rw [sA_def, cf_def, k, k]
    split_ifs with j
    · rw [od_a0, not_not.mp ((cf_live (pa t)).not.mpr (not_not.mpr j)), mp, if_pos rfl]
    · rw [od_n1, ih _ (pa_lt t0), ih _ (pb_lt t0)]
/-- The value of the tree of a script is its sum, if this is so for the letters. -/
theorem vl_sA {n T E : 𝔐.N} (l : leng T = leng E) (h : ∀ i, i < leng T → vl n (nth T i) = tm (nth E i + 1) 0 0) (t : 𝔐.N) : vl n (sA T t) = sm E t := by
  refine strong1 (R := fun t => vl n (sA T t) = sm E t) (by odd [fn_vl.app2, fn_sA.app2, fn_sm.app2]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, k | k | k⟩
  · rw [sA_nil, sm_nil, vl_a0]
  · rw [sA_def, sm_def, k, k, ← l]
    split_ifs with j
    · exact h _ j
    · exact vl_a1 n
  · rw [sA_def, sm_def, k, k, vl_n0, ih _ (pa_lt t0), ih _ (pb_lt t0)]
  · rw [sA_def, sm_def, k, k]
    split_ifs with j
    · rw [vl_a0, not_not.mp ((sm_live E (pa t)).not.mpr (not_not.mpr j)), smul_nil]
    · rw [vl_n1, ih _ (pa_lt t0), od_sA]
/-- The tree of a script is live iff the script is. -/
theorem lT_sA {n T E : 𝔐.N} (l : leng T = leng E) (h : ∀ i, i < leng T → vl n (nth T i) = tm (nth E i + 1) 0 0) (t : 𝔐.N) : lT (sA T t) ≠ 0 ↔ lv t ≠ 0 := by rw [lT_iff n, vl_sA l h, sm_live]
theorem none_lt {n E : 𝔐.N} (i : 𝔐.N) (h : i < leng (0 : 𝔐.N)) : vl n (nth 0 i) = tm (nth E i + 1) 0 0 := by rw [leng_nil] at h; exact absurd h (not_lt_zero _)
theorem ex_sA (t : 𝔐.N) : Ex (sA 0 t) := by
  refine strong1 (R := fun t => Ex (sA 0 t)) (by odd [sig_ex.ap1, fn_sA.app2]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, k | k | k⟩
  · rw [sA_nil]; exact ex_iff.mpr (.inl rfl)
  · rw [sA_def, k, leng_nil, if_neg (not_lt_zero _)]; exact ex_iff.mpr (.inr (.inl rfl))
  · rw [sA_def, k]; exact ex_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, ih _ (pa_lt t0), ih _ (pb_lt t0)⟩)))
  · rw [sA_def, k]
    split_ifs with j
    · exact ex_iff.mpr (.inl rfl)
    · exact ex_iff.mpr (.inr (.inr (.inr ⟨_, _, rfl, ih _ (pa_lt t0), ih _ (pb_lt t0), (lT_sA (n := 0) (E := 0) rfl none_lt _).mpr j⟩)))
theorem am_sA {n T E : 𝔐.N} (l : leng T = leng E) (h : ∀ i, i < leng T → vl n (nth T i) = tm (nth E i + 1) 0 0) (hS : ∀ i, i < leng T → Sr (nth T i)) (t : 𝔐.N) : Am (sA T t) := by
  refine strong1 (R := fun t => Am (sA T t)) (by odd [sig_am.ap1, fn_sA.app2]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, k | k | k⟩
  · rw [sA_nil]; exact am_iff.mpr (.inr (.inl rfl))
  · rw [sA_def, k]
    split_ifs with j
    · exact am_iff.mpr (.inl (hS _ j))
    · exact am_iff.mpr (.inr (.inr (.inl rfl)))
  · rw [sA_def, k]; exact am_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, rfl, ih _ (pa_lt t0), ih _ (pb_lt t0)⟩))))
  · rw [sA_def, k]
    split_ifs with j
    · exact am_iff.mpr (.inr (.inl rfl))
    · exact am_iff.mpr (.inr (.inr (.inr (.inr ⟨_, _, rfl, ih _ (pa_lt t0), ex_sA _, (lT_sA l h _).mpr j⟩))))

/-- Each number behaves as the seed, as a raise, or as a move. -/
theorem src_cases (x : 𝔐.N) : x = 0 ∨ x ≠ 0 ∧ ((∀ z a b : 𝔐.N, src x z a b = a) ∨ ∀ z a b : 𝔐.N, src x z a b = b) := by
  by_cases h : x = 0
  · exact .inl h
  by_cases a : hd x = 0
  · exact .inr ⟨h, .inl fun _ _ _ => by rw [src, if_neg h, if_pos a]⟩
  · exact .inr ⟨h, .inr fun _ _ _ => by rw [src, if_neg h, if_neg a]⟩
theorem cp_def (n x : 𝔐.N) : cp n x = src x 0 (cp (n + 1) (tl x)) (mv n (cp n (mp1 x)) (cp n (mp2 x)) (sm (cpl n (mpk x)) (rd (leng (mpk x)) (mpw x)))) := cp_ex.choose_spec.choose_spec.2.2.1 n x
theorem sh_def (x : 𝔐.N) : sh x = src x (atom (1 + 1)) (node (1 + 1 + 1) (atom 0) (atom 0) (sh (tl x))) (node (1 + 1) (sh (mp1 x)) (sh (mp2 x)) (sA (shl (mpk x)) (rd (leng (mpk x)) (mpw x)))) := sh_ex.choose_spec.choose_spec.2.2.1 x
theorem cpl_ne {l : 𝔐.N} (h : l ≠ 0) (n : 𝔐.N) : cpl n l = cons (cp n (hd l)) (cpl n (tl l)) := (cp_ex.choose_spec.choose_spec.2.2.2 n l).trans (if_neg h)
theorem shl_ne {l : 𝔐.N} (h : l ≠ 0) : shl l = cons (sh (hd l)) (shl (tl l)) := (sh_ex.choose_spec.choose_spec.2.2.2 l).trans (if_neg h)

theorem c0 (x : 𝔐.N) : ∀ n i : 𝔐.N, (Sr (sh x) ∧ vl n (sh x) = tm (cp n x + 1) 0 0) ∧ leng (shl x) = leng (cpl n x) ∧ (i < leng (shl x) → Sr (nth (shl x) i) ∧ vl n (nth (shl x) i) = tm (nth (cpl n x) i + 1) 0 0) := by
  refine strong3 (R := fun x n i => (Sr (sh x) ∧ vl n (sh x) = tm (cp n x + 1) 0 0) ∧ leng (shl x) = leng (cpl n x) ∧ (i < leng (shl x) → Sr (nth (shl x) i) ∧ vl n (nth (shl x) i) = tm (nth (cpl n x) i + 1) 0 0))
    (by simp only [tm]; odd [sig_sr.ap1, fn_sh.app1, fn_vl.app2, fn_cp.app2, fn_shl.app1, fn_cpl.app2, fn_nth.app2, fn_leng.app1]) (fun x ih n i => ⟨?_, ?_⟩) x
  · rcases src_cases x with rfl | ⟨x0, h | h⟩
    · rw [sh_seed, cp_seed]; exact ⟨sr_iff.mpr (.inl rfl), vl_a2 n⟩
    · obtain ⟨a, b⟩ := (ih _ (tl_lt x0) (n + 1) 0).1
      rw [sh_def, cp_def, h, h, vl_n3]; exact ⟨sr_iff.mpr (.inr (.inr ⟨_, rfl, a⟩)), b⟩
    · obtain ⟨a, b, c, -⟩ := mp_lt x0
      obtain ⟨a1, a2⟩ := (ih _ a n 0).1
      obtain ⟨b1, b2⟩ := (ih _ b n 0).1
      have l := (ih _ c n 0).2.1
      have k := fun i => (ih _ c n i).2.2
      rw [sh_def, cp_def, h, h, vl_n2, a2, b2, vl_sA l (fun i hi => (k i hi).2), ato_tm, ato_tm, pd_succ, pd_succ]
      exact ⟨sr_iff.mpr (.inr (.inl ⟨_, _, _, rfl, a1, b1, am_sA l (fun i hi => (k i hi).2) (fun i hi => (k i hi).1) _⟩)), rfl⟩
  · by_cases x0 : x = 0
    · subst x0; rw [shl_nil, cpl_nil]; exact ⟨rfl, fun h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
    · rw [shl_ne x0, cpl_ne x0, leng_cons, leng_cons, (ih _ (tl_lt x0) n 0).2.1]
      refine ⟨rfl, ?_⟩
      rcases zero_or_succ i with rfl | ⟨j, rfl⟩
      · intro _; rw [nth_zero, nth_zero]; exact (ih _ (hd_lt x0) n 0).1
      · intro h
        rw [nth_succ, nth_succ]
        exact (ih _ (tl_lt x0) n j).2.2 (by rw [(ih _ (tl_lt x0) n 0).2.1]; exact lt_of_add_lt_add_right h)
/-- **(C0)**, for each number p. -/
theorem sr_sh (p : 𝔐.N) : Sr (sh p) := (c0 p 0 0).1.1
theorem vl_sh (n p : 𝔐.N) : vl n (sh p) = tm (cp n p + 1) 0 0 := (c0 p n 0).1.2

/-! ### (7), (Ord), (b*) -/

theorem cC_one (a b : 𝔐.N) : cC (tm (a + 1) 0 0) (tm (b + 1) 0 0) = cE a b := by
  rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), tl_tm, tl_tm, cC_refl, ST_eq, xp_tm, xp_tm, cN_refl, cA, op_tm, op_tm, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ]
  cases cE a b <;> rfl
/-- For trees of sources the comparison of the values is that of the expressions. -/
theorem sr_le {x y n k : 𝔐.N} (hx : Sr x) (hy : Sr y) (h : cC (vl n x) (vl k y) ≠ .gt) : cE (ato (vl n x)) (ato (vl k y)) ≠ .gt := by rw [sr_val hx, sr_val hy, cC_one] at h; exact h
theorem sr_one {x : 𝔐.N} (hx : Sr x) (n d : 𝔐.N) : cC (vl n x) (tm (d + 1) 0 0) = cE (ato (vl n x)) d := by conv_lhs => rw [sr_val hx, cC_one]
theorem mv_mono' {n k p q c p' q' c' : 𝔐.N} (h : n ≤ k) (hp : cE p p' ≠ .gt) (hq : cE q q' ≠ .gt) (hc : cC c c' ≠ .gt) : cE (mv n p q c) (mv k p' q' c') ≠ .gt :=
  mv_mono (mv_ne _ _ _ _) (mv_ne _ _ _ _) (by rwa [hd_mv, hd_mv]) (by rwa [t1_mv, t1_mv]) (by rwa [t2_mv, t2_mv]) (by rwa [t3_mv, t3_mv])
theorem sig_cC {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) (k : Fn G) : Sig0 𝔐 fun v => cC (F v) (G v) ≠ .gt := (OFn.sig (ofn_cC.app2 h k) .gt).not
theorem sig_cN {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) (k : Fn G) : Sig0 𝔐 fun v => cN (F v) (G v) ≠ .gt := (OFn.sig (ofn_cN.app2 h k) .gt).not

/-- **(7)** The value does not fall when the stage grows. -/
theorem stage_mono {x : 𝔐.N} (h : Am x) (n : 𝔐.N) : cC (vl n x) (vl (n + 1) x) ≠ .gt := by
  refine strong2 (R := fun x n => Am x → cC (vl n x) (vl (n + 1) x) ≠ .gt) ((sig_am.ap1 (.var 0)).imp (sig_cC (by rdd [fn_vl.app2]) (by rdd [fn_vl.app2]))) (fun x ih n h => ?_) x n h
  rcases am_iff.mp h with h | rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, -⟩
  · rcases sr_iff.mp h with rfl | ⟨a, b, c, rfl, k1, k2, k3⟩ | ⟨c, rfl, k⟩
    · rw [vl_a2, vl_a2, cC_refl]; simp
    · obtain ⟨l1, l2, l3⟩ := lt_node (1 + 1) a b c
      rw [vl_n2, vl_n2, cC_one]
      exact mv_mono' le_self_add (sr_le k1 k1 (ih _ l1 n (am_iff.mpr (.inl k1)))) (sr_le k2 k2 (ih _ l2 n (am_iff.mpr (.inl k2)))) (ih _ l3 n k3)
    · rw [vl_n3, vl_n3]; exact ih _ (lt_node _ _ _ _).2.2 (n + 1) (am_iff.mpr (.inl k))
  · rw [vl_a0]; exact cC_zero_le _
  · rw [vl_a1, vl_a1, cC_refl]; simp
  · rw [vl_n0, vl_n0]; exact sadd_mono (go_vl _ _) (ih _ (lt_node _ _ _ _).1 n k1) (ih _ (lt_node _ _ _ _).2.1 n k2)
  · rw [vl_n1, vl_n1]; exact smul_mono (go_vl _ _) (go_vl _ _) (nf_od _) (nf_od _) (ih _ (lt_node _ _ _ _).1 n k1) (by rw [cN_refl]; simp)

/-- **(Ord)** -/
theorem od_mono {x y : 𝔐.N} (hx : Ex x) (hy : Ex y) (h : Emb x y) : oN x ≤ oN y := by
  refine strong2 (R := fun y x => Ex x → Ex y → Emb x y → cN (od x) (od y) ≠ .gt)
    ((sig_ex.ap1 (.var 1)).imp ((sig_ex.ap1 (.var 0)).imp ((sig_emb.ap2 (.var 1) (.var 0)).imp (sig_cN (fn_od.app1 (.var 1)) (fn_od.app1 (.var 0)))))) (fun y ih x hx hy h => ?_) y x hx hy h
  change oN x ≤ oN y
  have nul {z : 𝔐.N} (h : Emb z (atom 0)) : oN z = 0 := by rw [emb_atom.mp h]; exact oN_a0
  rcases ex_iff.mp hy with rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, k3⟩
  · rw [emb_atom.mp h]
  · rw [emb_atom.mp h]
  · obtain ⟨l1, l2, -⟩ := lt_node 0 a b (atom 0)
    rw [oN_n0]
    rcases emb_node.mp h with h | h | h | ⟨a', b', c', rfl, h1, h2, -⟩
    · exact (show oN x ≤ oN a from ih _ l1 x hx k1 h).trans (NT.le_add_r _ _)
    · exact (show oN x ≤ oN b from ih _ l2 x hx k2 h).trans (NT.le_add_l _ _)
    · rw [nul h]; exact NT.zero_le' _
    · obtain ⟨j1, j2⟩ := ex_n0 hx
      rw [oN_n0]; exact NT.add_mono (ih _ l1 a' j1 k1 h1) (ih _ l2 b' j2 k2 h2)
  · obtain ⟨l1, l2, -⟩ := lt_node 1 a b (atom 0)
    rw [oN_n1]
    rcases emb_node.mp h with h | h | h | ⟨a', b', c', rfl, h1, h2, -⟩
    · exact (show oN x ≤ oN a from ih _ l1 x hx k1 h).trans (NT.le_mw _ _)
    · exact ((show oN x ≤ oN b from ih _ l2 x hx k2 h).trans (NT.lt_pw _).le).trans (NT.pw_le_mw (ex_pos k1 k3) _)
    · rw [nul h]; exact NT.zero_le' _
    · obtain ⟨j1, j2, -⟩ := ex_n1 hx
      rw [oN_n1]; exact NT.mw_mono (ih _ l1 a' j1 k1 h1) (ih _ l2 b' j2 k2 h2)

/-- **(b\*)** An embedding does not lower the value, at each stage. -/
theorem emb_mono {x y : 𝔐.N} (hx : Am x) (hy : Am y) (h : Emb x y) (n : 𝔐.N) : cC (vl n x) (vl n y) ≠ .gt := by
  refine strong3 (R := fun y x n => Am x → Am y → Emb x y → cC (vl n x) (vl n y) ≠ .gt)
    ((sig_am.ap1 (.var 1)).imp ((sig_am.ap1 (.var 0)).imp ((sig_emb.ap2 (.var 1) (.var 0)).imp (sig_cC (fn_vl.app2 (.var 2) (.var 1)) (fn_vl.app2 (.var 2) (.var 0)))))) (fun y ih x n hx hy h => ?_) y x n hx hy h
  have nul {z c : 𝔐.N} (h : Emb z (atom 0)) : cC (vl n z) c ≠ .gt := by rw [emb_atom.mp h, vl_a0]; exact cC_zero_le _
  have refl (c : 𝔐.N) : cC c c ≠ .gt := by rw [cC_refl]; simp
  have S {z : 𝔐.N} (h : Sr z) : Am z := am_iff.mpr (.inl h)
  rcases am_iff.mp hy with k | rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, k3⟩
  · rcases sr_iff.mp k with rfl | ⟨a, b, c, rfl, k1, k2, k3⟩ | ⟨c, rfl, k'⟩
    · rw [emb_atom.mp h]; exact refl _
    · obtain ⟨l1, l2, l3⟩ := lt_node (1 + 1) a b c
      rw [vl_n2]
      obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne n (ato (vl n a)) (ato (vl n b)) (vl n c))
      rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
      rcases emb_node.mp h with h | h | h | ⟨a', b', c', rfl, h1, h2, h3⟩
      · refine cC_trans (ih _ l1 x n hx (S k1) h) ?_
        rw [sr_one k1, p1]; simp
      · refine cC_trans (ih _ l2 x n hx (S k2) h) ?_
        rw [sr_one k2]; exact p2
      · exact cC_trans (ih _ l3 x n hx k3 h) p4
      · obtain ⟨j1, j2, j3⟩ := sr_n2 (am_sr hx two_ne.1 two_ne.2)
        rw [vl_n2, cC_one]
        exact mv_mono' le_rfl (sr_le j1 k1 (ih _ l1 a' n (S j1) (S k1) h1)) (sr_le j2 k2 (ih _ l2 b' n (S j2) (S k2) h2)) (ih _ l3 c' n j3 k3 h3)
    · obtain ⟨-, -, l3⟩ := lt_node (1 + 1 + 1) (atom 0) (atom 0) c
      rw [vl_n3]
      rcases emb_node.mp h with h | h | h | ⟨a', b', c', rfl, -, -, h3⟩
      · exact nul h
      · exact nul h
      · exact cC_trans (ih _ l3 x n hx (S k') h) (stage_mono (S k') n)
      · rw [vl_n3]; exact ih _ l3 c' (n + 1) (S (sr_n3 (am_sr hx three_ne.1 three_ne.2.1))) (S k') h3
  · exact nul h
  · rw [emb_atom.mp h]; exact refl _
  · obtain ⟨l1, l2, -⟩ := lt_node 0 a b (atom 0)
    rw [vl_n0]
    rcases emb_node.mp h with h | h | h | ⟨a', b', c', rfl, h1, h2, -⟩
    · exact cC_trans (ih _ l1 x n hx k1 h) (le_sadd_l _ _)
    · exact cC_trans (ih _ l2 x n hx k2 h) (le_sadd_r _ (go_vl _ _))
    · exact nul h
    · obtain ⟨j1, j2⟩ := am_n0 hx
      rw [vl_n0]; exact sadd_mono (go_vl _ _) (ih _ l1 a' n j1 k1 h1) (ih _ l2 b' n j2 k2 h2)
  · obtain ⟨l1, l2, -⟩ := lt_node 1 a b (atom 0)
    rw [vl_n1]
    rcases emb_node.mp h with h | h | h | ⟨a', b', c', rfl, h1, h2, -⟩
    · exact cC_trans (ih _ l1 x n hx k1 h) (le_smul (go_vl _ _) (nf_od _))
    · exact cC_trans (ih _ l2 x n hx (ex_am k2) h) (pb_le (go_vl _ _) ((lT_iff n a).mp k3) (nf_od _) (ex_pb k2 n))
    · exact nul h
    · obtain ⟨j1, j2, -⟩ := am_n1 hx
      rw [vl_n1]; exact smul_mono (go_vl _ _) (go_vl _ _) (nf_od _) (nf_od _) (ih _ l1 a' n j1 k1 h1) (od_mono j2 k2 h2)

/-- **(b)** If the tree of p embeds in the tree of q, then p⟨n⟩ ≤ q⟨n⟩ at each stage n. In every model of RCA₀, for all numbers p and q. -/
theorem cover_mono {p q : 𝔐.N} (h : Emb (sh p) (sh q)) (n : 𝔐.N) : cE (cp n p) (cp n q) ≠ .gt := by
  have := emb_mono (am_iff.mpr (.inl (sr_sh p))) (am_iff.mpr (.inl (sr_sh q))) h n
  rwa [vl_sh, vl_sh, cC_one] at this
/-- An embedding excludes the order in the other direction. -/
theorem cover_clash {p q : 𝔐.N} (h : Emb (sh p) (sh q)) : ¬ sLt q p := fun k => cover_mono h 0 (by rw [cE_swap]; rw [show cE (cp 0 q) (cp 0 p) = .lt from k]; rfl)

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.cover_mono
#print axioms LogicUnity.CrossRepo.WeakBase.cover_clash
