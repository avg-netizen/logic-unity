import LogicUnity.CrossRepo.RoadWeakBaseGtsTrm
import LogicUnity.CrossRepo.RoadWeakBaseRamSum

/-!
# WEAK BASE, the system S + TI: terms and formulas as codes, in every model of RCA₀

The language of `RoadWeakBaseGtsTrm` with one more function symbol: `Ch s t` (label 19). Its value is 0 if the value of s is not smaller than that of t in the comparison `cV` of all codes, 1 if it is and both
are notations, and otherwise 2 (`chi`, `mk_C`, `chi_one`, `chi_zero`, `chi_two`). So "s ≺ t", for notations, is the
equation `Lt' s t` = (Ch s t = S 0), and the literals stay equations.
* `mk`: a node, where S t, s + t, s·t, Ch s t of constants is replaced by its value. `Tm k t`: the terms; there is a constant for each number. `ev_tm` is in `RoadWeakBaseRamFml`.
* The rest is as in that file, with the same names: `ins b t k x`, `rep b v k x`, `ng`, `sh`, `fr` and their laws.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The order as a function, and terms -/

open Classical in
/-- **0 if a is not smaller than b in the comparison of all codes; 1 if it is and both are notations; otherwise 2.** -/
noncomputable def chi (a b : 𝔐.N) : 𝔐.N := if vLt a b then (if Vn a ∧ Vn b then 1 else 1 + 1) else 0
open Classical in
theorem fn_chi : Fn fun v : Fin 2 → 𝔐.N => chi (v 0) (v 1) := by unfold chi; rdd [sig_vn.ap1, sig_vLt.ap2]
theorem two_ne_one : (1 + 1 : 𝔐.N) ≠ 1 := (lt_succ_self 1).ne'
theorem two_ne_zero' : (1 + 1 : 𝔐.N) ≠ 0 := succ_ne_zero _
theorem chi_one {a b : 𝔐.N} : chi a b = 1 ↔ Vn a ∧ Vn b ∧ vLt a b := by
  unfold chi; split_ifs with h k
  exacts [iff_of_true rfl ⟨k.1, k.2, h⟩, iff_of_false two_ne_one fun c => k ⟨c.1, c.2.1⟩, iff_of_false one_ne.symm fun c => h c.2.2]
theorem chi_zero {a b : 𝔐.N} : chi a b = 0 ↔ ¬ vLt a b := by
  unfold chi; split_ifs with h k
  exacts [iff_of_false one_ne fun c => c h, iff_of_false two_ne_zero' fun c => c h, iff_of_true rfl h]
theorem chi_two {a b : 𝔐.N} : chi a b = 1 + 1 ↔ vLt a b ∧ ¬ (Vn a ∧ Vn b) := by
  unfold chi; split_ifs with h k
  exacts [iff_of_false two_ne_one.symm fun c => c.2 k, iff_of_true rfl ⟨h, k⟩, iff_of_false two_ne_zero'.symm fun c => h c.1]
/-- The term χ(s, t), and the formulas s ≺ t and ¬ s ≺ t. -/
abbrev Ch (s t : 𝔐.N) : 𝔐.N := nd 19 s t
abbrev Lt' (s t : 𝔐.N) : 𝔐.N := Eq' (Ch s t) (Sc (cst 0))
abbrev Nt' (s t : 𝔐.N) : 𝔐.N := Ne' (Ch s t) (Sc (cst 0))
open Classical in
/-- The node with label l, where a term S t, s + t, s·t, χ(s, t) of constants is replaced by its value. -/
noncomputable def mk (l x y : 𝔐.N) : 𝔐.N :=
  if l = L 3 ∧ x = cst (p1 x) then cst (p1 x + 1) else if l = L 4 ∧ x = cst (p1 x) ∧ y = cst (p1 y) then cst (p1 x + p1 y)
  else if l = L 5 ∧ x = cst (p1 x) ∧ y = cst (p1 y) then cst (p1 x * p1 y) else if l = L 19 ∧ x = cst (p1 x) ∧ y = cst (p1 y) then cst (chi (p1 x) (p1 y)) else ndN l x y
theorem fn_mk : Fn fun v : Fin 3 → 𝔐.N => mk (v 0) (v 1) (v 2) := by unfold mk cst; gdd [fn_ndN.app3, fn_chi.app2]
section
variable {a b l x y : 𝔐.N}
@[simp] theorem mk_S : mk (L 3) (cst a) y = cst (a + 1) := by simp [mk]
@[simp] theorem mk_A : mk (L 4) (cst a) (cst b) = cst (a + b) := by simp [mk]
@[simp] theorem mk_M : mk (L 5) (cst a) (cst b) = cst (a * b) := by simp [mk]
@[simp] theorem mk_C : mk (L 19) (cst a) (cst b) = cst (chi a b) := by simp [mk]
theorem mk_ndN {j : ℕ} (h : 6 ≤ j) (h' : j ≠ 19 := by omega) : mk (L j) x y = nd j x y := by
  have n {i : ℕ} (hi : j ≠ i) {P : Prop} : ¬ ((L j : 𝔐.N) = L i ∧ P) := fun e => hi (L_inj.mp e.1)
  rw [mk, if_neg (n (by omega)), if_neg (n (by omega)), if_neg (n (by omega)), if_neg (n h'), ndN_L]
/-- The possible values of `mk`. -/
theorem mk_cases (l x y : 𝔐.N) : (∃ c, mk l x y = cst c ∧ (l = L 3 ∨ l = L 4 ∨ l = L 5 ∨ l = L 19)) ∨ mk l x y = ndN l x y := by
  unfold mk; split_ifs with h1 h2 h3 h4
  exacts [.inl ⟨_, rfl, .inl h1.1⟩, .inl ⟨_, rfl, .inr (.inl h2.1)⟩, .inl ⟨_, rfl, .inr (.inr (.inl h3.1))⟩, .inl ⟨_, rfl, .inr (.inr (.inr h4.1))⟩, .inr rfl]
end
theorem tm_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ k t, R k t ↔
    t = cst (p1 t) ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t) ∨ t = Ch (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t)) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ k t s => t = cst (p1 t) ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ ent s (pair 0 (pair k (p1 t))) = 1) ∨
    ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t) ∨ t = Ch (p1 t) (p2 t)) ∧ ent s (pair 0 (pair k (p1 t))) = 1 ∧ ent s (pair 0 (pair k (p2 t))) = 1)) (by gdd)
  refine ⟨fun k t => R 0 k t, hR.ap3 (.const 0) (.var 0) (.var 1), fun k t => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 k t
  beta_reduce; rw [h]
  by_cases t0 : t = 0
  · subst t0; simp [eq_comm (a := (0 : 𝔐.N))]
  rw [val _ _ le_self_add (p1_lt t0), val _ _ le_self_add (p2_lt t0)]
/-- **t is a term of S + TI** with bound variables below k. There is a constant for each number, not only for 0. -/
def Tm (k t : 𝔐.N) : Prop := tm_ex.choose k t
theorem sig_tm : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Tm (v 0) (v 1) := tm_ex.choose_spec.1
theorem tm_iff {k t : 𝔐.N} : Tm k t ↔ t = cst (p1 t) ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ Tm k (p1 t)) ∨
    ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t) ∨ t = Ch (p1 t) (p2 t)) ∧ Tm k (p1 t) ∧ Tm k (p2 t)) := tm_ex.choose_spec.2 k t
section
variable {k a s t : 𝔐.N}
@[simp] theorem tm_cst : Tm k (cst a) := tm_iff.mpr (.inl (by simp))
theorem tm_zero : Tm k (cst (0 : 𝔐.N)) := tm_cst
@[simp] theorem tm_fv : Tm k (fv a) := tm_iff.mpr (by simp)
@[simp] theorem tm_bv : Tm k (bv a) ↔ a < k := by rw [tm_iff]; simp
@[simp] theorem tm_Sc : Tm k (Sc t) ↔ Tm k t := by rw [tm_iff]; simp
@[simp] theorem tm_Ad : Tm k (Ad s t) ↔ Tm k s ∧ Tm k t := by rw [tm_iff]; simp
@[simp] theorem tm_Mu : Tm k (Mu s t) ↔ Tm k s ∧ Tm k t := by rw [tm_iff]; simp
@[simp] theorem tm_Ch : Tm k (Ch s t) ↔ Tm k s ∧ Tm k t := by rw [tm_iff]; simp
end

/-! ### Labels -/

/-- The set term {x : A}. -/
abbrev Cm (A : 𝔐.N) : 𝔐.N := nd 12 A 0
abbrev fX (a : 𝔐.N) : 𝔐.N := nd 13 a 0
abbrev bX (i : 𝔐.N) : 𝔐.N := nd 14 i 0
/-- t ∈ X and t ∉ X. -/
abbrev El (t X : 𝔐.N) : 𝔐.N := nd 15 t X
abbrev Nl (t X : 𝔐.N) : 𝔐.N := nd 16 t X
/-- ∀X F and ∃X F. -/
abbrev As (F : 𝔐.N) : 𝔐.N := nd 17 F 0
abbrev Es (F : 𝔐.N) : 𝔐.N := nd 18 F 0

/-- The label of a leaf; of a node with two parts; of a node that binds a number variable; of a node that binds a set variable. -/
def Lf (l : 𝔐.N) : Prop := l = L 0 ∨ l = L 1 ∨ l = L 2 ∨ l = L 13 ∨ l = L 14
def Bin (l : 𝔐.N) : Prop := l = L 3 ∨ l = L 4 ∨ l = L 5 ∨ l = L 6 ∨ l = L 7 ∨ l = L 8 ∨ l = L 9 ∨ l = L 15 ∨ l = L 16 ∨ l = L 19
def Qn (l : 𝔐.N) : Prop := l = L 10 ∨ l = L 11 ∨ l = L 12
def Qs (l : 𝔐.N) : Prop := l = L 17 ∨ l = L 18
def Qu (l : 𝔐.N) : Prop := l = L 10 ∨ l = L 11 ∨ l = L 12 ∨ l = L 17 ∨ l = L 18
section
variable {F : (Fin n → 𝔐.N) → 𝔐.N}
theorem sig_bin (h : Fn F) : Sig0 𝔐 fun v => Bin (F v) := by unfold Bin; gdd
theorem sig_qu (h : Fn F) : Sig0 𝔐 fun v => Qu (F v) := by unfold Qu; gdd
theorem sig_qn (h : Fn F) : Sig0 𝔐 fun v => Qn (F v) := by unfold Qn; gdd
theorem sig_qs (h : Fn F) : Sig0 𝔐 fun v => Qs (F v) := by unfold Qs; gdd
theorem sig_lf (h : Fn F) : Sig0 𝔐 fun v => Lf (F v) := by unfold Lf; gdd
end
@[simp] theorem lf_L {j : ℕ} : Lf (L j : 𝔐.N) ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 13 ∨ j = 14 := by simp [Lf]
@[simp] theorem bin_L {j : ℕ} : Bin (L j : 𝔐.N) ↔ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 15 ∨ j = 16 ∨ j = 19 := by simp [Bin]
@[simp] theorem qu_L {j : ℕ} : Qu (L j : 𝔐.N) ↔ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 17 ∨ j = 18 := by simp [Qu]
@[simp] theorem qn_L {j : ℕ} : Qn (L j : 𝔐.N) ↔ j = 10 ∨ j = 11 ∨ j = 12 := by simp [Qn]
@[simp] theorem qs_L {j : ℕ} : Qs (L j : 𝔐.N) ↔ j = 17 ∨ j = 18 := by simp [Qs]
theorem Bin.lab {l : 𝔐.N} (h : Bin l) : ∃ j : ℕ, l = L j ∧ (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 15 ∨ j = 16 ∨ j = 19) := by
  rcases h with h | h | h | h | h | h | h | h | h | h <;> exact ⟨_, h, by norm_num⟩
theorem Qu.lab {l : 𝔐.N} (h : Qu l) : ∃ j : ℕ, l = L j ∧ (j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 17 ∨ j = 18) := by
  rcases h with h | h | h | h | h <;> exact ⟨_, h, by norm_num⟩
theorem Lf.lab {l : 𝔐.N} (h : Lf l) : ∃ j : ℕ, l = L j ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 13 ∨ j = 14) := by
  rcases h with h | h | h | h | h <;> exact ⟨_, h, by norm_num⟩
theorem Bin.nlf {l : 𝔐.N} (h : Bin l) : ¬ Lf l := by obtain ⟨j, rfl, h⟩ := h.lab; rw [lf_L]; omega
theorem Qu.nlf {l : 𝔐.N} (h : Qu l) : ¬ Lf l := by obtain ⟨j, rfl, h⟩ := h.lab; rw [lf_L]; omega
theorem Qu.nbin {l : 𝔐.N} (h : Qu l) : ¬ Bin l := by obtain ⟨j, rfl, h⟩ := h.lab; rw [bin_L]; omega
theorem junk_lab {x : 𝔐.N} (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) (j : ℕ) (l : j < 20) : hd x ≠ L j := by
  intro e; rw [e] at h h' h''; simp only [lf_L, bin_L, qu_L] at h h' h''; omega

/-- The label of the bound variables of sort b. -/
def vl (b : Bool) : 𝔐.N := if b then L 14 else L 2
theorem vl_eq (b : Bool) : ∃ j : ℕ, (vl b : 𝔐.N) = L j ∧ (j = 2 ∨ j = 14) := by cases b <;> [exact ⟨2, rfl, .inl rfl⟩; exact ⟨14, rfl, .inr rfl⟩]
open Classical in
/-- What a node with label l adds to the count of bound variables; the sort is that of the label `fst q`. -/
noncomputable def dp (q l : 𝔐.N) : 𝔐.N := if (fst q = L 2 ∧ Qn l) ∨ (fst q = L 14 ∧ Qs l) then 1 else 0
open Classical in
theorem fn_dp : Fn fun v : Fin 2 → 𝔐.N => dp (v 0) (v 1) := by unfold dp; gdd [sig_qn, sig_qs]
theorem dp_le (q l : 𝔐.N) : dp q l ≤ 1 := by unfold dp; split_ifs; exacts [le_rfl, zero_le]
/-- The same for the sort b and the label j. -/
def ic (b : Bool) (j : ℕ) : 𝔐.N := if b then (if j = 17 ∨ j = 18 then 1 else 0) else if j = 10 ∨ j = 11 ∨ j = 12 then 1 else 0
theorem dp_vl (b : Bool) (v : 𝔐.N) (j : ℕ) : dp (pair (vl b) v) (L j) = ic b j := by cases b <;> simp [dp, ic, vl]
@[simp] theorem ic_n1 : ic false 10 = (1 : 𝔐.N) := rfl
@[simp] theorem ic_n2 : ic false 11 = (1 : 𝔐.N) := rfl
@[simp] theorem ic_n3 : ic false 12 = (1 : 𝔐.N) := rfl
@[simp] theorem ic_n4 : ic false 17 = (0 : 𝔐.N) := rfl
@[simp] theorem ic_n5 : ic false 18 = (0 : 𝔐.N) := rfl
@[simp] theorem ic_s1 : ic true 10 = (0 : 𝔐.N) := rfl
@[simp] theorem ic_s2 : ic true 11 = (0 : 𝔐.N) := rfl
@[simp] theorem ic_s3 : ic true 12 = (0 : 𝔐.N) := rfl
@[simp] theorem ic_s4 : ic true 17 = (1 : 𝔐.N) := rfl
@[simp] theorem ic_s5 : ic true 18 = (1 : 𝔐.N) := rfl

/-! ### Recursion and induction -/

open Classical in
/-- **Recursion on terms and formulas**: G on leaves, M at the inner nodes; the number k grows by `dp q l` below a node with label l that binds a variable. -/
theorem sub_ex {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {M : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)) (hM : Fn fun v : Fin 3 → 𝔐.N => M (v 0) (v 1) (v 2)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧ ∀ q k x, F q k x =
      if x = 0 then 0 else if Lf (hd x) then G q k x else if Bin (hd x) then M (hd x) (F q k (p1 x)) (F q k (p2 x)) else if Qu (hd x) then M (hd x) (F q (k + dp q (hd x)) (p1 x)) 0 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun q k x s => if x = 0 then 0 else if Lf (hd x) then G q k x else
    if Bin (hd x) then M (hd x) (ent s (pair q (pair k (p1 x)))) (ent s (pair q (pair k (p2 x)))) else if Qu (hd x) then M (hd x) (ent s (pair q (pair (k + dp q (hd x)) (p1 x)))) 0 else 0)
    (by gdd [sig_lf, sig_bin, sig_qu, hG.app3, hM.app3, fn_dp.app2])
  refine ⟨F, hF, fun q k x => ?_⟩
  obtain ⟨s, h, val⟩ := e q k x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  have o : k + dp q (hd x) ≤ k + x := add_le_add_right ((dp_le _ _).trans (one_le x0)) k
  rw [val _ _ le_self_add (p1_lt x0), val _ _ le_self_add (p2_lt x0), val _ _ o (p1_lt x0)]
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
theorem sbR_qu (x0 : x ≠ 0) (h : Qu (hd x)) : sbR hG hM q k x = M (hd x) (sbR hG hM q (k + dp q (hd x)) (p1 x)) 0 := by
  conv_lhs => rw [sbR, (sub_ex hG hM).choose_spec.2, if_neg x0, if_neg h.nlf, if_neg h.nbin, if_pos h]
  rfl
theorem sbR_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : sbR hG hM q k x = 0 := by
  rw [sbR, (sub_ex hG hM).choose_spec.2, if_neg h, if_neg h', if_neg h'']; split_ifs <;> rfl
end
/-- **Induction on codes**, with a number that may change: 0, leaves, the two kinds of nodes, other numbers. -/
theorem sb_ind {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (z : ∀ k, R 0 k) (lf : ∀ x k, x ≠ 0 → Lf (hd x) → R x k)
    (bin : ∀ x k, x ≠ 0 → Bin (hd x) → R (p1 x) k → R (p2 x) k → R x k) (qu : ∀ x k, x ≠ 0 → Qu (hd x) → (∀ k', R (p1 x) k') → R x k)
    (junk : ∀ x k, ¬ Lf (hd x) → ¬ Bin (hd x) → ¬ Qu (hd x) → R x k) : ∀ x k, R x k := by
  refine strong2 h fun x ih k => ?_
  by_cases x0 : x = 0
  · exact x0 ▸ z k
  by_cases h1 : Lf (hd x)
  · exact lf x k x0 h1
  by_cases h2 : Bin (hd x)
  · exact bin x k x0 h2 (ih _ (p1_lt x0) k) (ih _ (p2_lt x0) k)
  by_cases h3 : Qu (hd x)
  · exact qu x k x0 h3 (ih _ (p1_lt x0))
  · exact junk x k h1 h2 h3

/-! ### A term or a value in place of a bound variable -/

open Classical in
/-- At a leaf: q is the label of the variables together with what comes in their place. -/
noncomputable def insG (q k x : 𝔐.N) : 𝔐.N := if hd x = fst q ∧ p1 x = k then snd q else x
theorem fn_insG : Fn fun v : Fin 3 → 𝔐.N => insG (v 0) (v 1) (v 2) := by unfold insG; gdd
/-- **t in place of the bound variable k of sort b in x.** -/
noncomputable def ins (b : Bool) (t k x : 𝔐.N) : 𝔐.N := sbR fn_insG fn_ndN (pair (vl b) t) k x
/-- **The value v in place of the bound variable k of sort b in x**, closed terms replaced by their values. -/
noncomputable def rep (b : Bool) (v k x : 𝔐.N) : 𝔐.N := sbR fn_insG fn_mk (pair (vl b) v) k x
theorem fn_ins (b : Bool) : Fn fun v : Fin 3 → 𝔐.N => ins b (v 0) (v 1) (v 2) := fn_sbR.app3 (by rdd) (.var 1) (.var 2)
theorem fn_rep (b : Bool) : Fn fun v : Fin 3 → 𝔐.N => rep b (v 0) (v 1) (v 2) := fn_sbR.app3 (by rdd) (.var 1) (.var 2)
section
variable {b : Bool} {t v k x y l a : 𝔐.N}
@[simp] theorem ins_zero : ins b t k 0 = 0 := sbR_zero
@[simp] theorem rep_zero : rep b v k 0 = 0 := sbR_zero
theorem ins_lf (x0 : x ≠ 0) (h : Lf (hd x)) : ins b t k x = insG (pair (vl b) t) k x := sbR_lf x0 h
theorem rep_lf (x0 : x ≠ 0) (h : Lf (hd x)) : rep b v k x = insG (pair (vl b) v) k x := sbR_lf x0 h
theorem ins_bin (x0 : x ≠ 0) (h : Bin (hd x)) : ins b t k x = ndN (hd x) (ins b t k (p1 x)) (ins b t k (p2 x)) := sbR_bin x0 h
theorem rep_bin (x0 : x ≠ 0) (h : Bin (hd x)) : rep b v k x = mk (hd x) (rep b v k (p1 x)) (rep b v k (p2 x)) := sbR_bin x0 h
theorem ins_qu (x0 : x ≠ 0) (h : Qu (hd x)) : ins b t k x = ndN (hd x) (ins b t (k + dp (pair (vl b) t) (hd x)) (p1 x)) 0 := sbR_qu x0 h
theorem mk_qu (h : Qu l) : mk l x y = ndN l x y := by obtain ⟨j, rfl, h⟩ := h.lab; exact mk_ndN (by omega) (by omega)
theorem rep_qu (x0 : x ≠ 0) (h : Qu (hd x)) : rep b v k x = ndN (hd x) (rep b v (k + dp (pair (vl b) v) (hd x)) (p1 x)) 0 := (sbR_qu x0 h).trans (mk_qu h)
theorem ins_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : ins b t k x = 0 := sbR_junk h h' h''
theorem rep_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : rep b v k x = 0 := sbR_junk h h' h''
/-- The other leaves stay. -/
theorem insG_ne {j : ℕ} (e : hd x = L j) (h : j ≠ 2) (h' : j ≠ 14) : insG (pair (vl b) t) k x = x := by
  obtain ⟨i, hi, hi'⟩ := vl_eq (𝔐 := 𝔐) b
  rw [insG, if_neg]; rintro ⟨c, -⟩; rw [e, fst_pair, hi, L_inj] at c; omega
@[simp] theorem rep_cst : rep b v k (cst a) = cst a := by rw [rep_lf (nd_ne _ _ _) (by simp), insG_ne (hd_nd _ _ _) (by norm_num) (by norm_num)]

theorem rep_mk (h : Bin l) : rep b v k (mk l x y) = mk l (rep b v k x) (rep b v k y) := by
  by_cases h1 : l = L 3 ∧ x = cst (p1 x)
  · rw [h1.1, h1.2, mk_S, rep_cst, rep_cst, mk_S]
  by_cases h2 : l = L 4 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h2.1, h2.2.1, h2.2.2, mk_A, rep_cst, rep_cst, rep_cst, mk_A]
  by_cases h3 : l = L 5 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h3.1, h3.2.1, h3.2.2, mk_M, rep_cst, rep_cst, rep_cst, mk_M]
  by_cases h4 : l = L 19 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h4.1, h4.2.1, h4.2.2, mk_C, rep_cst, rep_cst, rep_cst, mk_C]
  · rw [mk, if_neg h1, if_neg h2, if_neg h3, if_neg h4, rep_bin ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, p2_ndN]
end
section
variable (b : Bool) (t v k s X A B F a : 𝔐.N)
/-- The clauses of `ins` and `rep`. -/
theorem ins_nd {j : ℕ} (h : Bin (L j : 𝔐.N)) : ins b t k (nd j A B) = nd j (ins b t k A) (ins b t k B) := by rw [ins_bin (nd_ne _ _ _) (by rwa [hd_nd])]; simp
theorem rep_nd {j : ℕ} (h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) (l' : j ≠ 19 := by omega) : rep b v k (nd j A B) = nd j (rep b v k A) (rep b v k B) := by rw [rep_bin (nd_ne _ _ _) (by rwa [hd_nd])]; simp [mk_ndN l l']
theorem ins_qd {j : ℕ} (h : Qu (L j : 𝔐.N)) : ins b t k (nd j F 0) = nd j (ins b t (k + ic b j) F) 0 := by rw [ins_qu (nd_ne _ _ _) (by rwa [hd_nd])]; simp [dp_vl]
theorem rep_qd {j : ℕ} (h : Qu (L j : 𝔐.N)) : rep b v k (nd j F 0) = nd j (rep b v (k + ic b j) F) 0 := by rw [rep_qu (nd_ne _ _ _) (by rwa [hd_nd])]; simp [dp_vl]
@[simp] theorem ins_Sc : ins b t k (Sc s) = Sc (ins b t k s) := by rw [ins_nd _ _ _ _ _ (by simp), ins_zero]
@[simp] theorem ins_Ad : ins b t k (Ad A B) = Ad (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Mu : ins b t k (Mu A B) = Mu (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Ch : ins b t k (Ch A B) = Ch (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Eq : ins b t k (Eq' A B) = Eq' (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Ne : ins b t k (Ne' A B) = Ne' (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_An : ins b t k (An A B) = An (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Or : ins b t k (Or' A B) = Or' (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_El : ins b t k (El s X) = El (ins b t k s) (ins b t k X) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Nl : ins b t k (Nl s X) = Nl (ins b t k s) (ins b t k X) := ins_nd _ _ _ _ _ (by simp)
@[simp] theorem ins_Al : ins b t k (Al F) = Al (ins b t (k + ic b 10) F) := ins_qd _ _ _ _ (by simp)
@[simp] theorem ins_Ex : ins b t k (Ex' F) = Ex' (ins b t (k + ic b 11) F) := ins_qd _ _ _ _ (by simp)
@[simp] theorem ins_Cm : ins b t k (Cm F) = Cm (ins b t (k + ic b 12) F) := ins_qd _ _ _ _ (by simp)
@[simp] theorem ins_As : ins b t k (As F) = As (ins b t (k + ic b 17) F) := ins_qd _ _ _ _ (by simp)
@[simp] theorem ins_Es : ins b t k (Es F) = Es (ins b t (k + ic b 18) F) := ins_qd _ _ _ _ (by simp)
@[simp] theorem rep_Eq : rep b v k (Eq' A B) = Eq' (rep b v k A) (rep b v k B) := rep_nd _ _ _ _ _ (by simp) (by norm_num)
@[simp] theorem rep_Ne : rep b v k (Ne' A B) = Ne' (rep b v k A) (rep b v k B) := rep_nd _ _ _ _ _ (by simp) (by norm_num)
@[simp] theorem rep_An : rep b v k (An A B) = An (rep b v k A) (rep b v k B) := rep_nd _ _ _ _ _ (by simp) (by norm_num)
@[simp] theorem rep_Or : rep b v k (Or' A B) = Or' (rep b v k A) (rep b v k B) := rep_nd _ _ _ _ _ (by simp) (by norm_num)
@[simp] theorem rep_El : rep b v k (El s X) = El (rep b v k s) (rep b v k X) := rep_nd _ _ _ _ _ (by simp) (by norm_num)
@[simp] theorem rep_Nl : rep b v k (Nl s X) = Nl (rep b v k s) (rep b v k X) := rep_nd _ _ _ _ _ (by simp) (by norm_num)
@[simp] theorem rep_Al : rep b v k (Al F) = Al (rep b v (k + ic b 10) F) := rep_qd _ _ _ _ (by simp)
@[simp] theorem rep_Ex : rep b v k (Ex' F) = Ex' (rep b v (k + ic b 11) F) := rep_qd _ _ _ _ (by simp)
@[simp] theorem rep_Cm : rep b v k (Cm F) = Cm (rep b v (k + ic b 12) F) := rep_qd _ _ _ _ (by simp)
@[simp] theorem rep_As : rep b v k (As F) = As (rep b v (k + ic b 17) F) := rep_qd _ _ _ _ (by simp)
@[simp] theorem rep_Es : rep b v k (Es F) = Es (rep b v (k + ic b 18) F) := rep_qd _ _ _ _ (by simp)
@[simp] theorem ins_cst : ins b t k (cst a) = cst a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG_ne (hd_nd _ _ _) (by norm_num) (by norm_num)]
@[simp] theorem ins_fv : ins b t k (fv a) = fv a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG_ne (hd_nd _ _ _) (by norm_num) (by norm_num)]
@[simp] theorem ins_fX : ins b t k (fX a) = fX a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG_ne (hd_nd _ _ _) (by norm_num) (by norm_num)]
open Classical in
theorem ins_bv : ins false t k (bv a) = if a = k then t else bv a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
open Classical in
theorem ins_bX : ins true t k (bX a) = if a = k then t else bX a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
@[simp] theorem ins_bv' : ins true t k (bv a) = bv a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
@[simp] theorem ins_bX' : ins false t k (bX a) = bX a := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
open Classical in
theorem rep_bv : rep false v k (bv a) = if a = k then v else bv a := by rw [rep_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
open Classical in
theorem rep_bX : rep true v k (bX a) = if a = k then v else bX a := by rw [rep_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
@[simp] theorem rep_bv' : rep true v k (bv a) = bv a := by rw [rep_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
@[simp] theorem rep_bX' : rep false v k (bX a) = bX a := by rw [rep_lf (nd_ne _ _ _) (by simp), insG]; simp [vl]
end

/-! ### Negation -/

open Classical in
/-- One step of the negation. -/
noncomputable def ngT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else if hd x = L 8 then Or' (N (p1 x)) (N (p2 x)) else if hd x = L 9 then An (N (p1 x)) (N (p2 x))
  else if hd x = L 10 then Ex' (N (p1 x)) else if hd x = L 11 then Al (N (p1 x)) else if hd x = L 15 then Nl (p1 x) (p2 x) else if hd x = L 16 then El (p1 x) (p2 x)
  else if hd x = L 17 then Es (N (p1 x)) else if hd x = L 18 then As (N (p1 x)) else 0
open Classical in
theorem ng_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else ngT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else ngT (fun y => ent s y) x) (by unfold ngT; gdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [if_neg x0, if_neg x0]; unfold ngT; beta_reduce; rw [val _ (p1_lt x0), val _ (p2_lt x0)]
/-- **The negation**: = and ≠, ∈ and ∉, ∧ and ∨, ∀ and ∃ are exchanged. Set terms stay. -/
noncomputable def ng (x : 𝔐.N) : 𝔐.N := ng_ex.choose x
theorem fn_ng : Fn fun v : Fin 1 → 𝔐.N => ng (v 0) := ng_ex.choose_spec.1
@[simp] theorem ng_zero : ng (0 : 𝔐.N) = 0 := by rw [ng, ng_ex.choose_spec.2, if_pos rfl]
theorem ng_def {x : 𝔐.N} (x0 : x ≠ 0) : ng x = ngT ng x := by conv_lhs => rw [ng, ng_ex.choose_spec.2, if_neg x0]
                                                              rfl
section
variable (x y F : 𝔐.N)
@[simp] theorem ng_Eq : ng (Eq' x y) = Ne' x y := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_Ne : ng (Ne' x y) = Eq' x y := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_An : ng (An x y) = Or' (ng x) (ng y) := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_Or : ng (Or' x y) = An (ng x) (ng y) := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_Al : ng (Al F) = Ex' (ng F) := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_Ex : ng (Ex' F) = Al (ng F) := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_El : ng (El x y) = Nl x y := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_Nl : ng (Nl x y) = El x y := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_As : ng (As F) = Es (ng F) := by rw [ng_def (nd_ne _ _ _), ngT]; simp
@[simp] theorem ng_Es : ng (Es F) = As (ng F) := by rw [ng_def (nd_ne _ _ _), ngT]; simp
end
/-- Terms and set terms have the negation 0; so has every number without a label of a formula. -/
theorem ng_low {x : 𝔐.N} (h : ∀ j : ℕ, (6 ≤ j ∧ j ≤ 11) ∨ (15 ≤ j ∧ j ≤ 18) → hd x ≠ L j) : ng x = 0 := by
  by_cases x0 : x = 0
  · rw [x0, ng_zero]
  rw [ng_def x0, ngT]
  simp only [h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega), h 15 (by omega), h 16 (by omega), h 17 (by omega), h 18 (by omega), if_false]
theorem ng_lab {x : 𝔐.N} {j : ℕ} (e : hd x = L j) (h : j < 6 ∨ (12 ≤ j ∧ j ≤ 14) ∨ j = 19) : ng x = 0 := ng_low fun i hi c => by have := L_inj.mp (e.symm.trans c); omega
theorem lab_mk {j : ℕ} (x y : 𝔐.N) (h : j < 6 ∨ j = 19) : ∃ i, (i < 6 ∨ i = 19) ∧ hd (mk (L j) x y) = L i := by
  rcases mk_cases (L j) x y with ⟨c, e, -⟩ | e
  · exact ⟨0, by omega, by rw [e, hd_nd]⟩
  · exact ⟨j, h, by rw [e, hd_ndN]⟩

/-- An operation with these properties commutes with the negation. -/
theorem comm_ng {O : 𝔐.N → 𝔐.N → 𝔐.N} (hO : Fn fun v : Fin 2 → 𝔐.N => O (v 0) (v 1)) (d : 𝔐.N → 𝔐.N → 𝔐.N) (z : ∀ k, O k 0 = 0) (lf : ∀ x k, x ≠ 0 → Lf (hd x) → ng (O k x) = 0)
    (bin : ∀ x k, x ≠ 0 → Bin (hd x) → O k x = mk (hd x) (O k (p1 x)) (O k (p2 x))) (qu : ∀ x k, x ≠ 0 → Qu (hd x) → O k x = ndN (hd x) (O (d k (hd x)) (p1 x)) 0)
    (dd : ∀ k, d k (L 10) = d k (L 11) ∧ d k (L 17) = d k (L 18)) (junk : ∀ x k, ¬ Lf (hd x) → ¬ Bin (hd x) → ¬ Qu (hd x) → O k x = 0) (x k : 𝔐.N) : O k (ng x) = ng (O k x) := by
  have bn (k A B : 𝔐.N) {j : ℕ} (h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) (l' : j ≠ 19 := by omega) : O k (nd j A B) = nd j (O k A) (O k B) := by rw [bin _ _ (nd_ne _ _ _) (by rwa [hd_nd])]; simp [mk_ndN l l']
  have qn (k F : 𝔐.N) {j : ℕ} (h : Qu (L j : 𝔐.N)) : O k (nd j F 0) = nd j (O (d k (L j)) F) 0 := by rw [qu _ _ (nd_ne _ _ _) (by rwa [hd_nd])]; simp
  refine sb_ind (R := fun x k => O k (ng x) = ng (O k x)) (by gdd [hO.app2, fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ x k
  · intro k; rw [ng_zero, z, ng_zero]
  · intro x k x0 h
    rw [lf x k x0 h]; obtain ⟨j, e, h⟩ := h.lab
    rw [ng_lab e (by omega), z]
  · intro x k x0 h a b
    rw [bin x k x0 h]; obtain ⟨j, e, h⟩ := h.lab
    by_cases l : j < 6 ∨ j = 19
    · obtain ⟨i, li, hi⟩ := lab_mk (O k (p1 x)) (O k (p2 x)) l
      rw [ng_lab e (by omega), z, e, ng_lab hi (by omega)]
    · rw [ng_def x0, ngT, e, mk_ndN (by omega)]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 3 omega
      on_goal 7 => omega
      all_goals simp only [L_inj]; norm_num; first | exact bn _ _ _ (by simp) (by norm_num) | (rw [bn _ _ _ (by simp) (by norm_num), a, b])
  · intro x k x0 h a
    rw [qu x k x0 h]; obtain ⟨j, e, h⟩ := h.lab
    rw [ng_def x0, ngT, e, ndN_L]
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [L_inj] <;> norm_num
    · rw [qn _ _ (by simp), a, (dd k).1]
    · rw [qn _ _ (by simp), a, (dd k).1]
    · rw [z, ng_lab (hd_nd _ _ _) (by norm_num)]
    · rw [qn _ _ (by simp), a, (dd k).2]
    · rw [qn _ _ (by simp), a, (dd k).2]
  · intro x k h1 h2 h3
    rw [junk x k h1 h2 h3, ng_low fun j hj => junk_lab h1 h2 h3 j (by omega), z, ng_zero]
theorem rep_ng {b : Bool} {v : 𝔐.N} (hv : ng v = 0) (x k : 𝔐.N) : rep b v k (ng x) = ng (rep b v k x) := by
  refine comm_ng (O := fun k x => rep b v k x) ((fn_rep b).app3 (.const _) (.var 0) (.var 1)) (fun k l => k + dp (pair (vl b) v) l) (fun _ => rep_zero) (fun x k x0 h => ?_) (fun _ _ => rep_bin) (fun _ _ => rep_qu)
    (fun k => by rw [dp_vl, dp_vl, dp_vl, dp_vl]; cases b <;> simp) (fun _ _ => rep_junk) x k
  rw [rep_lf x0 h, insG]; split_ifs
  · rwa [snd_pair]
  · obtain ⟨j, e, h⟩ := h.lab; exact ng_lab e (by omega)
/-! ### Two ranks -/

open Classical in
/-- One more, but 0 stays 0. -/
noncomputable def up (n : 𝔐.N) : 𝔐.N := if n = 0 then 0 else n + 1
open Classical in
noncomputable def shT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 8 ∨ hd x = L 9 then up (if N (p1 x) ≤ N (p2 x) then N (p2 x) else N (p1 x)) else if hd x = L 10 ∨ hd x = L 11 then up (N (p1 x)) else if hd x = L 17 ∨ hd x = L 18 then N (p1 x) + 1 else 0
open Classical in
noncomputable def frT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 8 ∨ hd x = L 9 then (if N (p1 x) ≤ N (p2 x) then N (p2 x) else N (p1 x)) + 1 else if hd x = L 10 ∨ hd x = L 11 ∨ hd x = L 17 ∨ hd x = L 18 then N (p1 x) + 1
  else if hd x = L 12 then N (p1 x) else if hd x = L 15 ∨ hd x = L 16 then N (p2 x) + 1 else 0
open Classical in
theorem sh_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else shT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else shT (fun y => ent s y) x) (by unfold shT up; gdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [if_neg x0, if_neg x0]; unfold shT; beta_reduce; rw [val _ (p1_lt x0), val _ (p2_lt x0)]
open Classical in
theorem fr_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else frT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else frT (fun y => ent s y) x) (by unfold frT; gdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [if_neg x0, if_neg x0]; unfold frT; beta_reduce; rw [val _ (p1_lt x0), val _ (p2_lt x0)]
/-- **The height of the quantifiers over sets**: 0 for a formula without such a quantifier, however large; each connective above one and each quantifier over sets adds 1. Set terms count 0. -/
noncomputable def sh (x : 𝔐.N) : 𝔐.N := sh_ex.choose x
/-- **The usual rank**, where t ∈ {x : A} has the rank of A plus 1. -/
noncomputable def fr (x : 𝔐.N) : 𝔐.N := fr_ex.choose x
theorem fn_sh : Fn fun v : Fin 1 → 𝔐.N => sh (v 0) := sh_ex.choose_spec.1
theorem fn_fr : Fn fun v : Fin 1 → 𝔐.N => fr (v 0) := fr_ex.choose_spec.1
@[simp] theorem sh_zero : sh (0 : 𝔐.N) = 0 := by rw [sh, sh_ex.choose_spec.2, if_pos rfl]
@[simp] theorem fr_zero : fr (0 : 𝔐.N) = 0 := by rw [fr, fr_ex.choose_spec.2, if_pos rfl]
theorem sh_def {x : 𝔐.N} (x0 : x ≠ 0) : sh x = shT sh x := by conv_lhs => rw [sh, sh_ex.choose_spec.2, if_neg x0]
                                                              rfl
theorem fr_def {x : 𝔐.N} (x0 : x ≠ 0) : fr x = frT fr x := by conv_lhs => rw [fr, fr_ex.choose_spec.2, if_neg x0]
                                                              rfl
section
variable (x y F n : 𝔐.N)
@[simp] theorem sh_An : sh (An x y) = up (max (sh x) (sh y)) := by rw [sh_def (nd_ne _ _ _), shT, max_def]; simp
@[simp] theorem sh_Or : sh (Or' x y) = up (max (sh x) (sh y)) := by rw [sh_def (nd_ne _ _ _), shT, max_def]; simp
@[simp] theorem sh_Al : sh (Al F) = up (sh F) := by rw [sh_def (nd_ne _ _ _), shT]; simp
@[simp] theorem sh_Ex : sh (Ex' F) = up (sh F) := by rw [sh_def (nd_ne _ _ _), shT]; simp
@[simp] theorem sh_As : sh (As F) = sh F + 1 := by rw [sh_def (nd_ne _ _ _), shT]; simp
@[simp] theorem sh_Es : sh (Es F) = sh F + 1 := by rw [sh_def (nd_ne _ _ _), shT]; simp
@[simp] theorem fr_An : fr (An x y) = max (fr x) (fr y) + 1 := by rw [fr_def (nd_ne _ _ _), frT, max_def]; simp
@[simp] theorem fr_Or : fr (Or' x y) = max (fr x) (fr y) + 1 := by rw [fr_def (nd_ne _ _ _), frT, max_def]; simp
@[simp] theorem fr_Al : fr (Al F) = fr F + 1 := by rw [fr_def (nd_ne _ _ _), frT]; simp
@[simp] theorem fr_Ex : fr (Ex' F) = fr F + 1 := by rw [fr_def (nd_ne _ _ _), frT]; simp
@[simp] theorem fr_As : fr (As F) = fr F + 1 := by rw [fr_def (nd_ne _ _ _), frT]; simp
@[simp] theorem fr_Es : fr (Es F) = fr F + 1 := by rw [fr_def (nd_ne _ _ _), frT]; simp
@[simp] theorem fr_Cm : fr (Cm F) = fr F := by rw [fr_def (nd_ne _ _ _), frT]; simp
@[simp] theorem fr_El : fr (El x y) = fr y + 1 := by rw [fr_def (nd_ne _ _ _), frT]; simp
@[simp] theorem fr_Nl : fr (Nl x y) = fr y + 1 := by rw [fr_def (nd_ne _ _ _), frT]; simp
end
@[simp] theorem up_zero : up (0 : 𝔐.N) = 0 := if_pos rfl
theorem up_eq {n : 𝔐.N} : up n = 0 ↔ n = 0 := by unfold up; split_ifs with h; exacts [iff_of_true rfl h, iff_of_false (succ_ne_zero _) h]
theorem sh_low {x : 𝔐.N} (h : ∀ j : ℕ, (8 ≤ j ∧ j ≤ 11) ∨ j = 17 ∨ j = 18 → hd x ≠ L j) : sh x = 0 := by
  by_cases x0 : x = 0
  · rw [x0, sh_zero]
  rw [sh_def x0, shT]; simp only [h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega), h 17 (by omega), h 18 (by omega), or_self, if_false]
theorem fr_low {x : 𝔐.N} (h : ∀ j : ℕ, (8 ≤ j ∧ j ≤ 12) ∨ (15 ≤ j ∧ j ≤ 18) → hd x ≠ L j) : fr x = 0 := by
  by_cases x0 : x = 0
  · rw [x0, fr_zero]
  rw [fr_def x0, frT]
  simp only [h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega), h 12 (by omega), h 15 (by omega), h 16 (by omega), h 17 (by omega), h 18 (by omega), or_self, if_false]
theorem sh_lab {x : 𝔐.N} {j : ℕ} (e : hd x = L j) (h : j < 8 ∨ (12 ≤ j ∧ j ≤ 16) ∨ j = 19) : sh x = 0 := sh_low fun i hi c => by have := L_inj.mp (e.symm.trans c); omega
theorem fr_lab {x : 𝔐.N} {j : ℕ} (e : hd x = L j) (h : j < 8 ∨ j = 13 ∨ j = 14 ∨ j = 19) : fr x = 0 := fr_low fun i hi c => by have := L_inj.mp (e.symm.trans c); omega
@[simp] theorem sh_cst (n : 𝔐.N) : sh (cst n) = 0 := sh_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem fr_cst (n : 𝔐.N) : fr (cst n) = 0 := fr_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem sh_Cm (A : 𝔐.N) : sh (Cm A) = 0 := sh_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem sh_El (t X : 𝔐.N) : sh (El t X) = 0 := sh_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem sh_Nl (t X : 𝔐.N) : sh (Nl t X) = 0 := sh_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem sh_Eq (s t : 𝔐.N) : sh (Eq' s t) = 0 := sh_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem sh_Ne (s t : 𝔐.N) : sh (Ne' s t) = 0 := sh_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem fr_Eq (s t : 𝔐.N) : fr (Eq' s t) = 0 := fr_lab (hd_nd _ _ _) (by norm_num)
@[simp] theorem fr_Ne (s t : 𝔐.N) : fr (Ne' s t) = 0 := fr_lab (hd_nd _ _ _) (by norm_num)

/-- An operation that keeps the label of each inner node keeps `sh`. -/
theorem comm_sh {O : 𝔐.N → 𝔐.N → 𝔐.N} (hO : Fn fun v : Fin 2 → 𝔐.N => O (v 0) (v 1)) (d : 𝔐.N → 𝔐.N → 𝔐.N) (z : ∀ k, O k 0 = 0) (lf : ∀ x k, x ≠ 0 → Lf (hd x) → sh (O k x) = 0)
    (bin : ∀ x k, x ≠ 0 → Bin (hd x) → O k x = mk (hd x) (O k (p1 x)) (O k (p2 x))) (qu : ∀ x k, x ≠ 0 → Qu (hd x) → O k x = ndN (hd x) (O (d k (hd x)) (p1 x)) 0)
    (junk : ∀ x k, ¬ Lf (hd x) → ¬ Bin (hd x) → ¬ Qu (hd x) → O k x = 0) (x k : 𝔐.N) : sh (O k x) = sh x := by
  refine sb_ind (R := fun x k => sh (O k x) = sh x) (by gdd [hO.app2, fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ x k
  · intro k; rw [z]
  · intro x k x0 h; rw [lf x k x0 h]; obtain ⟨j, e, h⟩ := h.lab; exact (sh_lab e (by omega)).symm
  · intro x k x0 h a b
    rw [bin x k x0 h]; obtain ⟨j, e, h⟩ := h.lab
    by_cases l : j < 6 ∨ j = 19
    · obtain ⟨i, li, hi⟩ := lab_mk (O k (p1 x)) (O k (p2 x)) l
      rw [e, sh_lab hi (by omega), sh_lab e (by omega)]
    · rw [sh_def x0, shT, e, mk_ndN (by omega), sh_def (nd_ne _ _ _), shT]
      simp only [hd_nd, p1_nd, p2_nd, a, b]
  · intro x k x0 h a
    rw [qu x k x0 h]; obtain ⟨j, e, h⟩ := h.lab
    rw [sh_def x0, shT, e, ndN_L, sh_def (nd_ne _ _ _), shT]
    simp only [hd_nd, p1_nd, p2_nd, a, L_inj]
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro x k h1 h2 h3; rw [junk x k h1 h2 h3, sh_low fun j hj => junk_lab h1 h2 h3 j (by omega), sh_zero]
theorem sh_rep {b : Bool} {v : 𝔐.N} (hv : sh v = 0) (x k : 𝔐.N) : sh (rep b v k x) = sh x := by
  refine comm_sh (O := fun k x => rep b v k x) ((fn_rep b).app3 (.const _) (.var 0) (.var 1)) (fun k l => k + dp (pair (vl b) v) l) (fun _ => rep_zero) (fun x k x0 h => ?_) (fun _ _ => rep_bin) (fun _ _ => rep_qu)
    (fun _ _ => rep_junk) x k
  rw [rep_lf x0 h, insG]; split_ifs
  · rwa [snd_pair]
  · obtain ⟨j, e, h⟩ := h.lab; exact sh_lab e (by omega)
/-- **A value of rank 0 in place of a variable does not change the rank.** So a number does not; a set term does. -/
theorem fr_rep {b : Bool} {v : 𝔐.N} (hv : fr v = 0) (x k : 𝔐.N) : fr (rep b v k x) = fr x := by
  refine sb_ind (R := fun x k => fr (rep b v k x) = fr x) (by gdd [(fn_rep b).app3, fn_fr.app1]) ?_ ?_ ?_ ?_ ?_ x k
  · intro k; rw [rep_zero]
  · intro x k x0 h
    obtain ⟨j, e, h'⟩ := h.lab
    rw [rep_lf x0 h, insG, fr_lab e (by omega)]; split_ifs
    · rwa [snd_pair]
    · exact fr_lab e (by omega)
  · intro x k x0 h a b
    rw [rep_bin x0 h]; obtain ⟨j, e, h⟩ := h.lab
    by_cases l : j < 6 ∨ j = 19
    · obtain ⟨i, li, hi⟩ := lab_mk (rep ‹_› v k (p1 x)) (rep ‹_› v k (p2 x)) l
      rw [e, fr_lab hi (by omega), fr_lab e (by omega)]
    · rw [fr_def x0, frT, e, mk_ndN (by omega), fr_def (nd_ne _ _ _), frT]
      simp only [hd_nd, p1_nd, p2_nd, a, b]
  · intro x k x0 h a
    rw [rep_qu x0 h]; obtain ⟨j, e, h⟩ := h.lab
    rw [fr_def x0, frT, e, ndN_L, fr_def (nd_ne _ _ _), frT]
    simp only [hd_nd, p1_nd, p2_nd, a, L_inj]
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro x k h1 h2 h3; rw [rep_junk h1 h2 h3, fr_low fun j hj => junk_lab h1 h2 h3 j (by omega), fr_zero]
end LogicUnity.CrossRepo.WeakBase.Ram
