import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsTrm.lean').read()
g=open(L+'RoadWeakBaseGtzTrm.lean').read()
body=s[s.index("/-! ### Labels -/"):s.index("end LogicUnity.CrossRepo.WeakBase.Gts")]
body=body.replace("Gtz.mk","mk")
def R(a,b,n=1):
    global body
    assert body.count(a)>=1,a
    if n: assert body.count(a)==n,(a,body.count(a))
    body=body.replace(a,b)
R("∨ l = L 9 ∨ l = L 15 ∨ l = L 16\n","∨ l = L 9 ∨ l = L 15 ∨ l = L 16 ∨ l = L 19\n")
R("∨ j = 9 ∨ j = 15 ∨ j = 16","∨ j = 9 ∨ j = 15 ∨ j = 16 ∨ j = 19",2)
R("rcases h with h | h | h | h | h | h | h | h | h <;> exact ⟨_, h","rcases h with h | h | h | h | h | h | h | h | h | h <;> exact ⟨_, h")
R("(l : j < 19)","(l : j < 20)")
R("(h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) : rep b v k (nd j A B)","(h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) (l' : j ≠ 19 := by omega) : rep b v k (nd j A B)")
R("simp [mk_ndN l]","simp [mk_ndN l l']",2)
R("(h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) : O k (nd j A B)","(h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) (l' : j ≠ 19 := by omega) : O k (nd j A B)")
R("(h : j < 6 ∨ (12 ≤ j ∧ j ≤ 14)) : ng x = 0","(h : j < 6 ∨ (12 ≤ j ∧ j ≤ 14) ∨ j = 19) : ng x = 0")
R("(h : j < 6) : ∃ i, i < 6 ∧ hd (mk","(h : j < 6 ∨ j = 19) : ∃ i, (i < 6 ∨ i = 19) ∧ hd (mk")
R("by_cases l : j < 6\n","by_cases l : j < 6 ∨ j = 19\n",3)
R("ng_lab e (.inl l), z, e, ng_lab hi (.inl li)","ng_lab e (by omega), z, e, ng_lab hi (by omega)")
R("      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl\n      iterate 3 omega\n","      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl\n      iterate 3 omega\n      on_goal 7 => omega\n")
R("(h : j < 8 ∨ (12 ≤ j ∧ j ≤ 16)) : sh x = 0","(h : j < 8 ∨ (12 ≤ j ∧ j ≤ 16) ∨ j = 19) : sh x = 0")
R("(h : j < 8 ∨ j = 13 ∨ j = 14) : fr x = 0","(h : j < 8 ∨ j = 13 ∨ j = 14 ∨ j = 19) : fr x = 0")
R("""  by_cases h3 : l = L 5 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h3.1, h3.2.1, h3.2.2, mk_M, rep_cst, rep_cst, rep_cst, mk_M]
  · rw [mk, if_neg h1, if_neg h2, if_neg h3,""","""  by_cases h3 : l = L 5 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h3.1, h3.2.1, h3.2.2, mk_M, rep_cst, rep_cst, rep_cst, mk_M]
  by_cases h4 : l = L 19 ∧ x = cst (p1 x) ∧ y = cst (p1 y)
  · rw [h4.1, h4.2.1, h4.2.2, mk_C, rep_cst, rep_cst, rep_cst, mk_C]
  · rw [mk, if_neg h1, if_neg h2, if_neg h3, if_neg h4,""")
R("@[simp] theorem ins_Eq :","@[simp] theorem ins_Ch : ins b t k (Ch A B) = Ch (ins b t k A) (ins b t k B) := ins_nd _ _ _ _ _ (by simp)\n@[simp] theorem ins_Eq :")
R("obtain ⟨j, rfl, h⟩ := h.lab; exact mk_ndN (by omega)","obtain ⟨j, rfl, h⟩ := h.lab; exact mk_ndN (by omega) (by omega)")
pre='''import LogicUnity.CrossRepo.RoadWeakBaseGtsTrm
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

'''
open('RoadWeakBaseRamTrm.lean','w').write(pre+body+"end LogicUnity.CrossRepo.WeakBase.Ram\n")
