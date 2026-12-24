import LogicUnity.CrossRepo.RoadWeakBaseLoeSen
import LogicUnity.CrossRepo.RoadWeakBaseFinBound

/-!
# WEAK BASE: notations with the ternary Veblen function go into the canonical codes, in every model of RCA₀

* `tv a b c r` = φ(a,b,c) + r, for the ternary Veblen function over ω^x; φ(0,b,c) = φ_b(c). `cV`: the comparison, by the usual clauses (`cV_def`). `NFV x`: normal form. `Z1 x`: all first arguments are 0, which gives the notations below Γ₀.
* `sV`: the sum of a notation. **`cC_sV`**: the comparator of the codes on these sums is `cV`, for all numbers, also at fixed points φ_a(b) = b.
* `nfv_lin`: the notations with their order are a linear order of the model.
* `phS`, `phT`: the source and the canonical code of a notation. `leg_ph`, `sLt_ph`, `cod_ph`, `cLt_ph`: legal, with the order kept in both directions. **`phi_nd_src`**, **`phi_nd_cod`**: no descent there gives no descent of notations.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z : 𝔐.N}
open RCA0

set_option autoImplicit false

/-- φ(a,b,c) + r. -/
def tv (a b c r : 𝔐.N) : 𝔐.N := cons (cons a (cons b c)) r
/-- The three arguments of the first term, and the first term alone. -/
noncomputable def a1 (x : 𝔐.N) : 𝔐.N := hd (hd x)
noncomputable def a2 (x : 𝔐.N) : 𝔐.N := hd (tl (hd x))
noncomputable def a3 (x : 𝔐.N) : 𝔐.N := tl (tl (hd x))
noncomputable def pt (x : 𝔐.N) : 𝔐.N := cons (hd x) 0
section
variable (a b c r : 𝔐.N)
@[simp] theorem a1_tv : a1 (tv a b c r) = a := by simp [a1, tv]
@[simp] theorem a2_tv : a2 (tv a b c r) = b := by simp [a2, tv]
@[simp] theorem a3_tv : a3 (tv a b c r) = c := by simp [a3, tv]
@[simp] theorem tl_tv : tl (tv a b c r) = r := by simp [tv]
@[simp] theorem tv_ne : tv a b c r ≠ 0 := cons_ne _ _
@[simp] theorem pt_tv : pt (tv a b c r) = tv a b c 0 := by simp [pt, tv]
@[simp] theorem pt_ne : pt a ≠ 0 := cons_ne _ _
@[simp] theorem hd_pt : hd (pt a) = hd a := by simp [pt]
@[simp] theorem tl_pt : tl (pt a) = 0 := by simp [pt]
@[simp] theorem a1_pt : a1 (pt a) = a1 a := by simp [a1]
@[simp] theorem a2_pt : a2 (pt a) = a2 a := by simp [a2]
@[simp] theorem a3_pt : a3 (pt a) = a3 a := by simp [a3]
@[simp] theorem pt_pt : pt (pt a) = pt a := by simp [pt]
end
theorem a1_lt (h : x ≠ 0) : a1 x < x := (hd_le _).trans_lt (hd_lt h)
theorem a2_lt (h : x ≠ 0) : a2 x < x := (hd_le _).trans_lt ((tl_le _).trans_lt (hd_lt h))
theorem a3_lt (h : x ≠ 0) : a3 x < x := (tl_le _).trans_lt ((tl_le _).trans_lt (hd_lt h))
theorem pt_le (h : x ≠ 0) : pt x ≤ x := by
  conv_rhs => rw [← pd_add h]
  rw [pt, cons, hd]; refine add_le_add_left ?_ 1
  by_cases k : ∃ a b, pd x = pair a b
  · obtain ⟨a, b, e⟩ := k; rw [e, fst_pair]; exact pair_mono le_rfl zero_le
  · rw [fst_none k, pair]; simp
namespace Fn
variable {n : ℕ} {F G H K : (Fin n → 𝔐.N) → 𝔐.N}
theorem a1 (h : Fn F) : Fn fun v => a1 (F v) := h.hd.hd
theorem a2 (h : Fn F) : Fn fun v => a2 (F v) := h.hd.tl.hd
theorem a3 (h : Fn F) : Fn fun v => a3 (F v) := h.hd.tl.tl
theorem pt (h : Fn F) : Fn fun v => pt (F v) := .cons h.hd (.const 0)
theorem tv (h : Fn F) (k : Fn G) (l : Fn H) (m : Fn K) : Fn fun v => tv (F v) (G v) (H v) (K v) := .cons (.cons h (.cons k l)) m
end Fn

/-! ### The comparison -/

section
variable (E : 𝔐.N → 𝔐.N → Ordering)
/-- φ(a,b,c) against X = φ(a',b',c') for a < a': b against X, then c against X. -/
noncomputable def U2 [DecidableEq 𝔐.N] (x y : 𝔐.N) : Ordering := sel (E (a2 x) (pt y)) (E (a3 x) (pt y)) (if a3 x = 0 then .eq else .gt) .gt
/-- First terms: φ(a,b,c) against φ(a',b',c'). For a = a' and b < b': c against X. -/
noncomputable def TV [DecidableEq 𝔐.N] (x y : 𝔐.N) : Ordering :=
  sel (E (a1 x) (a1 y)) (U2 E x y) (sel (E (a2 x) (a2 y)) (E (a3 x) (pt y)) (E (a3 x) (a3 y)) (E (a3 y) (pt x)).swap) (U2 E y x).swap
/-- Sums, lexicographically. -/
noncomputable def CV [DecidableEq 𝔐.N] (x y : 𝔐.N) : Ordering :=
  if x = 0 then (if y = 0 then .eq else .lt) else if y = 0 then .gt else sel (TV E x y) .lt (E (tl x) (tl y)) .gt
end
open Classical in
theorem CV_congr {E E' : 𝔐.N → 𝔐.N → Ordering} (h : ∀ a b, a + b < x + y → E a b = E' a b) : CV E x y = CV E' x y := by
  by_cases x0 : x = 0
  · simp only [CV, if_pos x0]
  by_cases y0 : y = 0
  · simp only [CV, if_neg x0, if_pos y0]
  have M {a b : 𝔐.N} (l : a < x) (l' : b ≤ y) : E a b = E' a b := h _ _ (add_lt_add_of_lt_of_le l l')
  have M' {a b : 𝔐.N} (l : a < y) (l' : b ≤ x) : E a b = E' a b := h _ _ (by rw [add_comm x y]; exact add_lt_add_of_lt_of_le l l')
  simp only [CV, TV, U2, M (a1_lt x0) (a1_lt y0).le, M (a2_lt x0) (a2_lt y0).le, M (a3_lt x0) (a3_lt y0).le, M (a2_lt x0) (pt_le y0), M (a3_lt x0) (pt_le y0),
    M' (a2_lt y0) (pt_le x0), M' (a3_lt y0) (pt_le x0), M (tl_lt x0) (tl_lt y0).le]
open Classical in
theorem cV_ex : ∃ E : 𝔐.N → 𝔐.N → Ordering, OFn (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧ ∀ x y, E x y = CV E x y := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y w => onum (CV (fun a b => ofnum (ent w (pair a b))) x y)) (by simp only [CV, TV, U2]; odd [Fn.a1, Fn.a2, Fn.a3, Fn.pt])
  refine ⟨fun a b => ofnum (F a b), by odd [hF.app2], fun x y => ?_⟩
  obtain ⟨w, hw, val⟩ := e x y
  beta_reduce
  rw [hw, ofnum_onum]
  exact CV_congr fun a b l => by rw [val a b l]
/-- **The comparison of notations.** -/
noncomputable def cV (x y : 𝔐.N) : Ordering := cV_ex.choose x y
theorem ofn_cV : OFn fun v : Fin 2 → 𝔐.N => cV (v 0) (v 1) := cV_ex.choose_spec.1
open Classical in
/-- **Its clauses.** -/
theorem cV_def (x y : 𝔐.N) : cV x y = CV cV x y := cV_ex.choose_spec.2 x y

/-! ### The map -/

/-- The expression ⟨0; seed, seed; s⟩. -/
def gE (s : 𝔐.N) : 𝔐.N := mv 0 0 0 s
open Classical in
theorem sV_ex : ∃ S : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧ ∀ x, S x = if x = 0 then 0 else tm (mv 0 (gE (S (a1 x))) (gE (S (a2 x))) (S (a3 x)) + 1) 0 (S (tl x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else tm (mv 0 (gE (ent s (a1 x))) (gE (ent s (a2 x))) (ent s (a3 x)) + 1) 0 (ent s (tl x)))
    (by simp only [tm, gE]; tdd [Fn.mv, Fn.a1, Fn.a2, Fn.a3])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with x0
  · rfl
  · rw [val _ (a1_lt x0), val _ (a2_lt x0), val _ (a3_lt x0), val _ (tl_lt x0)]
/-- **The sum of a notation.** -/
noncomputable def sV (x : 𝔐.N) : 𝔐.N := sV_ex.choose x
theorem fn_sV : Fn fun v : Fin 1 → 𝔐.N => sV (v 0) := sV_ex.choose_spec.1
@[simp] theorem sV_zero : sV (0 : 𝔐.N) = 0 := by rw [sV, sV_ex.choose_spec.2, if_pos rfl]
/-- The atom of the first term. -/
noncomputable def aV (x : 𝔐.N) : 𝔐.N := mv 0 (gE (sV (a1 x))) (gE (sV (a2 x))) (sV (a3 x))
theorem sV_ne (h : x ≠ 0) : sV x = tm (aV x + 1) 0 (sV (tl x)) := by rw [sV, sV_ex.choose_spec.2, if_neg h]; rfl
theorem sV_eq_zero : sV x = 0 ↔ x = 0 := ⟨fun h => by by_contra k; rw [sV_ne k] at h; exact tm_ne _ _ _ h, fun h => by rw [h, sV_zero]⟩
@[simp] theorem aV_pt : aV (pt x) = aV x := by simp [aV]

theorem cE_zero : cE (0 : 𝔐.N) 0 = .eq := cE_refl 0
theorem cE_gE (s t : 𝔐.N) : cE (gE s) (gE t) = cC s t := by rw [cE_def]; simp [gE, SE, cE_zero]
theorem cN_refl0 : cN (0 : 𝔐.N) 0 = .eq := by rw [cN_def]; simp
/-- First terms of two such sums. -/
theorem ST_sV (hx : x ≠ 0) (hy : y ≠ 0) : ST cE (sV x) (sV y) = cE (aV x) (aV y) := by
  rw [sV_ne hx, sV_ne hy]; simp only [ST, op_tm, succ_ne_zero, if_false, ato_tm, pd_succ, xp_tm, cN_refl0]; cases cE (aV x) (aV y) <;> rfl
theorem cC_sV_ne (hx : x ≠ 0) (hy : y ≠ 0) : cC (sV x) (sV y) = sel (cE (aV x) (aV y)) .lt (cC (sV (tl x)) (sV (tl y))) .gt := by
  rw [cC_def, SC, if_neg (sV_eq_zero.not.mpr hx), if_neg (sV_eq_zero.not.mpr hy), ST_sV hx hy, sV_ne hx, sV_ne hy, tl_tm, tl_tm]
theorem cC_left (hy : y ≠ 0) : cC (0 : 𝔐.N) (sV y) = .lt := by rw [cC_def, SC, if_pos rfl, if_neg (sV_eq_zero.not.mpr hy)]
theorem cC_right (hx : x ≠ 0) : cC (sV x) (0 : 𝔐.N) = .gt := by rw [cC_swap, cC_left hx]; rfl
/-- The scan of a sum against the atom of y is the comparison with the first term of y. -/
theorem S3_sV {w : 𝔐.N} (h : t3 w = sV z) : S3 cE w (aV y) = cC (sV z) (sV (pt y)) := by
  by_cases z0 : z = 0
  · subst z0; rw [S3, h, sV_zero, if_pos (.inl rfl), cC_left (pt_ne _)]
  rw [cC_sV_ne z0 (pt_ne _), aV_pt, tl_pt, sV_zero, S3, h, sV_ne z0]
  simp only [tm_ne, op_tm, succ_ne_zero, or_self, if_false, ato_tm, pd_succ, xp_tm, tl_tm, true_and]
  by_cases k : tl z = 0
  · rw [k, sV_zero, if_pos rfl, cC_refl]
  · rw [if_neg (sV_eq_zero.not.mpr k), cC_right k]
theorem cE_seed (h : x ≠ 0) : cE 0 x = .lt := by rw [cE_def, SE, if_pos rfl, if_neg h]
theorem cE_gE_aV : cE (gE (sV z)) (aV y) = cC (sV z) (sV (pt y)) := by
  rw [cE_def, SE, if_neg (by simp [gE]), if_neg (by simp [aV]), ← S3_sV (w := gE (sV z)) (by simp [gE])]
  have h : t1 (aV y) ≠ 0 := by simp [aV, gE]
  have k : aV y ≠ 0 := by simp [aV]
  simp only [show hd (gE (sV z)) = 0 by simp [gE], show hd (aV y) = 0 by simp [aV], lt_irrefl, if_false, show t1 (gE (sV z)) = 0 by simp [gE], cE_seed h, sel_lt, S2, show t2 (gE (sV z)) = 0 by simp [gE], cE_seed k]

open Classical in
/-- **On these sums the comparator of the codes is the comparison of the notations**, for all numbers x and y. -/
theorem cC_sV (x y : 𝔐.N) : cC (sV x) (sV y) = cV x y := by
  refine ind_sum2 (R := fun x y => cC (sV x) (sV y) = cV x y) (by odd [ofn_cC.app2, ofn_cV.app2, fn_sV.app1]) (fun x y ih => ?_) x y
  rw [cV_def]
  by_cases x0 : x = 0
  · by_cases y0 : y = 0
    · rw [CV, if_pos x0, if_pos y0, x0, y0]; exact cC_refl _
    · rw [CV, if_pos x0, if_neg y0, x0, sV_zero, cC_left y0]
  by_cases y0 : y = 0
  · rw [CV, if_neg x0, if_pos y0, y0, sV_zero, cC_right x0]
  have M {a b : 𝔐.N} (l : a < x) (l' : b ≤ y) := ih a b (add_lt_add_of_lt_of_le l l')
  have M' {a b : 𝔐.N} (l : a < y) (l' : b ≤ x) := ih a b (by rw [add_comm x y]; exact add_lt_add_of_lt_of_le l l')
  rw [cC_sV_ne x0 y0, CV, if_neg x0, if_neg y0, M (tl_lt x0) (tl_lt y0).le]
  congr 1
  have p (x : 𝔐.N) : hd (aV x) = 0 ∧ t1 (aV x) = gE (sV (a1 x)) ∧ t2 (aV x) = gE (sV (a2 x)) ∧ t3 (aV x) = sV (a3 x) := by simp [aV]
  rw [cE_def, SE, if_neg (by simp [aV]), if_neg (by simp [aV])]
  simp only [S2, S3_sV (p _).2.2.2, (p _).1, (p _).2.1, (p _).2.2.1, (p _).2.2.2, lt_irrefl, if_false, cE_gE, cE_gE_aV, sV_eq_zero, M (a1_lt x0) (a1_lt y0).le, M (a2_lt x0) (a2_lt y0).le, M (a3_lt x0) (a3_lt y0).le,
    M (a2_lt x0) (pt_le y0), M (a3_lt x0) (pt_le y0), M' (a2_lt y0) (pt_le x0), M' (a3_lt y0) (pt_le x0), TV, U2]

theorem cV_swap (x y : 𝔐.N) : cV x y = (cV y x).swap := by rw [← cC_sV, ← cC_sV, cC_swap]
theorem cV_refl (x : 𝔐.N) : cV x x = .eq := by rw [← cC_sV, cC_refl]
theorem cV_T3 (x y z : 𝔐.N) : T3 (cV x y) (cV y z) (cV x z) := by simp only [← cC_sV]; exact cC_T3 _ _ _
open Classical in
theorem cV_ne (hx : x ≠ 0) (hy : y ≠ 0) : cV x y = sel (TV cV x y) .lt (cV (tl x) (tl y)) .gt := by rw [cV_def, CV, if_neg hx, if_neg hy]
open Classical in
theorem cV_pt (x y : 𝔐.N) : cV (pt x) (pt y) = TV cV x y := by
  rw [cV_ne (pt_ne _) (pt_ne _), tl_pt, tl_pt, cV_refl]; simp only [TV, U2, a1_pt, a2_pt, a3_pt, pt_pt]
  generalize sel (cV (a1 x) (a1 y)) _ _ _ = r; cases r <;> rfl
theorem cE_aV (x y : 𝔐.N) : cE (aV x) (aV y) = cV (pt x) (pt y) := by
  rw [← cC_sV, cC_sV_ne (pt_ne _) (pt_ne _), aV_pt, aV_pt, tl_pt, tl_pt, cC_refl]; cases cE (aV x) (aV y) <;> rfl

/-! ### Normal forms -/

open Classical in
theorem nfv_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ x, P x ↔ x = 0 ∨ x = tv (a1 x) (a2 x) (a3 x) (tl x) ∧ (P (a1 x) ∧ P (a2 x) ∧ P (a3 x) ∧ P (tl x)) ∧
    (cV (a1 x) (pt x) = .lt ∧ cV (a2 x) (pt x) = .lt ∧ cV (a3 x) (pt x) = .lt) ∧ (tl x = 0 ∨ cV (pt (tl x)) (pt x) ≠ .gt) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 ∨ x = tv (a1 x) (a2 x) (a3 x) (tl x) ∧ (ent s (a1 x) = 1 ∧ ent s (a2 x) = 1 ∧ ent s (a3 x) = 1 ∧ ent s (tl x) = 1) ∧
    (cV (a1 x) (pt x) = .lt ∧ cV (a2 x) (pt x) = .lt ∧ cV (a3 x) (pt x) = .lt) ∧ (tl x = 0 ∨ ¬ cV (pt (tl x)) (pt x) = .gt) then 1 else 0)
    (by odd [Fn.a1, Fn.a2, Fn.a3, Fn.pt, Fn.tv, OFn.sig, ofn_cV.app2])
  refine ⟨fun x => F x = 1, by rdd [hF.app1], fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  beta_reduce
  by_cases x0 : x = 0
  · rw [h, if_pos (.inl x0)]; exact iff_of_true rfl (.inl x0)
  rw [h, ← val _ (a1_lt x0), ← val _ (a2_lt x0), ← val _ (a3_lt x0), ← val _ (tl_lt x0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **x is a notation in normal form**: hereditarily, the arguments of a term are below the term, and the terms of a sum do not increase. -/
def NFV (x : 𝔐.N) : Prop := nfv_ex.choose x
theorem sig_nfv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => NFV (v 0) := nfv_ex.choose_spec.1
theorem nfv_iff : NFV x ↔ x = 0 ∨ x = tv (a1 x) (a2 x) (a3 x) (tl x) ∧ (NFV (a1 x) ∧ NFV (a2 x) ∧ NFV (a3 x) ∧ NFV (tl x)) ∧
    (cV (a1 x) (pt x) = .lt ∧ cV (a2 x) (pt x) = .lt ∧ cV (a3 x) (pt x) = .lt) ∧ (tl x = 0 ∨ cV (pt (tl x)) (pt x) ≠ .gt) := nfv_ex.choose_spec.2 x
theorem nfv_zero : NFV (0 : 𝔐.N) := nfv_iff.mpr (.inl rfl)
theorem nfv_tv {a b c r : 𝔐.N} : NFV (tv a b c r) ↔ (NFV a ∧ NFV b ∧ NFV c ∧ NFV r) ∧ (cV a (tv a b c 0) = .lt ∧ cV b (tv a b c 0) = .lt ∧ cV c (tv a b c 0) = .lt) ∧ (r = 0 ∨ cV (pt r) (tv a b c 0) ≠ .gt) := by
  rw [nfv_iff]; simp
open Classical in
theorem zo_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ x, P x ↔ x = 0 ∨ a1 x = 0 ∧ P (a2 x) ∧ P (a3 x) ∧ P (tl x) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 ∨ a1 x = 0 ∧ ent s (a2 x) = 1 ∧ ent s (a3 x) = 1 ∧ ent s (tl x) = 1 then 1 else 0) (by tdd [Fn.a1, Fn.a2, Fn.a3])
  refine ⟨fun x => F x = 1, by rdd [hF.app1], fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  beta_reduce
  by_cases x0 : x = 0
  · rw [h, if_pos (.inl x0)]; exact iff_of_true rfl (.inl x0)
  rw [h, ← val _ (a2_lt x0), ← val _ (a3_lt x0), ← val _ (tl_lt x0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **All first arguments are 0**: only the binary function φ_b(c) occurs. -/
def Z1 (x : 𝔐.N) : Prop := zo_ex.choose x
theorem sig_zo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Z1 (v 0) := zo_ex.choose_spec.1
theorem zo_iff : Z1 x ↔ x = 0 ∨ a1 x = 0 ∧ Z1 (a2 x) ∧ Z1 (a3 x) ∧ Z1 (tl x) := zo_ex.choose_spec.2 x

open Classical in
/-- **On normal forms ≡ is equality.** -/
theorem eq_of_cV (h : NFV x) (k : NFV y) (e : cV x y = .eq) : x = y := by
  revert h k e
  refine ind_sum2 (R := fun x y => NFV x → NFV y → cV x y = .eq → x = y) (by odd [sig_nfv.ap1, OFn.sig, ofn_cV.app2]) (fun x y ih h k e => ?_) x y
  by_cases x0 : x = 0
  · by_contra y0; rw [cV_def, CV, if_pos x0, if_neg fun y0' => y0 (x0.trans y0'.symm)] at e; cases e
  by_cases y0 : y = 0
  · rw [cV_def, CV, if_neg x0, if_pos y0] at e; cases e
  obtain ⟨p, ⟨h1, h2, h3, h4⟩, ⟨-, l2, l3⟩, -⟩ := (nfv_iff.mp h).resolve_left x0
  obtain ⟨q, ⟨k1, k2, k3, k4⟩, ⟨-, m2, m3⟩, -⟩ := (nfv_iff.mp k).resolve_left y0
  rw [cV_ne x0 y0] at e
  have t : TV cV x y = .eq ∧ cV (tl x) (tl y) = .eq := by revert e; cases TV cV x y <;> simp
  have w := (cV_pt x y).trans t.1
  have w' : cV (pt y) (pt x) = .eq := by rw [cV_swap, w]; rfl
  have l2 := (cV_T3 _ _ (pt y)).2.1 l2 (by rw [w]; simp)
  have l3 := (cV_T3 _ _ (pt y)).2.1 l3 (by rw [w]; simp)
  have m2 := (cV_T3 _ _ (pt x)).2.1 m2 (by rw [w']; simp)
  have m3 := (cV_T3 _ _ (pt x)).2.1 m3 (by rw [w']; simp)
  have i1 := ih _ _ (add_lt_add (a1_lt x0) (a1_lt y0)) h1 k1
  have i2 := ih _ _ (add_lt_add (a2_lt x0) (a2_lt y0)) h2 k2
  have i3 := ih _ _ (add_lt_add (a3_lt x0) (a3_lt y0)) h3 k3
  have i4 := ih _ _ (add_lt_add (tl_lt x0) (tl_lt y0)) h4 k4 t.2
  have t := t.1
  simp only [TV, U2, l2, l3, m2, m3] at t
  have j : cV (a1 x) (a1 y) = .eq ∧ cV (a2 x) (a2 y) = .eq ∧ cV (a3 x) (a3 y) = .eq := by
    revert t; cases cV (a1 x) (a1 y) <;> cases cV (a2 x) (a2 y) <;> simp
  rw [p, q, i1 j.1, i2 j.2.1, i3 j.2.2, i4]

/-- The order of the notations. -/
def vLt (x y : 𝔐.N) : Prop := cV x y = .lt
theorem sig_vLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => vLt (v 0) (v 1) := ofn_cV.sig .lt
theorem less_vLt : Less (relSet fun a b : 𝔐.N => vLt a b) x y ↔ vLt x y := mem_relSet
/-- **The notations with their order are a linear order of the model.** -/
theorem nfv_lin : Lin {x : 𝔐.N | NFV x} (relSet fun a b : 𝔐.N => vLt a b) where
  dom := set0 sig_nfv
  graph := relSet_mem sig_vLt
  irr x _ k := by have := less_vLt.mp k; rw [vLt, cV_refl] at this; cases this
  tr x y z _ _ _ p q := less_vLt.mpr ((cV_T3 x y z).2.1 (less_vLt.mp p) (by rw [show cV y z = .lt from less_vLt.mp q]; simp))
  tot x y h k := by
    cases e : cV x y
    · exact .inl (less_vLt.mpr e)
    · exact .inr (.inl (eq_of_cV h k e))
    · exact .inr (.inr (less_vLt.mpr (by rw [vLt, cV_swap, e]; rfl)))
/-- The same for the notations with only the binary function. -/
theorem gam_lin : Lin {x : 𝔐.N | NFV x ∧ Z1 x} (relSet fun a b : 𝔐.N => vLt a b) where
  dom := set0 (P := fun x => NFV x ∧ Z1 x) (sig_nfv.and sig_zo)
  graph := nfv_lin.graph
  irr x h := nfv_lin.irr x h.1
  tr x y z h k l := nfv_lin.tr x y z h.1 k.1 l.1
  tot x y h k := nfv_lin.tot x y h.1 k.1

/-! ### Sources and codes -/

theorem hs_sV (h : NFV x) : HS 0 (sV x) ∧ Go (sV x) := by
  refine strong1 (R := fun x => NFV x → HS 0 (sV x) ∧ Go (sV x)) (by rdd [sig_nfv.ap1, sig_hs.ap2, sig_go.ap1, fn_sV.app1]) (fun x ih h => ?_) x h
  by_cases x0 : x = 0
  · rw [x0, sV_zero]; exact ⟨hs_nil _, go_nil⟩
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, -, s⟩ := (nfv_iff.mp h).resolve_left x0
  have i1 := ih _ (a1_lt x0) h1; have i2 := ih _ (a2_lt x0) h2; have i3 := ih _ (a3_lt x0) h3; have i4 := ih _ (tl_lt x0) h4
  have g {s : 𝔐.N} (h : HS 0 s ∧ Go s) : HP 0 (gE s) := hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, h.1, h.2⟩
  have e := sV_ne x0
  refine ⟨by rw [e]; exact hs_tm.mpr ⟨succ_ne_zero _, by rw [pd_succ]; exact hp_mv.mpr ⟨le_rfl, g i1, g i2, i3.1, i3.2⟩, i4.1⟩, go_iff.mpr (.inr ?_)⟩
  refine ⟨by conv_lhs => rw [e]
             rw [e, op_tm, xp_tm, tl_tm], by rw [e, xp_tm]; exact nf_zero, ?_, by rw [e, tl_tm]; exact i4.2⟩
  have t : tl (sV x) = sV (tl x) := by rw [e, tl_tm]
  rw [t]
  by_cases k : tl x = 0
  · exact .inl (by rw [k, sV_zero])
  · refine .inr ?_
    rw [ST_sV k x0, cE_aV]; exact s.resolve_left k
theorem hp_ph (h : NFV x) : HP 0 (gE (sV x)) := hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, (hs_sV h).1, (hs_sV h).2⟩

/-- **The source of a notation**, and its canonical code. -/
noncomputable def phS (x : 𝔐.N) : 𝔐.N := rea 0 (gE (sV x))
noncomputable def phT (x : 𝔐.N) : 𝔐.N := prt (phS x)
theorem fn_phS : Fn fun v : Fin 1 → 𝔐.N => phS (v 0) := by unfold phS gE; rdd [fn_rea.app2, Fn.mv, fn_sV.app1]
theorem fn_phT : Fn fun v : Fin 1 → 𝔐.N => phT (v 0) := by unfold phT; rdd [fn_prt.app1, fn_phS.app1]
theorem leg_ph (h : NFV x) : Leg (phS x) := (Urd.leg_rea_real _ _).1 (hp_ph h)
/-- **The map keeps the order, in both directions.** -/
theorem sLt_ph (h : NFV x) (k : NFV y) : sLt (phS x) (phS y) ↔ vLt x y := by rw [sLt, phS, phS, rea_eq (hp_ph h), rea_eq (hp_ph k), cE_gE, cC_sV, vLt]
theorem cod_ph (h : NFV x) : Cod (phT x) := Urd.cod_print (leg_ph h)
theorem cLt_ph (h : NFV x) (k : NFV y) : cLt (phT x) (phT y) ↔ vLt x y := (Urd.cLt_print (leg_ph h) (leg_ph k)).trans (sLt_ph h k)

end LogicUnity.CrossRepo.WeakBase

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- **If no sequence of legal sources descends, then no sequence of these notations descends**, in every model of RCA₀. -/
theorem phi_nd_src (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, g, e⟩ := Uni.comp_fun f fn_phS
  exact w ⟨G, g, fun n => by rw [e]; exact leg_ph (l n), fun n => by rw [e, e]; exact (sLt_ph (l _) (l _)).mpr (d n)⟩
/-- **If no sequence of canonical codes descends, then no sequence of these notations descends**, in every model of RCA₀. -/
theorem phi_nd_cod (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, g, e⟩ := Uni.comp_fun f fn_phT
  exact w ⟨G, g, fun n => by rw [e]; exact cod_ph (l n), fun n => by rw [e, e]; exact (cLt_ph (l _) (l _)).mpr (d n)⟩

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.phi_nd_cod
