import LogicUnity.CrossRepo.RoadWeakBaseCovUpStep
import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap

/-!
# WEAK BASE, the well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 1: names, elements, quotients

After `nt-order/PROOF.md`, section 3. In every model of RCA₀, all by recursion on codes.
* `nd i x y`: a node with the symbol i. **Elements** are such trees; `Le x y` is one order for all of them: x is embedded in y, where one may go down only into the second part of a node 2, and into both parts of the nodes 3 and 4.
* **Names.** A set is a list of parts, its sum; an element of a list b::X is `nd 0 x 0` with x in b, or `nd 1 x 0` with x in X. Parts: 0 (empty), `pU` (one element, 0), `pP X Y` (pairs `nd 0 x y`), `pW X` (words: 0, `nd 2 letter rest`), `pT A C` (the trees T(A,C): constants `nd 0 c 0`, `nd 2 a y`, `nd 3 y z`), `pL` (the labels: 0, `nd 3 y z`, `nd 4 y z`). `Ip x b`, `Il x X`: x is an element of a part, of a list.
* **Quotients.** `q1 t b`, `q2 t b`: the two parts that take the place of the part b, for t in b; `Qt t X`: the list X/t.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Rk
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k m n p q r s t u v w x y z a b c d x' y' A C X Y T T' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Cup (sc sc_inj)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Nodes -/

/-- A node with the symbol i. -/
def nd (i : ℕ) (x y : 𝔐.N) : 𝔐.N := node (sc i) x y 0
@[simp] theorem lb_nd (i : ℕ) (x y : 𝔐.N) : lb (nd i x y) = sc i := lb_node _ _ _ _
@[simp] theorem t1_nd (i : ℕ) (x y : 𝔐.N) : t1 (nd i x y) = x := t1_node _ _ _ _
@[simp] theorem t2_nd (i : ℕ) (x y : 𝔐.N) : t2 (nd i x y) = y := t2_node _ _ _ _
@[simp] theorem nd_ne (i : ℕ) (x y : 𝔐.N) : nd i x y ≠ 0 := node_ne _ _ _ _
@[simp] theorem ne_nd (i : ℕ) (x y : 𝔐.N) : 0 ≠ nd i x y := (nd_ne i x y).symm
@[simp] theorem nd_inj {i j : ℕ} : nd i x y = nd j x' y' ↔ i = j ∧ x = x' ∧ y = y' := by simp [nd, node_inj, sc_inj]
theorem lt_nd1 (i : ℕ) (x y : 𝔐.N) : x < nd i x y := by have := t1_lt (nd_ne i x y); rwa [t1_nd] at this
theorem lt_nd2 (i : ℕ) (x y : 𝔐.N) : y < nd i x y := by have := t2_lt (nd_ne i x y); rwa [t2_nd] at this
theorem fn_nd (i : ℕ) : Fn fun v : Fin 2 → 𝔐.N => nd i (v 0) (v 1) := by unfold nd; generalize (sc i : 𝔐.N) = c; tdd
theorem sig_lbe (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => lb (v 0) = sc i := by generalize (sc i : 𝔐.N) = c; tdd
theorem t1_le (x : 𝔐.N) : t1 x ≤ x := (hd_le _).trans (tl_le _)
theorem t2_le (x : 𝔐.N) : t2 x ≤ x := (hd_le _).trans ((tl_le _).trans (tl_le _))
@[simp] theorem lb_zero : lb (0 : 𝔐.N) = sc 0 := by
  have a : lb (0 : 𝔐.N) ≤ 0 := by
    have h : hd (0 : 𝔐.N) ≤ 0 := hd_le _
    rw [lb, le_antisymm h _root_.zero_le, pd_zero]
  exact le_antisymm a _root_.zero_le
/-- t is a node with the symbol i. -/
def Is (i : ℕ) (t : 𝔐.N) : Prop := t = nd i (t1 t) (t2 t)
theorem sig_is (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Is i (v 0) := by unfold Is; tdd [(fn_nd i).app2]
@[simp] theorem is_nd {i j : ℕ} : Is i (nd j x y) ↔ j = i := by simp [Is]
@[simp] theorem not_is_zero (i : ℕ) : ¬ Is i (0 : 𝔐.N) := fun h => ne_nd _ _ _ h

/-! ### The order of the elements -/

theorem le_ex : ∃ L : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    ∀ x y, L x y ↔ (x = 0 ∧ y = 0) ∨ y ≠ 0 ∧ ((lb y = sc 3 ∨ lb y = sc 4) ∧ L x (t1 y) ∨ (lb y = sc 2 ∨ lb y = sc 3 ∨ lb y = sc 4) ∧ L x (t2 y) ∨ x ≠ 0 ∧ lb x = lb y ∧ L (t1 x) (t1 y) ∧ L (t2 x) (t2 y)) := by
  classical
  let l (s x y : 𝔐.N) : Prop := ent s (pair x y) = 1
  let A (x y s : 𝔐.N) : Prop := (x = 0 ∧ y = 0) ∨ ¬ y = 0 ∧ ((lb y = sc 3 ∨ lb y = sc 4) ∧ l s x (t1 y) ∨ (lb y = sc 2 ∨ lb y = sc 3 ∨ lb y = sc 4) ∧ l s x (t2 y) ∨ ¬ x = 0 ∧ lb x = lb y ∧ l s (t1 x) (t1 y) ∧ l s (t2 x) (t2 y))
  have sA : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2) := by simp only [A, l]; tdd [(sig_lbe 2).ap1, (sig_lbe 3).ap1, (sig_lbe 4).ap1]
  obtain ⟨G, hG, eq⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y s => if A x y s then 1 else 0) (.ite sA (.const _) (.const _))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun x y => G x y = 1, by rdd [hG.app2], fun x y => ?_⟩
  obtain ⟨s, h, val⟩ := eq x y
  beta_reduce
  rw [h, key]
  refine or_congr_right (and_congr_right fun y0 => ?_)
  refine or_congr ?_ (or_congr ?_ (and_congr_right fun x0 => ?_)) <;>
    simp only [l, val _ _ (add_lt_add_right (t1_lt y0) x), val _ _ (add_lt_add_right (t2_lt y0) x)]
  rw [val _ _ (add_lt_add (t1_lt x0) (t1_lt y0)), val _ _ (add_lt_add (t2_lt x0) (t2_lt y0))]
/-- **x ≤ y, for elements.** -/
def Le (x y : 𝔐.N) : Prop := le_ex.choose x y
theorem sig_le : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Le (v 0) (v 1) := le_ex.choose_spec.1
theorem le_def : Le x y ↔ (x = 0 ∧ y = 0) ∨ y ≠ 0 ∧ ((lb y = sc 3 ∨ lb y = sc 4) ∧ Le x (t1 y) ∨ (lb y = sc 2 ∨ lb y = sc 3 ∨ lb y = sc 4) ∧ Le x (t2 y) ∨ x ≠ 0 ∧ lb x = lb y ∧ Le (t1 x) (t1 y) ∧ Le (t2 x) (t2 y)) := le_ex.choose_spec.2 x y
@[simp] theorem le_nil : Le x 0 ↔ x = 0 := by rw [le_def]; simp
theorem le_nd {j : ℕ} : Le x (nd j y z) ↔ (j = 3 ∨ j = 4) ∧ Le x y ∨ (j = 2 ∨ j = 3 ∨ j = 4) ∧ Le x z ∨ ∃ x1 x2, x ≠ 0 ∧ lb x = sc j ∧ x1 = t1 x ∧ x2 = t2 x ∧ Le x1 y ∧ Le x2 z := by
  rw [le_def]; simp [sc_inj]
section
variable {i : ℕ}
@[simp] theorem le_00 : Le (nd i x x') (nd 0 y y') ↔ i = 0 ∧ Le x y ∧ Le x' y' := by rw [le_nd]; simp [sc_inj]
@[simp] theorem le_11 : Le (nd i x x') (nd 1 y y') ↔ i = 1 ∧ Le x y ∧ Le x' y' := by rw [le_nd]; simp [sc_inj]
@[simp] theorem le_n2 : Le (nd i x x') (nd 2 y y') ↔ Le (nd i x x') y' ∨ i = 2 ∧ Le x y ∧ Le x' y' := by rw [le_nd]; simp [sc_inj]
@[simp] theorem le_n3 : Le (nd i x x') (nd 3 y y') ↔ Le (nd i x x') y ∨ Le (nd i x x') y' ∨ i = 3 ∧ Le x y ∧ Le x' y' := by rw [le_nd]; simp [sc_inj]
@[simp] theorem le_n4 : Le (nd i x x') (nd 4 y y') ↔ Le (nd i x x') y ∨ Le (nd i x x') y' ∨ i = 4 ∧ Le x y ∧ Le x' y' := by rw [le_nd]; simp [sc_inj]
@[simp] theorem le_z0 : ¬ Le 0 (nd 0 y y') := by rw [le_nd]; simp
@[simp] theorem le_z1 : ¬ Le 0 (nd 1 y y') := by rw [le_nd]; simp
@[simp] theorem le_z2 : Le 0 (nd 2 y y') ↔ Le 0 y' := by rw [le_nd]; simp
@[simp] theorem le_z3 : Le 0 (nd 3 y y') ↔ Le 0 y ∨ Le 0 y' := by rw [le_nd]; simp
@[simp] theorem le_z4 : Le 0 (nd 4 y y') ↔ Le 0 y ∨ Le 0 y' := by rw [le_nd]; simp
end

/-! ### Names and their elements -/

def pU : 𝔐.N := nd 1 0 0
def pP (X Y : 𝔐.N) : 𝔐.N := nd 2 X Y
def pW (X : 𝔐.N) : 𝔐.N := nd 3 X 0
def pT (A C : 𝔐.N) : 𝔐.N := nd 4 A C
def pL : 𝔐.N := nd 5 0 0
/-- The list with the one part `pU`, and its element. -/
def oL : 𝔐.N := cons pU 0
def o0 : 𝔐.N := nd 0 0 0
/-- A list as one part: its pairs with the one element of `oL`. -/
def bx (X : 𝔐.N) : 𝔐.N := pP X oL

theorem el_ex : ∃ P Q : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) ∧ Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) ∧
    (∀ x b, P x b ↔ (b = pU ∧ x = 0 ∨ Is 2 b ∧ Is 0 x ∧ Q (t1 x) (t1 b) ∧ Q (t2 x) (t2 b) ∨ b = pW (t1 b) ∧ (x = 0 ∨ Is 2 x ∧ Q (t1 x) (t1 b) ∧ P (t2 x) b) ∨
      Is 4 b ∧ (x = nd 0 (t1 x) 0 ∧ Q (t1 x) (t2 b) ∨ Is 2 x ∧ Q (t1 x) (t1 b) ∧ P (t2 x) b ∨ Is 3 x ∧ P (t1 x) b ∧ P (t2 x) b) ∨ b = pL ∧ (x = 0 ∨ (Is 3 x ∨ Is 4 x) ∧ P (t1 x) b ∧ P (t2 x) b))) ∧
    ∀ x X, Q x X ↔ X = cons (hd X) (tl X) ∧ (x = nd 0 (t1 x) 0 ∧ P (t1 x) (hd X) ∨ x = nd 1 (t1 x) 0 ∧ Q (t1 x) (tl X)) := by
  classical
  let p (s x b : 𝔐.N) : Prop := fst (ent s (pair x b)) = 1
  let q (s x b : 𝔐.N) : Prop := snd (ent s (pair x b)) = 1
  let A (x b s : 𝔐.N) : Prop := (b = pU ∧ x = 0 ∨ Is 2 b ∧ Is 0 x ∧ q s (t1 x) (t1 b) ∧ q s (t2 x) (t2 b) ∨ b = pW (t1 b) ∧ (x = 0 ∨ Is 2 x ∧ q s (t1 x) (t1 b) ∧ p s (t2 x) b) ∨
      Is 4 b ∧ (x = nd 0 (t1 x) 0 ∧ q s (t1 x) (t2 b) ∨ Is 2 x ∧ q s (t1 x) (t1 b) ∧ p s (t2 x) b ∨ Is 3 x ∧ p s (t1 x) b ∧ p s (t2 x) b) ∨ b = pL ∧ (x = 0 ∨ (Is 3 x ∨ Is 4 x) ∧ p s (t1 x) b ∧ p s (t2 x) b))
  let B (x X s : 𝔐.N) : Prop := X = cons (hd X) (tl X) ∧ (x = nd 0 (t1 x) 0 ∧ p s (t1 x) (hd X) ∨ x = nd 1 (t1 x) 0 ∧ q s (t1 x) (tl X))
  have e1 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = pU := by generalize (pU : 𝔐.N) = c; tdd
  have e3 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = pW (t1 (v 0)) := by unfold pW; tdd [(fn_nd 3).app2]
  have e5 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = pL := by generalize (pL : 𝔐.N) = c; tdd
  have sA : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2) := by
    simp only [A, p, q]; tdd [e1.ap1, e3.ap1, e5.ap1, (sig_is 0).ap1, (sig_is 2).ap1, (sig_is 3).ap1, (sig_is 4).ap1, (fn_nd 0).app2]
  have sB : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => B (v 0) (v 1) (v 2) := by simp only [B, p, q]; tdd [(fn_nd 0).app2, (fn_nd 1).app2]
  obtain ⟨G, hG, eq⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y s => pair (if A x y s then 1 else 0) (if B x y s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  have n0 {i : ℕ} {x : 𝔐.N} (h : Is i x) : x ≠ 0 := fun e => not_is_zero i (e ▸ h)
  have n1 {i : ℕ} {x y : 𝔐.N} (h : x = nd i y 0) : x ≠ 0 := fun e => ne_nd _ _ _ (e.symm.trans h)
  refine ⟨fun x y => fst (G x y) = 1, fun x y => snd (G x y) = 1, by rdd [hG.app2], by rdd [hG.app2], fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨s, h, val⟩ := eq x y
    beta_reduce
    rw [h, fst_pair, key]
    by_cases y0 : y = 0
    · simp [A, y0, pU, pW, pL]
    simp only [A]
    have v1 (x0 : x ≠ 0) := val _ _ (add_lt_add_of_lt_of_le (t1_lt x0) (le_refl y))
    have v2 (x0 : x ≠ 0) := val _ _ (add_lt_add_of_lt_of_le (t2_lt x0) (le_refl y))
    have w1 := val _ _ (add_lt_add_of_le_of_lt (t1_le x) (t1_lt y0))
    have w2 := val _ _ (add_lt_add_of_le_of_lt (t2_le x) (t2_lt y0))
    have w3 := val _ _ (add_lt_add_of_le_of_lt (t1_le x) (t2_lt y0))
    simp only [p, q, w1, w2, w3]
    refine or_congr_right (or_congr_right (or_congr (and_congr_right fun _ => or_congr_right (and_congr_right fun h => ?_)) (or_congr (and_congr_right fun _ => or_congr_right (or_congr (and_congr_right fun h => ?_) (and_congr_right fun h => ?_)))
      (and_congr_right fun _ => or_congr_right (and_congr_right fun h => ?_)))))
    · rw [v2 (n0 h)]
    · rw [v2 (n0 h)]
    · rw [v1 (n0 h), v2 (n0 h)]
    · have := h.elim n0 n0
      rw [v1 this, v2 this]
  · obtain ⟨s, h, val⟩ := eq x y
    beta_reduce
    rw [h, snd_pair, key]
    refine and_congr_right fun e => ?_
    have y0 : y ≠ 0 := fun h => cons_ne _ _ (e.symm.trans h)
    simp only [p, q, val _ _ (add_lt_add_of_le_of_lt (t1_le x) (hd_lt y0)), val _ _ (add_lt_add_of_le_of_lt (t1_le x) (tl_lt y0))]
/-- **x is an element of the part b.** -/
def Ip (x b : 𝔐.N) : Prop := el_ex.choose x b
/-- **x is an element of the list X.** -/
def Il (x X : 𝔐.N) : Prop := el_ex.choose_spec.choose x X
theorem sig_ip : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Ip (v 0) (v 1) := el_ex.choose_spec.choose_spec.1
theorem sig_il : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Il (v 0) (v 1) := el_ex.choose_spec.choose_spec.2.1
theorem ip_def : Ip x b ↔ (b = pU ∧ x = 0 ∨ Is 2 b ∧ Is 0 x ∧ Il (t1 x) (t1 b) ∧ Il (t2 x) (t2 b) ∨ b = pW (t1 b) ∧ (x = 0 ∨ Is 2 x ∧ Il (t1 x) (t1 b) ∧ Ip (t2 x) b) ∨
      Is 4 b ∧ (x = nd 0 (t1 x) 0 ∧ Il (t1 x) (t2 b) ∨ Is 2 x ∧ Il (t1 x) (t1 b) ∧ Ip (t2 x) b ∨ Is 3 x ∧ Ip (t1 x) b ∧ Ip (t2 x) b) ∨ b = pL ∧ (x = 0 ∨ (Is 3 x ∨ Is 4 x) ∧ Ip (t1 x) b ∧ Ip (t2 x) b)) :=
  el_ex.choose_spec.choose_spec.2.2.1 x b
theorem il_def : Il x X ↔ X = cons (hd X) (tl X) ∧ (x = nd 0 (t1 x) 0 ∧ Ip (t1 x) (hd X) ∨ x = nd 1 (t1 x) 0 ∧ Il (t1 x) (tl X)) := el_ex.choose_spec.choose_spec.2.2.2 x X
@[simp] theorem not_ip : ¬ Ip x 0 := by rw [ip_def]; simp [pU, pW, pL]
@[simp] theorem not_il : ¬ Il x 0 := fun h => cons_ne _ _ (il_def.mp h).1.symm
section
variable {i : ℕ}
@[simp] theorem il_0 : Il (nd 0 x 0) (cons b X) ↔ Ip x b := by rw [il_def]; simp
@[simp] theorem il_1 : Il (nd 1 x 0) (cons b X) ↔ Il x X := by rw [il_def]; simp
end
theorem il_cases (h : Il x X) : ∃ b Y, X = cons b Y ∧ ((∃ u, x = nd 0 u 0 ∧ Ip u b) ∨ ∃ u, x = nd 1 u 0 ∧ Il u Y) := by
  obtain ⟨X0, h⟩ := il_def.mp h
  refine ⟨hd X, tl X, X0, h.imp (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩
section
variable {i : ℕ}
@[simp] theorem ip_U : Ip x pU ↔ x = 0 := by rw [ip_def]; simp [pU, pW, pL]
theorem ip_P : Ip x (pP X Y) ↔ ∃ u w, x = nd 0 u w ∧ Il u X ∧ Il w Y := by
  rw [ip_def]; simp only [pU, pW, pL, pP, is_nd, t1_nd, t2_nd]; simp
  exact ⟨fun h => ⟨_, _, h⟩, fun ⟨u, w, h, a⟩ => by rw [h]; simpa using a⟩
theorem ip_W : Ip x (pW X) ↔ x = 0 ∨ ∃ u w, x = nd 2 u w ∧ Il u X ∧ Ip w (pW X) := by
  rw [ip_def]; simp only [pU, pW, pL, is_nd, t1_nd, t2_nd]; simp
  exact or_congr_right ⟨fun h => ⟨_, _, h⟩, fun ⟨u, w, h, a⟩ => by rw [h]; simpa using a⟩
theorem ip_T : Ip x (pT A C) ↔ (∃ u, x = nd 0 u 0 ∧ Il u C) ∨ (∃ u w, x = nd 2 u w ∧ Il u A ∧ Ip w (pT A C)) ∨ ∃ u w, x = nd 3 u w ∧ Ip u (pT A C) ∧ Ip w (pT A C) := by
  rw [ip_def]; simp only [pU, pW, pL, pT, is_nd, t1_nd, t2_nd]; simp
  exact or_congr ⟨fun h => ⟨_, h⟩, fun ⟨u, h, a⟩ => by rw [h]; simpa using a⟩ (or_congr ⟨fun h => ⟨_, _, h⟩, fun ⟨u, w, h, a⟩ => by rw [h]; simpa using a⟩ ⟨fun h => ⟨_, _, h⟩, fun ⟨u, w, h, a⟩ => by rw [h]; simpa using a⟩)
theorem ip_L : Ip x pL ↔ x = 0 ∨ (∃ u w, x = nd 3 u w ∧ Ip u pL ∧ Ip w pL) ∨ ∃ u w, x = nd 4 u w ∧ Ip u pL ∧ Ip w pL := by
  rw [ip_def]; simp only [pU, pW, pL, is_nd]; simp
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨h | h, a⟩
    exacts [.inl ⟨_, _, h, a⟩, .inr ⟨_, _, h, a⟩]
  · rintro (⟨u, w, h, a⟩ | ⟨u, w, h, a⟩) <;> rw [h] <;> simpa using a
/-- A part with an element has one of five forms. -/
theorem ip_form (h : Ip x b) : b = pU ∧ x = 0 ∨ (∃ X Y, b = pP X Y) ∨ (∃ X, b = pW X) ∨ (∃ A C, b = pT A C) ∨ b = pL := by
  rcases ip_def.mp h with h | h | h | h | h
  exacts [.inl h, .inr (.inl ⟨_, _, h.1⟩), .inr (.inr (.inl ⟨_, h.1⟩)), .inr (.inr (.inr (.inl ⟨_, _, h.1⟩))), .inr (.inr (.inr (.inr h.1)))]
end

end LogicUnity.CrossRepo.WeakBase.Gup.Rk
