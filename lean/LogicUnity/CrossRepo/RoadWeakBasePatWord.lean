import LogicUnity.CrossRepo.RoadWeakBasePatMap
import LogicUnity.CrossRepo.RoadWeakBaseSklWord

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 3: the words, in every model of RCA₀

The same words as in part 1, as codes: `W t` is the list of the letters (n, b, b′) of the term t, `Sits u d w`: the word of u stands in w from place d on. `W_top`: a block that begins in the word of a term ends in it.
**`emb_of_cov`**: in each model of RCA₀, if a code of a finite sequence h is a covering of `W s` into `W t`, then s is embedded in t (terms over c, g, h, f).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.PatM
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Ktc

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Linear arithmetic in the models -/

theorem ltE (a b : 𝔐.N) : (a < b) = (a + 1 ≤ b) := propext (succ_le a b).symm
theorem neE (a b : 𝔐.N) : (¬ a = b) = (a + 1 ≤ b ∨ b + 1 ≤ a) := propext (by rw [succ_le, succ_le]; exact ne_iff_lt_or_gt)
theorem nlE (a b : 𝔐.N) : (¬ a < b) = (b ≤ a) := propext not_lt
theorem nleE (a b : 𝔐.N) : (¬ a ≤ b) = (b + 1 ≤ a) := propext (by rw [succ_le]; exact not_le)
set_option hygiene false in
/-- Linear arithmetic from the named hypotheses. -/
macro "om" xs:(ppSpace colGt ident)* : tactic => `(tactic| (have z00 : (0 : 𝔐.N) < 1 := Ktc.zero_lt_one'; clear * - z00 $xs*; (try simp only [nlE, nleE, ltE, ne_eq, neE] at *); have z01 : (0 : 𝔐.N) < 1 := Ktc.zero_lt_one'; grind))

/-! ### Letters and words -/

def tr (a b c : 𝔐.N) : 𝔐.N := pair a (pair b c)
/-- The three numbers of the letter at place i. -/
noncomputable def An (w i : 𝔐.N) : 𝔐.N := fst (nth w i)
noncomputable def Bn (w i : 𝔐.N) : 𝔐.N := fst (snd (nth w i))
noncomputable def Cn (w i : 𝔐.N) : 𝔐.N := snd (snd (nth w i))
theorem abc {w i a b c : 𝔐.N} (h : nth w i = tr a b c) : An w i = a ∧ Bn w i = b ∧ Cn w i = c := by simp [An, Bn, Cn, h, tr]
/-- i ≤₁ j and i ≤₂ j. -/
def R1 (w i j : 𝔐.N) : Prop := i ≤ j ∧ j < i + An w i
def R2 (w i j : 𝔐.N) : Prop := j = i ∨ (¬ Bn w i = 0 ∧ j = i + Bn w i) ∨ (¬ Cn w i = 0 ∧ j = i + Cn w i)

noncomputable def wH (p q : 𝔐.N) : 𝔐.N := cons (tr (leng p + leng q + 1 + 1) (leng p + 1) 0) (app p (cons (tr (leng q + 1) 0 0) q))
noncomputable def wF (p q s : 𝔐.N) : 𝔐.N := cons (tr (leng p + leng q + leng s + 1 + 1 + 1) (leng p + 1) (leng p + leng q + 1 + 1)) (app p (cons (tr 1 0 0) (app q (cons (tr 1 0 0) s))))
noncomputable def wG (s : 𝔐.N) : 𝔐.N := cons (tr (leng s + 1 + 1 + 1) 1 (leng s + 1 + 1)) (cons (tr (leng s + 1) 0 0) (app s (cons (tr 1 0 0) 0)))
def wC : 𝔐.N := cons (tr 1 0 0) 0

open Classical in
theorem W_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node 0 (t1 t) (t2 t) (t3 t) then wH (F (t1 t)) (F (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then wF (F (t1 t)) (F (t2 t)) (F (t3 t)) else if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then wG (F (t3 t)) else wC := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node 0 (t1 t) (t2 t) (t3 t) then wH (ent s (t1 t)) (ent s (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then wF (ent s (t1 t)) (ent s (t2 t)) (ent s (t3 t)) else if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then wG (ent s (t3 t)) else wC)
    (by unfold wH wF wG wC tr; tdd [fn_app.app2, fn_leng.app1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with a b c
  · have h0 : t ≠ 0 := by rw [a]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)]
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t3_lt h0)]
  · rfl
/-- **The word of a term.** -/
noncomputable def W (t : 𝔐.N) : 𝔐.N := W_ex.choose t
theorem fn_W : Fn fun v : Fin 1 → 𝔐.N => W (v 0) := W_ex.choose_spec.1
noncomputable def sz (t : 𝔐.N) : 𝔐.N := leng (W t)
theorem fn_sz : Fn fun v : Fin 1 → 𝔐.N => sz (v 0) := fn_leng.app1 fn_W

section
variable (x y z : 𝔐.N)
theorem W_cc : W (cc : 𝔐.N) = wC := by
  have n {j a b c : 𝔐.N} : ¬ (cc : 𝔐.N) = node j a b c := atom_ne_node _ _ _ _ _
  rw [W, W_ex.choose_spec.2, if_neg n, if_neg n, if_neg n]
theorem W_hh : W (hh x y) = wH (W x) (W y) := by rw [hh, W, W_ex.choose_spec.2, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem W_ff : W (ff x y z) = wF (W x) (W y) (W z) := by
  rw [ff, W, W_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg fun h => two_ne.1 (node_inj.mp h).1, if_pos rfl]; rfl
theorem W_gg : W (gg x) = wG (W x) := by
  rw [gg, W, W_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg fun h => succ_ne_zero _ (node_inj.mp h).1, if_neg fun h => lab_ne.2.2.2.2.2 (node_inj.mp h).1.symm, if_pos rfl]; rfl
theorem sz_cc : sz (cc : 𝔐.N) = 1 := by rw [sz, W_cc, wC, leng_cons, leng_nil, _root_.zero_add]
theorem sz_hh : sz (hh x y) = sz x + sz y + 1 + 1 := by simp only [sz, W_hh, wH, leng_cons, Skl.leng_app]; ac_rfl
theorem sz_ff : sz (ff x y z) = sz x + sz y + sz z + 1 + 1 + 1 := by simp only [sz, W_ff, wF, leng_cons, Skl.leng_app]; ac_rfl
theorem sz_gg : sz (gg x) = sz x + 1 + 1 + 1 := by simp only [sz, W_gg, wG, leng_cons, leng_nil, Skl.leng_app, _root_.zero_add]
end

/-! ### A word inside a word -/

/-- The word z stands in w from place d on. -/
def At (z d w : 𝔐.N) : Prop := ∀ k, k < leng z → nth w (d + k) = nth z k
theorem at_cons {a z d w : 𝔐.N} : At (cons a z) d w ↔ nth w d = a ∧ At z (d + 1) w := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by rw [leng_cons]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _)); rwa [_root_.add_zero, nth_zero] at this, fun k l => ?_⟩
    have := h (k + 1) (by rw [leng_cons]; exact add_lt_add_left l 1)
    rw [nth_succ] at this; rw [← this]; congr 1; ac_rfl
  · rintro ⟨h, k⟩ i l
    rcases RCA0.zero_or_succ i with rfl | ⟨j, rfl⟩
    · rw [_root_.add_zero, nth_zero, h]
    · rw [leng_cons] at l
      rw [nth_succ, ← k j (lt_of_add_lt_add_right l)]; congr 1; ac_rfl
theorem at_app {y z d w : 𝔐.N} : At (app y z) d w ↔ At y d w ∧ At z (d + leng y) w := by
  constructor
  · intro h
    refine ⟨fun k l => ?_, fun k l => ?_⟩
    · rw [h k (by rw [Skl.leng_app]; exact l.trans_le le_self_add), Skl.nth_app1 l]
    · rw [add_assoc, h _ (by rw [Skl.leng_app]; exact add_lt_add_right l _), Skl.nth_app2]
  · rintro ⟨h, k⟩ i l
    rcases lt_or_ge i (leng y) with c | c
    · rw [Skl.nth_app1 c, h i c]
    · obtain ⟨j, rfl⟩ := exists_add_of_le c
      rw [Skl.leng_app] at l
      rw [Skl.nth_app2, ← add_assoc, k j (lt_of_add_lt_add_left l)]
theorem sig_at : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => At (v 0) (v 1) (v 2) := by unfold At; rdd [fn_leng.app1, fn_nth.app2]
/-- The word of the term u stands in w from place d on. -/
def Sits (u d w : 𝔐.N) : Prop := At (W u) d w
theorem sig_sits : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Sits (v 0) (v 1) (v 2) := sig_at.ap3 (fn_W.app1 (.var 0)) (.var 1) (.var 2)
theorem sits_self (u : 𝔐.N) : Sits u 0 (W u) := fun k _ => by rw [_root_.zero_add]

section
variable {x y z d w : 𝔐.N}
theorem sits_cc (h : Sits cc d w) : nth w d = tr 1 0 0 := by unfold Sits at h; rw [W_cc, wC, at_cons] at h; exact h.1
theorem sits_hh (h : Sits (hh x y) d w) : nth w d = tr (sz x + sz y + 1 + 1) (sz x + 1) 0 ∧ Sits x (d + 1) w ∧ nth w (d + (sz x + 1)) = tr (sz y + 1) 0 0 ∧ Sits y (d + (sz x + 1 + 1)) w := by
  unfold Sits at h; rw [W_hh, wH, at_cons, at_app, at_cons] at h
  obtain ⟨a, b, c, e⟩ := h
  exact ⟨a, b, by rw [show d + (sz x + 1) = d + 1 + leng (W x) by unfold sz; ac_rfl]; exact c, by rw [show d + (sz x + 1 + 1) = d + 1 + leng (W x) + 1 by unfold sz; ac_rfl]; exact e⟩
theorem sits_gg (h : Sits (gg x) d w) : nth w d = tr (sz x + 1 + 1 + 1) 1 (sz x + 1 + 1) ∧ nth w (d + 1) = tr (sz x + 1) 0 0 ∧ Sits x (d + (1 + 1)) w ∧ nth w (d + (sz x + 1 + 1)) = tr 1 0 0 := by
  unfold Sits at h; rw [W_gg, wG, at_cons, at_cons, at_app, at_cons] at h
  obtain ⟨a, b, c, e, -⟩ := h
  exact ⟨a, b, by rw [← add_assoc]; exact c, by rw [show d + (sz x + 1 + 1) = d + 1 + 1 + leng (W x) by unfold sz; ac_rfl]; exact e⟩
theorem sits_ff (h : Sits (ff x y z) d w) : nth w d = tr (sz x + sz y + sz z + 1 + 1 + 1) (sz x + 1) (sz x + sz y + 1 + 1) ∧ Sits x (d + 1) w ∧ nth w (d + (sz x + 1)) = tr 1 0 0 ∧ Sits y (d + (sz x + 1 + 1)) w ∧
    nth w (d + (sz x + sz y + 1 + 1)) = tr 1 0 0 ∧ Sits z (d + (sz x + sz y + 1 + 1 + 1)) w := by
  unfold Sits at h; rw [W_ff, wF, at_cons, at_app, at_cons, at_app, at_cons] at h
  obtain ⟨a, b, c, e, f, g⟩ := h
  exact ⟨a, b, by rw [show d + (sz x + 1) = d + 1 + leng (W x) by unfold sz; ac_rfl]; exact c, by rw [show d + (sz x + 1 + 1) = d + 1 + leng (W x) + 1 by unfold sz; ac_rfl]; exact e, by rw [show d + (sz x + sz y + 1 + 1) = d + 1 + leng (W x) + 1 + leng (W y) by unfold sz; ac_rfl]; exact f,
    by rw [show d + (sz x + sz y + 1 + 1 + 1) = d + 1 + leng (W x) + 1 + leng (W y) + 1 by unfold sz; ac_rfl]; exact g⟩
end
end LogicUnity.CrossRepo.WeakBase.PatM
