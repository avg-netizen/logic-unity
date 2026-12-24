import FinCanon

/-!
# WEAK BASE, finite objects: the recursion of the parser (section 3, item 5 of the paper proof), its form and its bounds

The parser calls itself at (m', k', V) with less fuel m' < m, a stage k' ≤ k + 1, and a tape V that is made from pieces of the given tape P by undoing a renaming; the true V depend on values already found.
* `rec_fuel`: a recursion of this form gives a function of the model, if all V are at most P **as numbers**.
* `cons_mono`, `tak_le`, `drp_le`, `map_le`: this is so for initial parts, for final parts, and for lists whose entries do not grow, because the code of a list is monotone in its entries. So the finite set C(U) of the paper proof is not needed: "all codes ≤ U" is enough.
The parser itself is not in this module.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem pair_mono {x y x' y' : 𝔐.N} (h : x ≤ x') (k : y ≤ y') : pair x y ≤ pair x' y' := by
  rcases (add_le_add h k).lt_or_eq with l | l
  · exact (pair_lt l).le
  · have e : x = x' := le_antisymm h (not_lt.mp fun c => (add_lt_add_of_lt_of_le (lt_of_le_of_ne h fun e => c.ne e) k).ne l)
    subst e
    rw [RCA0.cancel _ _ _ l]
theorem cons_mono {x y x' y' : 𝔐.N} (h : x ≤ x') (k : y ≤ y') : cons x y ≤ cons x' y' := add_le_add_left (pair_mono h k) 1

/-- **Recursion with fuel m, a stage k, and an argument P that may be exchanged for any smaller number.** -/
theorem rec_fuel {H : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 4 → 𝔐.N => H (v 0) (v 1) (v 2) (v 3)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧
      ∀ m k P, ∃ s, F m k P = H m k P s ∧ ∀ m' k' V, m' < m → k' ≤ k + 1 → V ≤ P → ent s (pair m' (pair k' V)) = F m' k' V := by
  have hμ : Fn fun v : Fin 1 → 𝔐.N => fst (v 0) := by rdd
  let b (p : 𝔐.N) : 𝔐.N := pair (fst p) (pair (fst (snd p) + 1) (snd (snd p)))
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := fst) (b := b) (h := fun p s => H (fst p) (fst (snd p)) (snd (snd p)) s) hμ (by simp only [b]; rdd) (by rdd [hH.app4])
  refine ⟨fun m k P => F (pair m (pair k P)), by rdd [hF.app1], fun m k P => ⟨low fst b F (pair m (pair k P)), ?_, fun m' k' V l l' l'' => ?_⟩⟩
  · beta_reduce; conv_lhs => rw [e]
    simp only [fst_pair, snd_pair]
  · refine ent_low hμ hF ?_ ?_
    · simp only [b, fst_pair, snd_pair]; exact pair_lt (add_lt_add_of_lt_of_le l (pair_mono l' l''))
    · simp only [fst_pair]; exact l

/-! ### Parts of lists -/

open Classical in
theorem tak_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ l i, A l i = if l = 0 ∨ i = 0 then 0 else cons (hd l) (A (tl l) (pd i)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun l i s => if l = 0 ∨ i = 0 then 0 else cons (hd l) (ent s (pair (tl l) (pd i)))) (by tdd)
  refine ⟨F, hF, fun l i => ?_⟩
  obtain ⟨s, h, val⟩ := e l i
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_of_lt_of_le (tl_lt (not_or.mp h).1) (pd_le i))]
open Classical in
theorem drp_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ l i, A l i = if l = 0 ∨ i = 0 then l else A (tl l) (pd i) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun l i s => if l = 0 ∨ i = 0 then l else ent s (pair (tl l) (pd i))) (by tdd)
  refine ⟨F, hF, fun l i => ?_⟩
  obtain ⟨s, h, val⟩ := e l i
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_of_lt_of_le (tl_lt (not_or.mp h).1) (pd_le i))]
/-- The first i entries of l, and the rest. -/
noncomputable def tak (l i : 𝔐.N) : 𝔐.N := tak_ex.choose l i
noncomputable def drp (l i : 𝔐.N) : 𝔐.N := drp_ex.choose l i
theorem fn_tak : Fn fun v : Fin 2 → 𝔐.N => tak (v 0) (v 1) := tak_ex.choose_spec.1
theorem fn_drp : Fn fun v : Fin 2 → 𝔐.N => drp (v 0) (v 1) := drp_ex.choose_spec.1
section
variable (a l i : 𝔐.N)
@[simp] theorem tak_nil : tak 0 i = 0 := by rw [tak, tak_ex.choose_spec.2, if_pos (.inl rfl)]
@[simp] theorem tak_zero : tak l 0 = 0 := by rw [tak, tak_ex.choose_spec.2, if_pos (.inr rfl)]
@[simp] theorem tak_cons : tak (cons a l) (i + 1) = cons a (tak l i) := by rw [tak, tak_ex.choose_spec.2, if_neg (not_or.mpr ⟨cons_ne _ _, succ_ne_zero _⟩), hd_cons, tl_cons, pd_succ]; rfl
@[simp] theorem drp_nil : drp 0 i = 0 := by rw [drp, drp_ex.choose_spec.2, if_pos (.inl rfl)]
@[simp] theorem drp_zero : drp l 0 = l := by rw [drp, drp_ex.choose_spec.2, if_pos (.inr rfl)]
@[simp] theorem drp_cons : drp (cons a l) (i + 1) = drp l i := by rw [drp, drp_ex.choose_spec.2, if_neg (not_or.mpr ⟨cons_ne _ _, succ_ne_zero _⟩), tl_cons, pd_succ]; rfl
end

theorem cons_hd_tl_le {l : 𝔐.N} (h : l ≠ 0) : cons (hd l) (tl l) ≤ l := by
  obtain ⟨y, rfl⟩ := (zero_or_succ l).resolve_left h
  rw [cons, hd, tl, pd_succ]
  by_cases k : ∃ a b, y = pair a b
  · obtain ⟨a, b, rfl⟩ := k; rw [fst_pair, snd_pair]
  · rw [fst_none k, snd_none k]
    refine add_le_add_left ?_ 1
    have : pair (0 : 𝔐.N) 0 = 0 := by simp [pair]
    rw [this]; exact _root_.zero_le

theorem tak_le (l i : 𝔐.N) : tak l i ≤ l := by
  refine strong2 (R := fun l i => tak l i ≤ l) (by rdd [fn_tak.app2]) (fun l ih i => ?_) l i
  rw [show tak l i = _ from tak_ex.choose_spec.2 l i]
  split_ifs with h
  · exact _root_.zero_le
  · have l0 := (not_or.mp h).1
    exact (cons_mono le_rfl (ih _ (tl_lt l0) _)).trans (cons_hd_tl_le l0)
theorem drp_le (l i : 𝔐.N) : drp l i ≤ l := by
  refine strong2 (R := fun l i => drp l i ≤ l) (by rdd [fn_drp.app2]) (fun l ih i => ?_) l i
  rw [show drp l i = _ from drp_ex.choose_spec.2 l i]
  split_ifs with h
  · exact le_rfl
  · exact (ih _ (tl_lt (not_or.mp h).1) _).trans (tl_le _)
/-- A list whose entries are changed into numbers that are not larger has a code that is not larger. -/
theorem map_le {f A : 𝔐.N → 𝔐.N → 𝔐.N} (hA : Fn fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) (z : ∀ p, A p 0 = 0) (c : ∀ p w, w ≠ 0 → A p w = cons (f p (hd w)) (A p (tl w))) (le : ∀ p a, f p a ≤ a) (p w : 𝔐.N) :
    A p w ≤ w := by
  refine strong1 (R := fun w => A p w ≤ w) (by rdd [hA.app2]) (fun w ih => ?_) w
  by_cases h : w = 0
  · rw [h, z]
  · rw [c p w h]
    exact (cons_mono (le _ _) (ih _ (tl_lt h))).trans (cons_hd_tl_le h)

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.rec_fuel
#print axioms LogicUnity.CrossRepo.WeakBase.map_le
