import LogicUnity.CrossRepo.RoadWeakBaseFinTapSize
import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabSys

/-!
# WEAK BASE, the finite form for M_Γ: heights of the names

For `finite-tapes-exact`. In every model of RCA₀. The names are those of `RoadWeakBaseGamUpBoxDef` and `RoadWeakBaseGamUpLabSys`. A height bounds the logarithm of a size, and it does not grow when a piece is copied.
* `hn x`: the height of an element of a set of labels, by t1 and t2.
* `hc X`: the height of a set of labels (a list of parts), by hd and tl.
* `er L`: the heights of the removed elements in L, added, each plus 1. **`ml L`** = hc (Ty L) + er L. The earlier sets, which are stored in L, are not counted.
* **`hw hm W`**: the height of a name W with boxes, if a set of labels L counts as m L.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap.Hts
open RCA0
open LogicUnity.CrossRepo.WeakBase.Gup.Rk (nd Ty fn_Ty)
open LogicUnity.CrossRepo.WeakBase.Cup (sc)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c n x y z t L X Y W R : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem fn_max {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N} (h : Fn f) (l : Fn g) : Fn fun v => max (f v) (g v) := by
  classical
  have : Fn fun v => if f v ≤ g v then g v else f v := by rdd [h, l]
  simpa only [max_def] using this

/-! ### Elements -/

open Classical in
theorem hn_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else max (F (t1 x)) (F (t2 x)) + 1 := by
  have m : Fn fun v : Fin 2 → 𝔐.N => max (ent (v 1) (t1 (v 0))) (ent (v 1) (t2 (v 0))) := fn_max (by tdd) (by tdd)
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else max (ent s (t1 x)) (ent s (t2 x)) + 1) (by tdd [m])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with x0
  · rfl
  · rw [val _ (t1_lt x0), val _ (t2_lt x0)]
/-- **The height of an element.** -/
noncomputable def hn (x : 𝔐.N) : 𝔐.N := hn_ex.choose x
theorem fn_hn : Fn fun v : Fin 1 → 𝔐.N => hn (v 0) := hn_ex.choose_spec.1
@[simp] theorem hn_zero : hn (0 : 𝔐.N) = 0 := by classical rw [hn, hn_ex.choose_spec.2, if_pos rfl]
theorem hn_ne (h : x ≠ 0) : hn x = max (hn (t1 x)) (hn (t2 x)) + 1 := by classical rw [hn, hn_ex.choose_spec.2, if_neg h]; rfl
@[simp] theorem hn_nd (i : ℕ) (x y : 𝔐.N) : hn (nd i x y) = max (hn x) (hn y) + 1 := by rw [hn_ne (Gup.Rk.nd_ne _ _ _), Gup.Rk.t1_nd, Gup.Rk.t2_nd]
theorem hn_t1 (h : x ≠ 0) : hn (t1 x) + 1 ≤ hn x := by rw [hn_ne h]; exact add_le_add_left (le_max_left _ _) 1
theorem hn_t2 (h : x ≠ 0) : hn (t2 x) + 1 ≤ hn x := by rw [hn_ne h]; exact add_le_add_left (le_max_right _ _) 1
theorem nd_le {i : ℕ} (h : hn x + 1 ≤ n) (k : hn y + 1 ≤ n) : hn (nd i x y) ≤ n := by
  rw [hn_nd]; rcases max_choice (hn x) (hn y) with e | e <;> rw [e] <;> assumption

/-! ### Sets of labels -/

open Classical in
theorem hc_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else max (F (hd x)) (F (tl x)) + 1 := by
  have m : Fn fun v : Fin 2 → 𝔐.N => max (ent (v 1) (hd (v 0))) (ent (v 1) (tl (v 0))) := fn_max (by tdd) (by tdd)
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else max (ent s (hd x)) (ent s (tl x)) + 1) (by tdd [m])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with x0
  · rfl
  · rw [val _ (hd_lt x0), val _ (tl_lt x0)]
/-- **The height of a set of labels**, as a list of parts. -/
noncomputable def hc (X : 𝔐.N) : 𝔐.N := hc_ex.choose X
theorem fn_hc : Fn fun v : Fin 1 → 𝔐.N => hc (v 0) := hc_ex.choose_spec.1
@[simp] theorem hc_zero : hc (0 : 𝔐.N) = 0 := by classical rw [hc, hc_ex.choose_spec.2, if_pos rfl]
theorem hc_ne (h : X ≠ 0) : hc X = max (hc (hd X)) (hc (tl X)) + 1 := by classical rw [hc, hc_ex.choose_spec.2, if_neg h]; rfl
@[simp] theorem hc_cons (b X : 𝔐.N) : hc (cons b X) = max (hc b) (hc X) + 1 := by rw [hc_ne (cons_ne _ _), hd_cons, tl_cons]
theorem hc_hd (h : X ≠ 0) : hc (hd X) + 1 ≤ hc X := by rw [hc_ne h]; exact add_le_add_left (le_max_left _ _) 1
theorem hc_tl (h : X ≠ 0) : hc (tl X) + 1 ≤ hc X := by rw [hc_ne h]; exact add_le_add_left (le_max_right _ _) 1
theorem hd0 : hd (0 : 𝔐.N) = 0 := le_antisymm (hd_le _) _root_.zero_le
theorem tl0 : tl (0 : 𝔐.N) = 0 := le_antisymm (tl_le _) _root_.zero_le
theorem hc_hd' (X : 𝔐.N) : hc (hd X) ≤ hc X := by
  by_cases h : X = 0
  · rw [h, hd0]
  · exact le_self_add.trans (hc_hd h)
theorem hc_tl' (X : 𝔐.N) : hc (tl X) ≤ hc X := by
  by_cases h : X = 0
  · rw [h, tl0]
  · exact le_self_add.trans (hc_tl h)
theorem hc_t1' (X : 𝔐.N) : hc (t1 X) ≤ hc X := (hc_hd' _).trans (hc_tl' _)
theorem hc_t2' (X : 𝔐.N) : hc (t2 X) ≤ hc X := (hc_hd' _).trans ((hc_tl' _).trans (hc_tl' _))
theorem hc_t1 (h : X ≠ 0) : hc (t1 X) + 1 ≤ hc X := (add_le_add_left (hc_hd' _) 1).trans (hc_tl h)
theorem hc_t2 (h : X ≠ 0) : hc (t2 X) + 1 ≤ hc X := (add_le_add_left ((hc_hd' _).trans (hc_tl' _)) 1).trans (hc_tl h)
/-- A height is at most the number itself. -/
theorem hc_le (x : 𝔐.N) : hc x ≤ x := by
  refine strong1 (R := fun x => hc x ≤ x) (by rdd [fn_hc.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, hc_zero]
  rw [hc_ne x0]
  rcases max_choice (hc (hd x)) (hc (tl x)) with e | e <;> rw [e]
  · exact (add_le_add_left (ih _ (hd_lt x0)) 1).trans ((succ_le _ _).mpr (hd_lt x0))
  · exact (add_le_add_left (ih _ (tl_lt x0)) 1).trans ((succ_le _ _).mpr (tl_lt x0))

/-! ### The names of sets of labels -/

open Classical in
theorem er_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ L, F L = if L = 0 then 0 else F (tl L) + hn (fst (hd L)) + 1 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun L s => if L = 0 then 0 else ent s (tl L) + hn (fst (hd L)) + 1) (by tdd [fn_hn.app1])
  refine ⟨F, hF, fun L => ?_⟩
  obtain ⟨s, h, val⟩ := e L
  rw [h]; split_ifs with L0
  · rfl
  · rw [val _ (tl_lt L0)]
/-- **The heights of the removed elements, added.** -/
noncomputable def er (L : 𝔐.N) : 𝔐.N := er_ex.choose L
theorem fn_er : Fn fun v : Fin 1 → 𝔐.N => er (v 0) := er_ex.choose_spec.1
@[simp] theorem er_zero : er (0 : 𝔐.N) = 0 := by classical rw [er, er_ex.choose_spec.2, if_pos rfl]
@[simp] theorem er_cons (e X L : 𝔐.N) : er (cons (pair e X) L) = er L + hn e + 1 := by
  classical rw [er, er_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons, fst_pair]; rfl
/-- **The measure of a set of labels L.** -/
noncomputable def ml (L : 𝔐.N) : 𝔐.N := hc (Ty L) + er L
theorem fn_ml : Fn fun v : Fin 1 → 𝔐.N => ml (v 0) := by unfold ml; rdd [fn_hc.app1, fn_Ty.app1, fn_er.app1]

/-! ### The names with boxes -/

section
variable {m : 𝔐.N → 𝔐.N} (hm : Fn fun v : Fin 1 → 𝔐.N => m (v 0))
include hm
open Classical in
theorem hw_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 then 0 else
    max (F (tl W)) (if lb (hd W) = 1 then max (F (pd (t1 (hd W)))) (m (t2 (hd W))) else max (F (pd (t1 (hd W)))) (max (F (pd (t2 (hd W)))) (F (pd (t3 (hd W)))))) + 1 := by
  have p1 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (pd (t1 (hd (v 0)))) := by tdd
  have p2 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (pd (t2 (hd (v 0)))) := by tdd
  have p3 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (pd (t3 (hd (v 0)))) := by tdd
  have p4 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (tl (v 0)) := by tdd
  have p5 : Fn fun v : Fin 2 → 𝔐.N => m (t2 (hd (v 0))) := hm.app1 (by tdd)
  have l : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => lb (hd (v 0)) = 1 := by tdd
  have z : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => v 0 = 0 := by tdd
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 0 else
    max (ent s (tl W)) (if lb (hd W) = 1 then max (ent s (pd (t1 (hd W)))) (m (t2 (hd W))) else max (ent s (pd (t1 (hd W)))) (max (ent s (pd (t2 (hd W)))) (ent s (pd (t3 (hd W)))))) + 1)
    (.ite z (.const _) ((fn_max p4 (.ite l (fn_max p1 p5) (fn_max p1 (fn_max p2 p3)))).add (.const _)))
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  by_cases W0 : W = 0
  · rw [if_pos W0, if_pos W0]
  have q {c : 𝔐.N} (l : c ≤ hd W) := val (pd c) ((pd_le _).trans_lt (l.trans_lt (hd_lt W0)))
  rw [if_neg W0, if_neg W0, val _ (tl_lt W0), q (Wob.t1_le _), q (Wob.t2_le _), q (Wob.t3_le _)]
/-- **The height of a name.** -/
noncomputable def hw (W : 𝔐.N) : 𝔐.N := (hw_ex hm).choose W
theorem fn_hw : Fn fun v : Fin 1 → 𝔐.N => hw hm (v 0) := (hw_ex hm).choose_spec.1
@[simp] theorem hw_zero : hw hm 0 = 0 := by classical rw [hw, (hw_ex hm).choose_spec.2, if_pos rfl]
open Classical in
theorem hw_ne (h : W ≠ 0) : hw hm W = max (hw hm (tl W)) (if lb (hd W) = 1 then max (hw hm (pd (t1 (hd W)))) (m (t2 (hd W))) else
    max (hw hm (pd (t1 (hd W)))) (max (hw hm (pd (t2 (hd W)))) (hw hm (pd (t3 (hd W)))))) + 1 := by rw [hw, (hw_ex hm).choose_spec.2, if_neg h]; rfl
open Classical in
theorem hw_cons (b R : 𝔐.N) : hw hm (cons b R) = max (hw hm R) (if lb b = 1 then max (hw hm (pd (t1 b))) (m (t2 b)) else
    max (hw hm (pd (t1 b))) (max (hw hm (pd (t2 b))) (hw hm (pd (t3 b))))) + 1 := by rw [hw_ne hm (cons_ne _ _), hd_cons, tl_cons]
theorem hw_tl (h : W ≠ 0) : hw hm (tl W) + 1 ≤ hw hm W := by classical rw [hw_ne hm h]; exact add_le_add_left (le_max_left _ _) 1
theorem hw_p1 (h : W ≠ 0) : hw hm (pd (t1 (hd W))) + 1 ≤ hw hm W := by
  classical
  rw [hw_ne hm h]; refine add_le_add_left (le_trans ?_ (le_max_right _ _)) 1
  split_ifs <;> exact le_max_left _ _
theorem hw_p2 (h : W ≠ 0) (l : lb (hd W) ≠ 1) : hw hm (pd (t2 (hd W))) + 1 ≤ hw hm W := by
  classical
  rw [hw_ne hm h, if_neg l]; exact add_le_add_left (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) 1
theorem hw_p3 (h : W ≠ 0) (l : lb (hd W) ≠ 1) : hw hm (pd (t3 (hd W))) + 1 ≤ hw hm W := by
  classical
  rw [hw_ne hm h, if_neg l]; exact add_le_add_left (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) 1
theorem hw_lab (h : W ≠ 0) (l : lb (hd W) = 1) : m (t2 (hd W)) + 1 ≤ hw hm W := by
  classical
  rw [hw_ne hm h, if_pos l]; exact add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) 1
end

end LogicUnity.CrossRepo.WeakBase.FinTap.Hts
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.hw_lab
