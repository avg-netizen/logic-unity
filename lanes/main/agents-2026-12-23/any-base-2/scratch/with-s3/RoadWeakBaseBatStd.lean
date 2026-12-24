import LogicUnity.CrossRepo.RoadWeakBaseBasOrd
import LogicUnity.CrossRepo.RoadWeakBaseLgsStd
import LogicUnity.CrossRepo.RoadCrossRootTreeStep

/-!
# WEAK BASE, tapes over any base step, part 6: the base steps of the library, on ℕ

* `Cl U`: the tape U has no row (0,·,·,3,…). `stB B`: the step of the model ℕ with the rows B at the place 5, for a tape B with `Cl B` whose first row begins with 3. `ofSeg`: the case B = T(5) for a `Segment` T of the library; `ofSeg_T`: its rows at j are T(j), for j > 4.
* **`RR_stB`, `prt_stB`**: over this step the rows and the print of `RoadWeakBaseBasRow` are those of the library: `prt (stB B) (cm p)` is the code of `emitTape B p`.
* **`emit_iff`, `emit_can`**: for these B and legal p, q: `emitTape B p = emitTape B q` iff p and q have the same canonical source. **`emit_wo`**: no sequence of legal sources p with descending tapes over B. No normal function and no rank belongs to T.
* **Families** (`Good T`: `Cl (T j)` for all j > 4): `good_eps, good_cap, good_feed, good_upgrade, good_grow, good_omega, good_placed, good_embed, good_higher, good_attach, good_move, good_large, good_reader, good_two, good_many, good_inn, good_ptr, good_feedTwo`. For `attach` and `withReader` the rows A of the position need the condition too; `cl_atBlock` gives it for `atBlock V`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Bas.Lib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Urd LogicUnity.CrossRepo.WeakBase.Bas LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.GeminiFiniteProofL1
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.BOPath.Above.Product (stem factorRows largeRows slot Segment)

set_option autoImplicit false

/-! ### The condition on rows -/

/-- **No row of U has the form (0,·,·,3,…).** -/
def Cl (U : Pat) : Prop := ∀ r ∈ U, ¬ (r.1.headD 0 = 0 ∧ (r.1.drop 3).headD 0 = 3)
instance (U : Pat) : Decidable (Cl U) := inferInstanceAs (Decidable (∀ r ∈ U, _))
theorem hd_cw (w : List ℕ) : hd (cw w) = nn (w.headD 0) := by cases w with
  | nil => exact hd_zero
  | cons a w => exact hd_cons _ _
theorem tl_cw (w : List ℕ) : tl (cw w) = cw w.tail := by cases w with
  | nil => exact tl_zero
  | cons a w => exact tl_cons _ _
theorem ls_cw (w : List ℕ) : Ls (cw w) := by induction w with
  | nil => exact ls_nil
  | cons a w h => exact ls_cons.mpr h
theorem gr_cr {r : Row × ℕ} (h : ¬ (r.1.headD 0 = 0 ∧ (r.1.drop 3).headD 0 = 3)) : Gr (cr r) := by
  refine ⟨⟨by rw [cr, hd_cons, tl_cons], by rw [cr, hd_cons]; exact ls_cw _⟩, fun ⟨a, b⟩ => h ?_⟩
  rw [fe, cr, hd_cons, hd_cw] at a
  rw [ff, cr, hd_cons, tl_cw, tl_cw, tl_cw, hd_cw] at b
  refine ⟨a, ?_⟩
  have e : r.1.tail.tail.tail = r.1.drop 3 := by simp [← List.drop_one, List.drop_drop]
  rw [← e]; exact b
theorem gd_ct {U : Pat} (h : Cl U) : Gd (ct U) := by
  induction U with
  | nil => exact .nil
  | cons r U ih => exact .cons (gr_cr (h r (by simp))) (ih fun s hs => h s (by simp [hs]))

/-! ### The step -/

/-- **The step with the rows B at the place 5**, in the model ℕ. -/
noncomputable def stB (B : Pat) (h : ∃ r R, B = r :: R ∧ r.1.headD 0 = 3) (c : Cl B) : Stp standard :=
  .of (ct B) (by obtain ⟨r, R, rfl, -⟩ := h; exact cons_ne _ _) (by obtain ⟨r, R, rfl, e⟩ := h; rw [ct, nth_zero, fe, cr, hd_cons, hd_cw, e]; rfl) (gd_ct c)
/-- The bases over B: k times `largeRows`. -/
def bs (B : Pat) : ℕ → ℕ → Pat | 0 => extendBase B | k+1 => largeRows (bs B k)
variable {B : Pat} {h : ∃ r R, B = r :: R ∧ r.1.headD 0 = 3} {c : Cl B}
theorem stB_T (j : ℕ) : (stB B h c).T (nn j) = ct (extendBase B j) := by
  change tup (nu 5) (mns (nn j) (nu 5)) (ct B) = _
  rw [nn_nu, nn_mns]; exact tup_std 5 (j - 5) B
theorem Tb_stB (k j : ℕ) (hj : 2 ≤ j) : Bas.Tb (stB B h c) (nn k) (nn j) = ct (bs B k j) := by
  induction k with
  | zero => exact (Bas.Tb_zero _).trans (stB_T j)
  | succ k ih => exact (Bas.Tb_succ (nn k) _).trans (by rw [ih, Tn_std, bs, TapeText.Tnext_t _ _ hj])
theorem Lb_stB (k : ℕ) (P Q : Pat) (j : ℕ) (hj : 2 ≤ j) : Bas.Lb (stB B h c) (nn k) (ct P) (ct Q) (nn j) = ct (TapeText.L (bs B k) P Q j) := by
  rw [Bas.Lb, TapeText.L, Tb_stB _ _ hj, ct_len, nn_add, Bl_std, dbl_std, ct_app]
theorem Rl_stB (k : standard.N) (l : List standard.N) : Bas.Rl (stB B h c) k (cl l) = cl (l.map (Bas.RR (stB B h c) k)) := by
  induction l with
  | nil => exact Bas.Rl_nil
  | cons a l h => rw [cl, Bas.Rl_cons, h]; rfl
theorem slot_two (U : Pat) : 2 ≤ slot U := by rw [TapeText.slot_t]; omega
/-- **Over `stB B` the rows R_k(p) are the rows of the library over the k-th base.** -/
theorem RR_stB (p : Mixed) (k : ℕ) : Bas.RR (stB B h c) (nn k) (cm p) = ct (p.rows (bs B k)) := by
  induction p generalizing k with
  | seed => exact Bas.RR_seed.trans fac_std
  | raise t ih => rw [cm, Bas.RR_rai, (TapeText.rows_t _ .seed .seed t 0 nofun []).2.1]; exact ih (k + 1)
  | move p q d K w hp hq hK =>
    rw [cm, Bas.RR_mov, hp, hq, leng_std, List.length_ofFn, Rl_stB, List.map_ofFn, (TapeText.rows_t _ p q .seed d K w).2.2]
    have e : (Bas.RR (stB B h c) (nn k) ∘ fun i => cm (K i)) = fun i => ct ((K i).rows (bs B k)) := funext fun i => hK i k
    rw [e, Bas.mvR, Bas.frs, slo_std, Lb_stB _ _ _ _ (slot_two _), ct_app, slo_std, Lb_stB _ _ _ _ (slot_two _)]
    have := wr_std (TapeText.L (bs B k) (p.rows (bs B k)) (q.rows (bs B k)) (slot (p.rows (bs B k) ++ TapeText.L (bs B k) (p.rows (bs B k)) (q.rows (bs B k)) (slot (p.rows (bs B k))))))
      (slot (p.rows (bs B k) ++ TapeText.L (bs B k) (p.rows (bs B k)) (q.rows (bs B k)) (slot (p.rows (bs B k)))))
      d (fun i => (K i).rows (bs B k)) [] w
    exact (congrArg (app _) this).trans (ct_app _ _)
/-- **Over `stB B` the print is the print of the library with the base B.** -/
theorem prt_stB (p : Mixed) : Bas.prt (stB B h c) (cm p) = ct (emitTape B p) := by
  have := RR_stB (h := h) (c := c) (canonical p) 0
  rw [Bas.prt, can_std, stm_std]
  exact (congrArg (app _) this).trans (ct_app _ _)

/-! ### What follows for the tapes of the library -/

section
variable (h) (c) {p q : Mixed}
include h c
/-- **Two legal sources have the same tape over B iff their canonical sources are equal.** -/
theorem emit_can (l : p.legal) (m : q.legal) : emitTape B p = emitTape B q ↔ canonical p = canonical q := by
  rw [← ct_iff, ← prt_stB (h := h) (c := c), ← prt_stB (h := h) (c := c), prt_can (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, m, rfl⟩), can_std, can_std]
  exact ⟨cm_inj, fun e => by rw [e]⟩
/-- Two legal sources have the same tape over B iff their values are equivalent. -/
theorem emit_iff (l : p.legal) (m : q.legal) : emitTape B p = emitTape B q ↔ p.cmp q = .eq := by
  rw [← ct_iff, ← prt_stB (h := h) (c := c), ← prt_stB (h := h) (c := c), prt_iff (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, m, rfl⟩)]
  rw [show (0 : standard.N) = (show standard.N from (0 : ℕ)) from rfl, cp_std, cp_std, cE_std]; rfl
/-- The tapes of the model over `stB B` are the codes of the tapes of the library. -/
theorem tp_stB {U : standard.N} : Tp (stB B h c) U ↔ ∃ p : Mixed, p.legal ∧ ct (emitTape B p) = U := by
  constructor
  · rintro ⟨x, l, rfl⟩
    obtain ⟨p, l', rfl⟩ := leg_std.mp l
    exact ⟨p, l', (prt_stB p).symm⟩
  · rintro ⟨p, l, rfl⟩
    exact ⟨_, leg_std.mpr ⟨p, l, rfl⟩, prt_stB p⟩
/-- The order of the tapes over B is the comparison of the sources. -/
theorem tLt_stB (l : p.legal) (m : q.legal) : tLt (stB B h c) (ct (emitTape B p)) (ct (emitTape B q)) ↔ p.cmp q = .lt := by
  rw [← prt_stB (h := h) (c := c), ← prt_stB (h := h) (c := c), tLt_prt (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, m, rfl⟩), sLt_std]
end

/-! ### The case of a segment -/

/-- **`Cl (T j)` for each place j > 4.** -/
def Good (T : ℕ → Pat) : Prop := ∀ j, 4 < j → Cl (T j)
theorem seg_hd {T : ℕ → Pat} (s : Segment T) : ∃ r R, T 5 = r :: R ∧ r.1.headD 0 = 3 := by obtain ⟨R, e⟩ := s.head 5 (by decide); exact ⟨_, R, e, rfl⟩
/-- **The step of a segment of the library.** -/
noncomputable def ofSeg {T : ℕ → Pat} (s : Segment T) (g : Good T) : Stp standard := stB (T 5) (seg_hd s) (g 5 (by decide))
theorem ofSeg_T {T : ℕ → Pat} (s : Segment T) (g : Good T) (j : ℕ) (hj : 4 < j) : (ofSeg s g).T (nn j) = ct (T j) := by
  rw [ofSeg, stB_T, ← stored s hj]
/-- **Unique reading over each good segment of the library.** -/
theorem seg_can {T : ℕ → Pat} (s : Segment T) (g : Good T) {p q : Mixed} (l : p.legal) (m : q.legal) : (canonical p).tape T = (canonical q).tape T ↔ canonical p = canonical q := by
  rw [← emit_out s, ← emit_out s]; exact emit_can (seg_hd s) (g 5 (by decide)) l m

/-! ### The families -/

open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOGainMultiplication
variable {T S S' : ℕ → Pat} {U V : Pat}
theorem Cl.app (h : Cl U) (k : Cl V) : Cl (U ++ V) := fun r hr => (List.mem_append.mp hr).elim (h r) (k r)
theorem Cl.nil : Cl [] := fun _ h => absurd h (by simp)
theorem Cl.cons {r : Row × ℕ} (h : ¬ (r.1.headD 0 = 0 ∧ (r.1.drop 3).headD 0 = 3)) (k : Cl U) : Cl (r :: U) := fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ h) (k s)
theorem cl_node {j k : ℕ} (h : 4 < j) : Cl [nodeRow j k] := .cons (by simp only [nodeRow, if_neg (show j ≠ 0 by omega)]; simp; omega) .nil
theorem cl_thr {w : List ℕ} {l : ℕ} (k : Cl U) : Cl ((3 :: w, l) :: U) := .cons (by simp) k
/-- A renamed copy of any tape is good. -/
theorem cl_rel (V : Pat) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Cl (relabel a b V) := by
  intro r hr
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hr
  rintro ⟨-, e⟩
  change ((s.1.map (jump a b)).drop 3).headD 0 = 3 at e
  rw [← List.map_drop] at e
  cases h : s.1.drop 3 with
  | nil => rw [h] at e; simp at e
  | cons x w => rw [h] at e; simp only [List.map_cons, List.headD_cons, jump, LogicUnity.TrackA.Raw.sh] at e; split_ifs at e <;> omega
theorem Good.pos_len (s : Segment T) {j : ℕ} (h : 4 < j) : 0 < (T j).length := s.pos h

theorem good_eps : Good epsStep := fun j h => cl_thr (cl_node h)
theorem good_cap (g : Good T) : Good (capStep T) := fun j h => (g j h).app (cl_node h)
theorem good_feed (g : Good T) : Good (feed T) := fun j h => (g j h).app (cl_thr .nil)
theorem good_upgrade (g : Good T) : Good (upgrade T) := good_cap (good_feed g)
theorem cl_pair {j k : ℕ} (h : 4 < j) : Cl (pairAt j k) := cl_thr (cl_node h)
theorem cl_frame (r : ℕ) {j k : ℕ} (h : 4 < j) : Cl (frame r j k) := by induction r with
  | zero => exact cl_pair h
  | succ r ih => exact ih.app (cl_thr (cl_node h))
theorem good_grow (g : Good T) (r : ℕ) : Good (grow r T) := fun j h => (g j h).app (cl_frame r h)
theorem good_omega (g : Good T) : Good (omegaRows T) := fun j h => (good_grow g 1 j h).app (cl_node (by omega))
theorem cl_placed {R : ℕ → Pat} (V : Pat) {k : ℕ} (h : 4 < k) (c : Cl (R k)) : Cl (placed R V k) := c.app (cl_rel V (by omega) (by omega))
theorem good_placed (g : Good T) (V : Pat) : Good (placed T V) := fun _ h => cl_placed V h (g _ h)
theorem good_embed (g : Good T) (r : ℕ) (V : Pat) : Good (embedAt r V T) := fun j h => (g j h).app (cl_placed V (by omega) (cl_frame r h))
theorem good_higher (g : Good T) (V : Pat) : Good (higher V T) := fun j h => (g j h).app (cl_placed V (by omega) (cl_pair h))
/-- For `attach A T` the rows A(j, k) need the condition too. -/
theorem good_attach {A : ℕ → ℕ → Pat} (a : ∀ j k, 4 < j → j ≤ k → Cl (A j k)) (g : Good T) : Good (attach A T) := fun j h => (g j h).app (a j _ h (by omega))
theorem cl_atBlock (V : Pat) : ∀ j k, 4 < j → j ≤ k → Cl (atBlock V j k) := fun j k h l => (cl_pair h).app (cl_placed V (by omega) (cl_thr (cl_node h)))
theorem good_reader {A : ℕ → ℕ → Pat} (a : ∀ j k, 4 < j → j ≤ k → Cl (A j k)) (g : Good T) : Good (withReader A T) := fun j h => (good_attach a g j h).app (cl_thr .nil)
theorem good_move (g : Good T) : Good (movePosition T) := fun j h => (good_attach (cl_atBlock []) g j h).app (cl_thr .nil)
theorem good_large (g : Good T) : Good (largeRows T) := good_cap (good_move g)
theorem good_two (g : Good S) (g' : Good S') : Good (RoadCrossRoot.Calc.two S S') := fun j h => (g j h).app (g' _ (by omega))
theorem good_many (g : Good S) (m : ℕ) : Good (RoadCrossRoot.Calc.many S m) := by induction m with
  | zero => exact g
  | succ m ih => exact good_two ih g
theorem good_inn (g : Good S) : Good (RoadCrossRoot.Calc.Gen.innStep S) := fun j h => (good_cap g j h).app (cl_node (by omega))
theorem good_ptr (g : Good S) (g' : Good S') : Good (RoadCrossRoot.Calc.Gen.ptrStep S S') := fun j h => (good_cap (good_two g g') j h).app (cl_node (by omega))
/-- A segment that is not good. -/
theorem bad_seg : Segment (fun j => [stub j, ([0,1,2,3,j+1,j+2],3)]) ∧ ¬ Good (fun j => [stub j, ([0,1,2,3,j+1,j+2],3)]) := by
  refine ⟨⟨fun j _ => ⟨_, rfl⟩, fun j g c e l d => ?_⟩, fun h => h 5 (by decide) ([0,1,2,3,6,7],3) (by simp) (by simp)⟩
  simp only [stub, liftAt, mapRow, LogicUnity.TrackA.Raw.sh, List.map_cons, List.map_nil]
  simp only [show ¬ j < c by omega, show ¬ j + 1 < c by omega, show ¬ j + 2 < c by omega, show 3 < c by omega, show 4 < c by omega, show 0 < c by omega, show 1 < c by omega, show 2 < c by omega, if_true, if_false]
  simp only [show j + 1 + d = j + d + 1 by omega, show j + 2 + d = j + d + 2 by omega]
end LogicUnity.CrossRepo.WeakBase.Bas.Lib

section
open LogicUnity.CrossRepo.WeakBase.Bas.Lib
#print axioms RR_stB
#print axioms prt_stB
#print axioms emit_can
#print axioms emit_iff
#print axioms tp_stB
#print axioms tLt_stB
#print axioms ofSeg_T
#print axioms seg_can
#print axioms good_large
#print axioms good_ptr
#print axioms bad_seg
end
