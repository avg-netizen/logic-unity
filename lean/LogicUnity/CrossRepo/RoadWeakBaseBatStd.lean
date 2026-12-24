import LogicUnity.CrossRepo.RoadWeakBaseBatOrd
import LogicUnity.CrossRepo.RoadWeakBaseLinKt
import LogicUnity.CrossRepo.RoadWeakBaseLgsStd

/-!
# WEAK BASE, tapes over any base step, part 6: the base steps of the library, on ℕ

* `stB B`: the step of the model ℕ with the rows B at the place 5, for any tape B whose first row begins with 3. `ofSeg`: the case B = T(5) for a `Segment` T of the library; `ofSeg_T`: its rows at j are T(j), for j > 4.
* **`RR_stB`, `prt_stB`**: over this step the rows and the print are those of the library: `prt (stB B) (cm p)` is the code of `emitTape B p`. `tp_stB`, `tLt_stB`: the canonical tapes and their order.
* **`emit_can`, `emit_iff`**: for legal p, q: `emitTape B p = emitTape B q` iff p and q have the same canonical source. `seg_can`: the same for the tapes over a segment T. **`emit_wo`**: no sequence of tapes over B descends.

B is any tape with a first row (3,…). No normal function and no rank is attached to it (`Jumps` is not used); so this covers each `Segment` of the library, and more. `badT_seg`: a segment with a row (0,·,·,3,…), which the condition (S3) of `RoadWeakBaseBasRow` excludes.
-/

namespace LogicUnity.CrossRepo.WeakBase.Bat.Lib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Urd LogicUnity.CrossRepo.WeakBase.Bat LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.GeminiFiniteProofL1
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.BOPath.Above.Product (stem factorRows largeRows slot Segment)

set_option autoImplicit false

/-! ### Codes of rows -/

theorem hd_cw (w : List ℕ) : hd (cw w) = nn (w.headD 0) := by cases w with
  | nil => exact hd_zero
  | cons a w => exact hd_cons _ _
theorem tl_cw (w : List ℕ) : tl (cw w) = cw w.tail := by cases w with
  | nil => exact tl_zero
  | cons a w => exact tl_cons _ _
theorem ls_cw (w : List ℕ) : Ls (cw w) := by induction w with
  | nil => exact ls_nil
  | cons a w h => exact ls_cons.mpr h
theorem wt_ct (U : Pat) : Wt (ct U) := by
  induction U with
  | nil => exact .nil
  | cons r U ih => exact .cons ⟨by rw [cr, hd_cons, tl_cons], by rw [cr, hd_cons]; exact ls_cw _⟩ ih

/-! ### The step -/

/-- **The step with the rows B at the place 5**, in the model ℕ. -/
noncomputable def stB (B : Pat) (h : ∃ r R, B = r :: R ∧ r.1.headD 0 = 3) : Base standard :=
  .of (ct B) (by obtain ⟨r, R, rfl, -⟩ := h; exact cons_ne _ _) (by obtain ⟨r, R, rfl, e⟩ := h; rw [ct, nth_zero, fe, cr, hd_cons, hd_cw, e]; rfl) (wt_ct B)
/-- The bases over B: k times `largeRows`. -/
def bs (B : Pat) : ℕ → ℕ → Pat | 0 => extendBase B | k+1 => largeRows (bs B k)
variable {B : Pat} {h : ∃ r R, B = r :: R ∧ r.1.headD 0 = 3}
theorem stB_T (j : ℕ) : (stB B h).T (nn j) = ct (extendBase B j) := by
  change tup (nu 5) (mns (nn j) (nu 5)) (ct B) = _
  rw [nn_nu, nn_mns]; exact tup_std 5 (j - 5) B
theorem Tb_stB (k j : ℕ) (hj : 2 ≤ j) : Bat.Tb (stB B h) (nn k) (nn j) = ct (bs B k j) := by
  induction k with
  | zero => exact (Bat.Tb_zero _).trans (stB_T j)
  | succ k ih => exact (Bat.Tb_succ (nn k) _).trans (by rw [ih, Tn_std, bs, TapeText.Tnext_t _ _ hj])
theorem Lb_stB (k : ℕ) (P Q : Pat) (j : ℕ) (hj : 2 ≤ j) : Bat.Lb (stB B h) (nn k) (ct P) (ct Q) (nn j) = ct (TapeText.L (bs B k) P Q j) := by
  rw [Bat.Lb, TapeText.L, Tb_stB _ _ hj, ct_len, nn_add, Bl_std, dbl_std, ct_app]
theorem Rl_stB (k : standard.N) (l : List standard.N) : Bat.Rl (stB B h) k (cl l) = cl (l.map (Bat.RR (stB B h) k)) := by
  induction l with
  | nil => exact Bat.Rl_nil
  | cons a l h => rw [cl, Bat.Rl_cons, h]; rfl
theorem slot_two (U : Pat) : 2 ≤ slot U := by rw [TapeText.slot_t]; omega
/-- **Over `stB B` the rows R_k(p) are the rows of the library over the k-th base.** -/
theorem RR_stB (p : Mixed) (k : ℕ) : Bat.RR (stB B h) (nn k) (cm p) = ct (p.rows (bs B k)) := by
  induction p generalizing k with
  | seed => exact Bat.RR_seed.trans fac_std
  | raise t ih => rw [cm, Bat.RR_rai, (TapeText.rows_t _ .seed .seed t 0 nofun []).2.1]; exact ih (k + 1)
  | move p q d K w hp hq hK =>
    rw [cm, Bat.RR_mov, hp, hq, leng_std, List.length_ofFn, Rl_stB, List.map_ofFn, (TapeText.rows_t _ p q .seed d K w).2.2]
    have e : (Bat.RR (stB B h) (nn k) ∘ fun i => cm (K i)) = fun i => ct ((K i).rows (bs B k)) := funext fun i => hK i k
    rw [e, Bat.mvR, Bat.frs, slo_std, Lb_stB _ _ _ _ (slot_two _), ct_app, slo_std, Lb_stB _ _ _ _ (slot_two _)]
    have := wr_std (TapeText.L (bs B k) (p.rows (bs B k)) (q.rows (bs B k)) (slot (p.rows (bs B k) ++ TapeText.L (bs B k) (p.rows (bs B k)) (q.rows (bs B k)) (slot (p.rows (bs B k))))))
      (slot (p.rows (bs B k) ++ TapeText.L (bs B k) (p.rows (bs B k)) (q.rows (bs B k)) (slot (p.rows (bs B k)))))
      d (fun i => (K i).rows (bs B k)) [] w
    exact (congrArg (app _) this).trans (ct_app _ _)
/-- **Over `stB B` the print is the print of the library with the base B.** -/
theorem prt_stB (p : Mixed) : Bat.prt (stB B h) (cm p) = ct (emitTape B p) := by
  have := RR_stB (h := h) (canonical p) 0
  rw [Bat.prt, can_std, stm_std]
  exact (congrArg (app _) this).trans (ct_app _ _)

/-! ### What follows for the tapes of the library -/

section
variable (h) {p q : Mixed}
include h
/-- **Two legal sources have the same tape over B iff their canonical sources are equal.** -/
theorem emit_can (l : p.legal) (m : q.legal) : emitTape B p = emitTape B q ↔ canonical p = canonical q := by
  rw [← ct_iff, ← prt_stB (h := h), ← prt_stB (h := h), prt_can (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, m, rfl⟩), can_std, can_std]
  exact ⟨cm_inj, fun e => by rw [e]⟩
/-- Two legal sources have the same tape over B iff their values are equivalent. -/
theorem emit_iff (l : p.legal) (m : q.legal) : emitTape B p = emitTape B q ↔ p.cmp q = .eq := by
  rw [← ct_iff, ← prt_stB (h := h), ← prt_stB (h := h), prt_iff (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, m, rfl⟩)]
  rw [show (0 : standard.N) = (show standard.N from (0 : ℕ)) from rfl, cp_std, cp_std, cE_std]; rfl
/-- The tapes of the model over `stB B` are the codes of the tapes of the library. -/
theorem tp_stB {U : standard.N} : Tp (stB B h) U ↔ ∃ p : Mixed, p.legal ∧ ct (emitTape B p) = U := by
  constructor
  · rintro ⟨x, l, rfl⟩
    obtain ⟨p, l', rfl⟩ := leg_std.mp l
    exact ⟨p, l', (prt_stB p).symm⟩
  · rintro ⟨p, l, rfl⟩
    exact ⟨_, leg_std.mpr ⟨p, l, rfl⟩, prt_stB p⟩
/-- The order of the tapes over B is the comparison of the sources. -/
theorem tLt_stB (l : p.legal) (m : q.legal) : tLt (stB B h) (ct (emitTape B p)) (ct (emitTape B q)) ↔ p.cmp q = .lt := by
  rw [← prt_stB (h := h), ← prt_stB (h := h), tLt_prt (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, m, rfl⟩), sLt_std]
/-- **No sequence of tapes over B descends**, where the tapes are compared by their sources. -/
theorem emit_wo : ¬ ∃ f : ℕ → Pat, ∀ n, ∃ p q : Mixed, p.legal ∧ q.legal ∧ f (n + 1) = emitTape B p ∧ f n = emitTape B q ∧ p.cmp q = .lt := by
  rintro ⟨f, d⟩
  have g : IsFun (𝔐 := standard) (relSet fun x y => y = ct (f x)) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : ℕ) : g.val n = ct (f n) := mem_relSet (𝔐 := standard) (R := fun x y => y = ct (f x)).mp (g.pair_val n)
  refine tp_wo Uni.kt_nat (stB B h) ⟨_, g, fun n => ?_⟩
  obtain ⟨p, q, l, m, e, e', k⟩ := d n
  have := (tLt_stB h l m).mpr k
  rw [← e, ← e', ← v, ← v] at this; exact this
end

/-! ### The case of a segment -/

theorem seg_hd {T : ℕ → Pat} (s : Segment T) : ∃ r R, T 5 = r :: R ∧ r.1.headD 0 = 3 := by obtain ⟨R, e⟩ := s.head 5 (by decide); exact ⟨_, R, e, rfl⟩
/-- **The step of a segment of the library.** -/
noncomputable def ofSeg {T : ℕ → Pat} (s : Segment T) : Base standard := stB (T 5) (seg_hd s)
theorem ofSeg_T {T : ℕ → Pat} (s : Segment T) (j : ℕ) (hj : 4 < j) : (ofSeg s).T (nn j) = ct (T j) := by
  rw [ofSeg, stB_T, ← stored s hj]
/-- **Unique reading over each good segment of the library.** -/
theorem seg_can {T : ℕ → Pat} (s : Segment T) {p q : Mixed} (l : p.legal) (m : q.legal) : (canonical p).tape T = (canonical q).tape T ↔ canonical p = canonical q := by
  rw [← emit_out s, ← emit_out s]; exact emit_can (seg_hd s) l m

/-! ### A segment with bad rows -/

/-- The rows (3,4,j,j+1;1), (0,1,2,3,j+1,j+2;3). -/
def badT (j : ℕ) : Pat := [LogicUnity.CrossRepo.BOGainMultiplication.stub j, ([0,1,2,3,j+1,j+2],3)]
/-- **`badT` is a segment of the library with a bad row**; so the condition (S3) of `RoadWeakBaseBasRow` does not hold for all segments. -/
theorem badT_seg : Segment badT ∧ Bad (nth (ct (badT 5)) 1) := by
  refine ⟨⟨fun j _ => ⟨_, rfl⟩, fun j g c e l d => ?_⟩, ?_⟩
  · simp only [badT, LogicUnity.CrossRepo.BOGainMultiplication.stub, LogicUnity.CrossRepo.BOPath.Above.liftAt, mapRow, LogicUnity.TrackA.Raw.sh, List.map_cons, List.map_nil]
    simp only [show ¬ j < c by omega, show ¬ j + 1 < c by omega, show ¬ j + 2 < c by omega, show 3 < c by omega, show 4 < c by omega, show 0 < c by omega, show 1 < c by omega, show 2 < c by omega, if_true, if_false]
    simp only [show j + 1 + d = j + d + 1 by omega, show j + 2 + d = j + d + 2 by omega]
  · have e : nth (ct (badT 5)) 1 = cr ([0,1,2,3,6,7],3) := by
      rw [badT, ct, ct, show (1 : standard.N) = 0 + 1 from (_root_.zero_add _).symm, nth_succ, nth_zero]
    rw [e]
    exact ⟨by rw [fe, cr, hd_cons, hd_cw]; rfl, by rw [ff, cr, hd_cons, tl_cw, tl_cw, tl_cw, hd_cw]; rfl⟩
end LogicUnity.CrossRepo.WeakBase.Bat.Lib

section
open LogicUnity.CrossRepo.WeakBase.Bat.Lib
#print axioms RR_stB
#print axioms prt_stB
#print axioms emit_can
#print axioms emit_iff
#print axioms tp_stB
#print axioms tLt_stB
#print axioms emit_wo
#print axioms ofSeg_T
#print axioms seg_can
#print axioms badT_seg
end
