import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
import LogicUnity.CrossRepo.RoadWeakBaseTapText
import LogicUnity.CrossRepo.RoadWeakBaseFinCanonStd

/-!
# WEAK BASE, finite objects: on ℕ the coded rows and the coded print are those of the library

`ct U`: the code of the tape U. `act_std` (maps on entries), `Tb_std` (bases), `wr_std` (rows of a word), **`RR_std`**: `RR k (cm p)` is the code of the rows of p over T_k; **`prt_std`**: `prt (cm p)` is the code of `emitTape (epsStep 5) p`.
The comparison goes through the definitions of the paper text (`TapeText`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.GeminiFiniteProofL1
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product (stem factorRows largeRows epsStep slot)

set_option autoImplicit false

/-- The number x as a number of the model ℕ. -/
def nn (x : ℕ) : standard.N := x
theorem nn_inj {x y : ℕ} : nn x = nn y ↔ x = y := Iff.rfl
theorem nn_lt {x y : ℕ} : nn x < nn y ↔ x < y := Iff.rfl
theorem nn_le {x y : ℕ} : nn x ≤ nn y ↔ x ≤ y := Nat.le_iff_lt_or_eq.symm
theorem nn_add (x y : ℕ) : nn x + nn y = nn (x + y) := rfl
theorem nn_one : (1 : standard.N) = nn 1 := rfl
theorem nn_zero : (0 : standard.N) = nn 0 := rfl
theorem nn_nu (k : ℕ) : (nu k : standard.N) = nn k := by
  induction k with
  | zero => rfl
  | succ k h => rw [nu, h]; rfl
theorem nn_mns (x y : ℕ) : mns (nn x) (nn y) = nn (x - y) := mns_std x y
theorem nn_thr : (thr : standard.N) = nn 3 := rfl

/-! ### Tapes as codes -/

/-- The code of a row, of a tape. -/
def cr (r : Row × ℕ) : standard.N := cons (cw r.1) (nn r.2)
def ct : Pat → standard.N
  | [] => 0
  | r :: U => cons (cr r) (ct U)

theorem cw_inj {w z : List ℕ} (h : cw w = cw z) : w = z := by
  induction w generalizing z with
  | nil => cases z with
    | nil => rfl
    | cons b z => exact absurd h.symm (cons_ne _ _)
  | cons a w ih => cases z with
    | nil => exact absurd h (cons_ne _ _)
    | cons b z => obtain ⟨e, k⟩ := cons_inj.mp h; rw [ih k, show a = b from e]
theorem cr_inj {r s : Row × ℕ} (h : cr r = cr s) : r = s := by
  obtain ⟨e, k⟩ := cons_inj.mp h; exact Prod.ext (cw_inj e) k
theorem ct_inj {U V : Pat} (h : ct U = ct V) : U = V := by
  induction U generalizing V with
  | nil => cases V with
    | nil => rfl
    | cons b z => exact absurd h.symm (cons_ne _ _)
  | cons a w ih => cases V with
    | nil => exact absurd h (cons_ne _ _)
    | cons b z => obtain ⟨e, k⟩ := cons_inj.mp h; rw [ih k, cr_inj e]
theorem ct_iff {U V : Pat} : ct U = ct V ↔ U = V := ⟨ct_inj, fun h => h ▸ rfl⟩
theorem ct_zero {U : Pat} : ct U = 0 ↔ U = [] := ct_iff (V := [])
theorem ct_app (U V : Pat) : app (ct U) (ct V) = ct (U ++ V) := by
  induction U with
  | nil => exact app_nil _
  | cons a w h => rw [List.cons_append, ct, app_cons, h, ct]
theorem ct_len (U : Pat) : leng (ct U) = nn U.length := by
  induction U with
  | nil => exact leng_nil
  | cons a w h => rw [ct, leng_cons, h]; rfl
theorem ct_tak (U : Pat) (i : ℕ) : tak (ct U) (nn i) = ct (U.take i) := by
  induction U generalizing i with
  | nil => rw [List.take_nil]; exact tak_nil _
  | cons a w h => cases i with
    | zero => exact tak_zero _
    | succ i => rw [List.take_succ_cons, ct, ct, ← h]; exact tak_cons _ _ _
theorem ct_drp (U : Pat) (i : ℕ) : drp (ct U) (nn i) = ct (U.drop i) := by
  induction U generalizing i with
  | nil => rw [List.drop_nil]; exact drp_nil _
  | cons a w h => cases i with
    | zero => exact drp_zero _
    | succ i => rw [List.drop_succ_cons, ct, ← h]; exact drp_cons _ _ _
theorem cw_tak (w : List ℕ) (i : ℕ) : tak (cw w) (nn i) = cw (w.take i) := by
  induction w generalizing i with
  | nil => rw [List.take_nil]; exact tak_nil _
  | cons a w h => cases i with
    | zero => exact tak_zero _
    | succ i => rw [List.take_succ_cons, cw, cw, ← h]; exact tak_cons _ _ _
theorem cw_snc (w : List ℕ) (a : ℕ) : snc (cw w) (nn a) = cw (w ++ [a]) := by rw [cw_app]; rfl
theorem cw_len' (w : List ℕ) : leng (cw w) = nn w.length := cw_len w
theorem tot_std (w : List ℕ) : tot (cw w) = nn w.sum := by
  induction w with
  | nil => exact tot_nil
  | cons a w h => rw [cw, tot_cons, h, List.sum_cons]; rfl
/-- A row whose entries are written as numbers of the model. -/
theorem row_std (l : List ℕ) (m : ℕ) : row (l.map nn) (nn m) = cr (l, m) := by
  have : li (l.map nn) = cw l := by
    induction l with
    | nil => rfl
    | cons a l h => rw [List.map_cons, li, h]; rfl
  rw [row, this]; rfl

/-! ### Maps on entries -/

theorem act_std {p : standard.N} {f : ℕ → ℕ} (h : ∀ x, eact p (nn x) = nn (f x)) (V : Pat) : act p (ct V) = ct (TapeText.ren f V) := by
  have a (w : List ℕ) : ract p (cw w) = cw (w.map f) := by
    induction w with
    | nil => exact ract_nil _
    | cons a w ih => rw [cw, ract_cons, ih, List.map_cons, cw]; exact congrArg (fun x => cons x _) (h a)
  induction V with
  | nil => exact act_nil _
  | cons r V ih => rw [ct, cr, act_cons, ih, a]; rfl
theorem trel_std (c d : ℕ) (V : Pat) : trel (nn c) (nn d) (ct V) = ct (TapeText.ren (TapeText.rel c d) V) := by
  refine act_std (fun x => ?_) V
  rw [eact_rel, nn_thr, TapeText.rel]
  simp only [nn_lt, nn_inj]
  split_ifs with h k
  · rfl
  · rcases le_total c d with l | l
    · rw [min_eq_left l, min_eq_left (nn_le.mpr l)]; rfl
    · rw [min_eq_right l, min_eq_right (nn_le.mpr l)]; rfl
  · rfl
theorem tup_std (o W : ℕ) (V : Pat) : tup (nn o) (nn W) (ct V) = ct (TapeText.up o W V) := by
  refine act_std (fun x => ?_) V
  rw [eact_up]; simp only [nn_lt]; split_ifs <;> rfl
theorem tunr_std (d : ℕ) (V : Pat) : tunr (nn d) (ct V) = ct (TapeText.ren (TapeText.unrel d) V) := by
  refine act_std (fun x => ?_) V
  rw [eact_unr, nn_thr, nn_one, nn_add, nn_add, nn_mns, TapeText.unrel]
  simp only [nn_lt]; split_ifs <;> rfl
theorem tdn_std (o W : ℕ) (V : Pat) : tdn (nn o) (nn W) (ct V) = ct (TapeText.ren (TapeText.dn o W) V) := by
  refine act_std (fun x => ?_) V
  rw [eact_dn, nn_mns, TapeText.dn]; simp only [nn_lt]; split_ifs <;> rfl

/-! ### Fixed rows and bases -/

theorem nod_std (j k : ℕ) : nod (nn j) (nn k) = cr (TapeText.node j k) := by
  rw [nod, nn_nu, nn_nu]; exact row_std [0, 1, 2, j, k, k + 1] 3
theorem ct_two (r s : Row × ℕ) : li [cr r, cr s] = ct [r, s] := rfl
theorem stm_std : stm = ct stem := by
  rw [TapeText.stem_t, stm]; simp only [nn_nu]; rfl
theorem fac_std : fac = ct factorRows := by
  rw [TapeText.F_t, fac]; simp only [nn_nu]; rfl
theorem slo_std (U : Pat) : slo (ct U) = nn (slot U) := by rw [slo, ct_len, nn_nu, TapeText.slot_t]; rfl
theorem Bl_std (P : Pat) (j k : ℕ) : Bl (ct P) (nn j) (nn k) = ct (TapeText.Bl P j k) := by
  rw [Bl, TapeText.Bl, ← ct_app, nn_one, nn_mns, trel_std]
  simp only [nn_nu, nn_add, nod_std]; rfl
theorem dbl_std (V A : Pat) (j : ℕ) : dbl (ct V) (ct A) (nn j) = ct (TapeText.dbl V A j) := by
  rw [dbl, TapeText.dbl, nn_nu, nn_nu, nn_mns, nn_mns, ct_len, nn_add, trel_std, ct_app]
theorem T0_std (j : ℕ) : T0 (nn j) = ct (TapeText.T 0 j) := by
  rw [T0, nn_nu, nn_mns]
  simp only [nn_nu, nod_std]
  exact tup_std 5 (j - 5) [([3,4,5,6],1), TapeText.node 5 6]
theorem Tn_std (j : ℕ) (A : Pat) : Tn (nn j) (ct A) = ct (A ++ TapeText.Bl [] j (j + A.length) ++ [([3,4,j,j+A.length+2,j+A.length+4,j+A.length+5],3), TapeText.node j (j + A.length + 5)]) := by
  rw [Tn, ct_len]
  simp only [nn_nu, nn_add, nod_std]
  rw [show (0 : standard.N) = ct [] from rfl, Bl_std, List.append_assoc, ← ct_app, ← ct_app]; rfl
/-- **The bases.** -/
theorem Tb_std (k j : ℕ) : Tb (nn k) (nn j) = ct (TapeText.T k j) := by
  induction k with
  | zero => exact (Tb_zero _).trans (T0_std j)
  | succ k h => exact (Tb_succ (nn k) _).trans (by rw [h, Tn_std]; rfl)
theorem Lb_std (k : ℕ) (P Q : Pat) (j : ℕ) : Lb (nn k) (ct P) (ct Q) (nn j) = ct (TapeText.L (TapeText.T k) P Q j) := by
  rw [Lb, TapeText.L, Tb_std, ct_len, nn_add, Bl_std, dbl_std, ct_app]

/-! ### Rows of words and sources -/

/-- The code of a list of tapes given as a function. -/
theorem nth_fn {d : ℕ} (R : Fin d → standard.N) {i : ℕ} (h : i < d) : nth (cl (List.ofFn R)) (nn i) = R ⟨i, h⟩ := by
  rw [show nn i = (show standard.N from i) from rfl, nth_std _ i (by simpa using h)]; simp
theorem pce_std (La : Pat) (o d : ℕ) (R : Fin d → Pat) (xs : List ℕ) (i : ℕ) : pce (dat (ct La) (nn o) (nn d) (cl (List.ofFn fun i => ct (R i)))) (cw xs) (nn i) =
    ct (if i < d then TapeText.up o xs.sum (TapeText.dbl (Diagram.fill [] R i) La o) else [TapeText.node (o + (xs.take (i - d)).sum) (o + xs.sum)]) := by
  rw [pce, dat]
  simp only [fst_pair, snd_pair, nn_lt]
  split_ifs with h
  · rw [nth_fn _ h, dbl_std, tot_std, tup_std, Diagram.fill, dif_pos h]
  · rw [nn_mns, cw_tak, tot_std, tot_std, nn_add, nn_add, nod_std]; rfl
/-- **The rows of a word.** -/
theorem wr_std (La : Pat) (o d : ℕ) (R : Fin d → Pat) (xs w : List ℕ) : wr (dat (ct La) (nn o) (nn d) (cl (List.ofFn fun i => ct (R i)))) (cw xs) (cw w) = ct (TapeText.app La o d (Diagram.fill [] R) xs w) := by
  induction w generalizing xs with
  | nil => exact wr_nil _ _
  | cons i w h =>
    rw [cw, show (show standard.N from i) = nn i from rfl, wr_cons, pce_std, ct_len, cw_snc, h, ct_app]; rfl
theorem Rl_std (k : standard.N) (l : List standard.N) : Rl k (cl l) = cl (l.map (RR k)) := by
  induction l with
  | nil => exact Rl_nil _
  | cons a l h => rw [cl, Rl_cons, h]; rfl
theorem large_agree (k : ℕ) (p : Mixed) : p.rows (largeRows (TapeText.T k)) = p.rows (TapeText.T (k + 1)) :=
  TapeText.rows_agree _ _ (fun j h => TapeText.Tnext_t _ j (by omega)) p
/-- **On ℕ the rows R_k(p) are the rows of the library over the base T_k.** -/
theorem RR_std (p : Mixed) (k : ℕ) : RR (nn k) (cm p) = ct (p.rows (TapeText.T k)) := by
  induction p generalizing k with
  | seed => exact (RR_seed _).trans fac_std
  | raise t h => rw [cm, RR_rai, (TapeText.rows_t _ .seed .seed t 0 nofun []).2.1, large_agree]; exact h (k + 1)
  | move p q d K w hp hq hK =>
    rw [cm, RR_mov, hp, hq, leng_std, List.length_ofFn, Rl_std, List.map_ofFn, (TapeText.rows_t _ p q .seed d K w).2.2]
    have e : (RR (nn k) ∘ fun i => cm (K i)) = fun i => ct ((K i).rows (TapeText.T k)) := funext fun i => hK i k
    rw [e, mvR, frs, slo_std, Lb_std, ct_app, slo_std, Lb_std]
    have := wr_std (TapeText.L (TapeText.T k) (p.rows (TapeText.T k)) (q.rows (TapeText.T k)) (slot (p.rows (TapeText.T k) ++ TapeText.L (TapeText.T k) (p.rows (TapeText.T k)) (q.rows (TapeText.T k)) (slot (p.rows (TapeText.T k))))))
      (slot (p.rows (TapeText.T k) ++ TapeText.L (TapeText.T k) (p.rows (TapeText.T k)) (q.rows (TapeText.T k)) (slot (p.rows (TapeText.T k)))))
      d (fun i => (K i).rows (TapeText.T k)) [] w
    exact (congrArg (app _) this).trans (ct_app _ _)
/-- **On ℕ the coded print is the print of the library.** -/
theorem prt_std (p : Mixed) : prt (cm p) = ct (emitTape (epsStep 5) p) := by
  have := RR_std (canonical p) 0
  rw [prt, can_std, stm_std, TapeText.print_t, ← ct_app]
  exact congrArg (app _) this

end LogicUnity.CrossRepo.WeakBase.Std
