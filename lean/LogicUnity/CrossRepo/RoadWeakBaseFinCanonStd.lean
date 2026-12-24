import LogicUnity.CrossRepo.RoadWeakBaseFinCanon
import LogicUnity.CrossRepo.RoadWeakBaseFinSourceStd

/-!
# WEAK BASE, finite objects: on ℕ the coded canonical source is the one of the chain

`pwW_std` (`powerWord`), `digs_std` (`digits`), `tid_std` (`tidy`), `rea_std` (`realize`), **`can_std`**: `can (cm p)` is the code of `canonical p`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.GeminiFiniteProofL1
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open RoadFiniteProof

set_option autoImplicit false

theorem mns_std (j i : ℕ) : mns (show standard.N from j) (show standard.N from i) = (show standard.N from j - i) := by
  rcases le_or_gt i j with h | h
  · have := mns_add (j := (show standard.N from j)) (i := (show standard.N from i)) (Nat.le_iff_lt_or_eq.mp h)
    have : i + (show ℕ from mns (show standard.N from j) (show standard.N from i)) = j := this
    change (show ℕ from mns (show standard.N from j) (show standard.N from i)) = j - i
    omega
  · rw [mns_lt (show (show standard.N from j) < (show standard.N from i) from h)]
    change 0 = j - i; omega

/-! ### Words -/

theorem cw_app (w z : List ℕ) : cw (w ++ z) = app (cw w) (cw z) := by
  induction w with
  | nil => exact (app_nil _).symm
  | cons a w h => rw [List.cons_append, cw, h, cw, app_cons]
theorem cw_len (w : List ℕ) : leng (cw w) = (show standard.N from w.length) := by
  induction w with
  | nil => exact leng_nil
  | cons a w h => rw [cw, leng_cons, h]; rfl
theorem ite_std {p : Prop} (i j : Decidable p) (a b : ℕ) : (@ite ℕ p i a b) = @ite ℕ p j a b := by congr
theorem wsh_std (a n : ℕ) (w : List ℕ) : wsh (show standard.N from a) (show standard.N from n) (cw w) = cw (w.map (LogicUnity.TrackA.Raw.sh a n)) := by
  induction w with
  | nil => exact wsh_nil _ _
  | cons b w h =>
    rw [cw, wsh_cons, h, List.map_cons, cw]
    exact congrArg (fun x => cons x _) (ite_std _ _ _ _)
theorem wjoin_std (a : ℕ) (w z : List ℕ) : wjoin (show standard.N from a) (cw w) (cw z) = cw (w ++ z.map (LogicUnity.TrackA.Raw.sh a w.length)) := by
  rw [wjoin, cw_len, wsh_std, cw_app]
theorem whi_std (w : List ℕ) : whi (cw w) = cw (LogicUnity.CrossRepo.BOPath.Above.Words.rise 4 w) := by
  induction w with
  | nil => exact whi_nil
  | cons b w h =>
    rw [cw, whi_cons, h, show LogicUnity.CrossRepo.BOPath.Above.Words.rise 4 (b :: w) = LogicUnity.CrossRepo.BOPath.Above.Words.high 4 b :: LogicUnity.CrossRepo.BOPath.Above.Words.rise 4 w from rfl, cw]
    refine congrArg (fun x => cons x _) ?_
    rw [show (thr : standard.N) = (show standard.N from (3 : ℕ)) from rfl, mns_std]
    exact ite_std _ _ _ _
theorem wtg_std (d : ℕ) (w : List ℕ) : wtg (show standard.N from d) (cw w) = cw (w.map (target d)) := by
  induction w with
  | nil => exact wtg_nil _
  | cons b w h =>
    rw [cw, wtg_cons, h, List.map_cons, cw]
    refine congrArg (fun x => cons x _) ?_
    rw [show (thr : standard.N) = (show standard.N from (3 : ℕ)) from rfl, mns_std]
    exact ite_std _ _ _ _
theorem cps_std (w : List ℕ) (k : ℕ) : cps (cw w) (show standard.N from k) = cw (LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.copies w k) := by
  induction k with
  | zero => exact cps_zero _
  | succ k h => exact (cps_succ _ _).trans (by rw [h]; exact wjoin_std 3 _ _)
theorem pwW_std (x : ONote) : pwW (cn x) = cw (powerWord x) := by
  induction x with
  | zero => exact pwW_zero
  | oadd e n a h k =>
    rw [cn_oadd, pwW_om, h, k, whi_std, show (show standard.N from n.natPred) + 1 = (show standard.N from (n : ℕ)) from PNat.natPred_add_one n]
    have := cps_std (0 :: LogicUnity.CrossRepo.BOPath.Above.Words.rise 4 (powerWord e)) n
    rw [cw] at this
    exact (congrArg (fun x => wjoin thr x _) this).trans (wjoin_std 3 _ _)
theorem dig_std (d i : ℕ) (f : NONote) : dig (show standard.N from d) (show standard.N from i) (cn f.val) = cw (digit d i f) := by rw [dig, pwW_std, wtg_std]; rfl
theorem digs_std (d i : ℕ) (s : Cnf) : digs (show standard.N from d) (show standard.N from i) (cs s) = cw (digits d i s) := by
  induction s generalizing i with
  | nil => exact digs_nil _ _
  | cons a s h =>
    obtain ⟨o, f⟩ := a
    rcases o with _ | a <;> rw [cs, digs_tm, dig_std] <;> exact (congrArg _ (h (i + 1))).trans (wjoin_std d _ _)

/-! ### tidy -/

theorem ldg_std (s : Cnf) : ldg (cs s) = ce (leading s) := by
  rcases s with _ | ⟨⟨_ | a, f⟩, s⟩
  · exact if_pos (.inl rfl)
  · exact if_pos (.inr (by simp [cs]))
  · rw [ldg, if_neg (by simp [cs]), cs, ato_tm, pd_succ]; rfl
theorem clp_std (n : ℕ) (p q : Expr) (c : Cnf) : clp (show standard.N from n) (ce p) (ce q) (cs c) = ce (collapse n p q c) := by
  have h : mv (show standard.N from n) (ce p) (ce q) (cs c) = ce (.move n p q c) := rfl
  rw [clp, ldg_std, h, cE_std, cE_std, collapse]
  cases cmpExpr (.move n p q c) q <;> cases cmpExpr (.move n p q c) (leading c) <;> rfl
mutual
  theorem tid_std : ∀ u : Expr, tid (ce u) = ce (tidy u)
    | .seed => tid_seed
    | .move n p q c => by rw [ce, tid_mv, tid_std p, tid_std q, tidl_std c, clp_std, tidy]
  theorem tidl_std : ∀ s : Cnf, tidl (cs s) = cs (tidySum s)
    | [] => tidl_nil
    | (none, f) :: s => by rw [cs, tidl_none, tidl_std s, tidySum, cs]
    | (some a, f) :: s => by rw [cs, tidl_some, tid_std a, tidl_std s, tidySum, cs]
end

/-! ### real -/

theorem rais_std (p : Mixed) (k : ℕ) : rais (cm p) (show standard.N from k) = cm (raises p k) := by
  induction k with
  | zero => exact rais_zero _
  | succ k h => exact (rais_succ _ _).trans (by rw [h]; rfl)
theorem cs_len (s : Cnf) : leng (cs s) = (show standard.N from s.length) := by
  induction s with
  | nil => exact leng_nil
  | cons a s h => obtain ⟨_ | a, f⟩ := a <;> rw [cs, tm, leng_cons, h] <;> rfl
mutual
  theorem rea_std : ∀ (u : Expr) (i : ℕ), rea (show standard.N from i) (ce u) = cm (realize i u)
    | .seed, i => rea_seed _
    | .move j p q c, i => by
      have h := digs_std c.length 0 c
      rw [ce, rea_mv, rea_std p j, rea_std q j, real_std c j, cs_len, mns_std, realize, ← rais_std, cm]
      exact congrArg (fun w => rais (mov _ _ _ w) _) h
  theorem real_std : ∀ (s : Cnf) (i : ℕ), real (show standard.N from i) (cs s) = cl (List.ofFn fun k : Fin s.length => cm (realizeKid i s k.val))
    | [], i => real_nil _
    | (none, f) :: s, i => by rw [cs, real_none, real_std s i]; simp only [List.length_cons, List.ofFn_succ, cl]; rfl
    | (some a, f) :: s, i => by rw [cs, real_some, rea_std a i, real_std s i]; simp only [List.length_cons, List.ofFn_succ, cl]; rfl
end

/-- **On ℕ the canonical source is the one of the chain.** -/
theorem can_std (p : Mixed) : can (cm p) = cm (canonical p) := by
  have h := cp_std p 0
  rw [can, show (0 : standard.N) = (show standard.N from (0 : ℕ)) from rfl, h, tid_std, rea_std]; rfl

end LogicUnity.CrossRepo.WeakBase.Std
