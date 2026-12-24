import FinOrd
import LogicUnity.CrossRepo.RoadFiniteProofAudNota

/-!
# WEAK BASE, finite objects: on ℕ the coded comparator is the comparator of the chain

`cn`, `ce`, `cs`: the codes of notations, expressions and sums of the chain in Lean. `cE_std`: the comparison of the codes in the model ℕ is `cmpExpr`; `cC_std`: `cmpCnf`; `cN_std`: the comparison of notations.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.GeminiFiniteProofL1

set_option autoImplicit false

/-- The code of a notation. -/
def cn : ONote → standard.N
  | .zero => 0
  | .oadd e n a => cons (cn e) (cons (show standard.N from (n : ℕ)) (cn a))

mutual
  /-- The code of an expression. -/
  def ce : Expr → standard.N
    | .seed => 0
    | .move n p q c => mv (show standard.N from n) (ce p) (ce q) (cs c)
  /-- The code of a sum. -/
  def cs : Cnf → standard.N
    | [] => 0
    | (none, e) :: t => tm 0 (cn e.val) (cs t)
    | (some a, e) :: t => tm (ce a + 1) (cn e.val) (cs t)
end

theorem cO_std (n m : ℕ) : cO (𝔐 := standard) n m = cmp n m := by
  rcases lt_trichotomy n m with h | h | h
  · rw [cmp_eq_lt_iff n m |>.mpr h]; exact cO_lt.mpr h
  · rw [cmp_eq_eq_iff n m |>.mpr h]; exact cO_eq.mpr h
  · rw [cmp_eq_gt_iff n m |>.mpr h]; exact cO_gt.mpr h

theorem cN_cmp : ∀ a b : ONote, cN (cn a) (cn b) = a.cmp b
  | .zero, .zero => by rw [cN_def]; simp [cn, ONote.cmp]
  | .zero, .oadd _ _ _ => by rw [cN_def]; simp [cn, ONote.cmp]
  | .oadd _ _ _, .zero => by rw [cN_def]; simp [cn, ONote.cmp]
  | .oadd e n a, .oadd f m b => by
    rw [cN_def]
    simp only [cn, cons_ne, if_false, hd_cons, tl_cons]
    rw [cN_cmp e f, cN_cmp a b, cO_std, ONote.cmp]
    cases e.cmp f <;> cases cmp (n : ℕ) (m : ℕ) <;> rfl

theorem cN_std (a b : NONote) : cN (cn a.val) (cn b.val) = cmpNONote a b := by
  rw [cN_cmp]
  cases h : a.val.cmp b.val
  · exact ((cmpNONote_lt_iff a b).mpr ((RoadFiniteProof.Nota.lt_iff a b).mpr h)).symm
  · exact ((cmpNONote_eq_iff a b).mpr (Subtype.ext (RoadFiniteProof.Nota.eq_of h))).symm
  · refine ((cmpNONote_gt_iff a b).mpr ((RoadFiniteProof.Nota.lt_iff b a).mpr ?_)).symm
    change b.val.cmp a.val = _
    rw [RoadFiniteProof.Nota.cmp_swap, h]; rfl

theorem cn_zero (e : NONote) : cn e.val = 0 ↔ ¬ (0 : NONote) < e := by
  have h := cN_std 0 e
  have k : cn (0 : NONote).val = 0 := rfl
  rw [k] at h
  rw [← cmpNONote_lt_iff, ← h]
  rcases cN_zero (cn e.val) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> simp [b]

theorem cs_zero (c : Cnf) : cs c = 0 ↔ c = [] := by
  rcases c with _ | ⟨⟨_ | a, e⟩, t⟩ <;> simp [cs]

theorem cmp_std : ∀ M : ℕ, (∀ u v : Expr, u.wt + v.wt < M → cE (ce u) (ce v) = cmpExpr u v) ∧ (∀ c d : Cnf, cnfWt c + cnfWt d < M → cC (cs c) (cs d) = cmpCnf c d)
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | M + 1 => by
    obtain ⟨ihE, ihC⟩ := cmp_std M
    have wp (n p q c) : p.wt < (Expr.move n p q c).wt ∧ q.wt < (Expr.move n p q c).wt ∧ cnfWt c < (Expr.move n p q c).wt := by
      have := expr_wt_pos p; have := expr_wt_pos q; simp only [Expr.wt]; omega
    -- the scans
    have S3s (n p q c) (v : Expr) (h : cnfWt c + v.wt < M) : S3 cE (ce (.move n p q c)) (ce v) = scan3 c v := by
      simp only [S3, ce, t3_mv, scan3]
      rcases c with _ | ⟨⟨_ | a, e⟩, t⟩
      · simp [cs, cmpCnfExpr_nil]
      · simp [cs, cmpCnfExpr_none]
      · have ha : a.wt + v.wt < M := by simp only [cnfWt] at h; omega
        simp only [cs, tm_ne, op_tm, ato_tm, xp_tm, tl_tm, pd_succ, RCA0.succ_ne_zero, or_self, if_false, ihE a v ha, cmpCnfExpr_some, cn_zero, cs_zero]
        cases cmpExpr a v
        · rfl
        · by_cases h0 : (0 : NONote) < e <;> cases t <;> simp [h0]
        · rfl
    have S2s (n p q c) (v : Expr) (h : cnfWt c + v.wt < M) (h2 : q.wt + v.wt < M) : S2 cE (ce (.move n p q c)) (ce v) = scan2 q c v := by
      simp only [S2, S3s n p q c v h, scan2]
      simp only [ce, t2_mv, t3_mv, ihE q v h2, cs_zero, scan3]
      cases cmpExpr q v <;> cases c <;> simp [cnfIsNilOrd]
    have S1s (n p q c) (v : Expr) (h : cnfWt c + v.wt < M) (h2 : q.wt + v.wt < M) (h1 : p.wt + v.wt < M) : S1 cE (ce (.move n p q c)) (ce v) = scan1 p q c v := by
      simp only [S1, S2s n p q c v h h2, scan1]
      simp only [ce, t1_mv, ihE p v h1]
      cases cmpExpr p v <;> rfl
    constructor
    · intro u v h
      cases u with
      | seed => cases v with
        | seed => exact cE_refl _
        | move => rw [cE_def, cmpExpr_seed_move]; simp [SE, ce]
      | move n p q c => cases v with
        | seed => rw [cE_def, cmpExpr_move_seed]; simp [SE, ce]
        | move n' p' q' c' =>
          obtain ⟨a1, a2, a3⟩ := wp n p q c
          obtain ⟨b1, b2, b3⟩ := wp n' p' q' c'
          rw [cE_ne (by simp [ce]) (by simp [ce]), cmpExpr_move_move_scan]
          simp only [s1, s2, s3]
          rw [S1s n p q c (.move n' p' q' c') (by omega) (by omega) (by omega), S1s n' p' q' c' (.move n p q c) (by omega) (by omega) (by omega),
            S2s n p q c (.move n' p' q' c') (by omega) (by omega), S2s n' p' q' c' (.move n p q c) (by omega) (by omega),
            S3s n p q c (.move n' p' q' c') (by omega), S3s n' p' q' c' (.move n p q c) (by omega)]
          simp only [ce, hd_mv, t1_mv, t2_mv, t3_mv]
          rw [ihE p p' (by omega), ihE q q' (by omega), ihC c c' (by omega)]
          have l (a b : ℕ) : (LT.lt (α := standard.N) a b) ↔ a < b := Iff.rfl
          by_cases h1 : n < n'
          · rw [if_pos ((l _ _).mpr h1), if_pos h1]
          · rw [if_neg (mt (l _ _).mp h1), if_neg h1]
            by_cases h2 : n' < n
            · rw [if_pos ((l _ _).mpr h2), if_pos h2]
            · rw [if_neg (mt (l _ _).mp h2), if_neg h2]
              cases cmpExpr p p' <;> cases cmpExpr q q' <;> rfl
    · intro c d h
      rw [cC_def]
      rcases c with _ | ⟨⟨o, e⟩, t⟩
      · rcases d with _ | ⟨⟨_ | b, f⟩, s⟩ <;> simp [SC, cs, cmpCnf_nil_nil, cmpCnf_nil_cons]
      rcases d with _ | ⟨⟨o', f⟩, s⟩
      · cases o <;> simp [SC, cs, cmpCnf_cons_nil]
      rw [cmpCnf_cons_cons]
      have ht : cnfWt t + cnfWt s < M := by cases o <;> cases o' <;> simp only [cnfWt] at h <;> omega
      have key : ∀ o o' : Option Expr, (∀ a b, o = some a → o' = some b → a.wt + b.wt < M) → SC cE cC (cs ((o, e) :: t)) (cs ((o', f) :: s)) = match cmpHead cmpExpr o e o' f with | .eq => cmpCnf t s | r => r := by
        intro o o' H
        rcases o with _ | a <;> rcases o' with _ | b <;>
          simp only [SC, ST, cs, tm_ne, op_tm, ato_tm, xp_tm, tl_tm, pd_succ, RCA0.succ_ne_zero, if_false, if_true, cN_std, ihC t s ht, cmpHead]
        · cases cmpNONote e f <;> rfl
        · rfl
        · rfl
        · rw [ihE a b (H a b rfl rfl)]; cases cmpExpr a b <;> cases cmpNONote e f <;> rfl
      exact key o o' fun a b ha hb => by subst ha; subst hb; simp only [cnfWt] at h; omega

/-- **On ℕ the comparator of the model is the comparator of the chain.** -/
theorem cE_std (u v : Expr) : cE (ce u) (ce v) = cmpExpr u v := (cmp_std _).1 u v (Nat.lt_succ_self _)
theorem cC_std (c d : Cnf) : cC (cs c) (cs d) = cmpCnf c d := (cmp_std _).2 c d (Nat.lt_succ_self _)

end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.cE_std
