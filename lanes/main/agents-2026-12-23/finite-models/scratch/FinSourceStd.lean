import FinSource
import FinStd

/-!
# WEAK BASE, finite objects: on ℕ the coded functions on notations, scripts and sources are those of the chain

`cz`, `cw`, `cl`, `cm`: codes of scripts, words, lists, sources (`Mixed`). `cn_add`, `cn_mul`; `lv_std`, `sl_std`, `sn_std`, `cf_std`, `proc_std`, `rd_std`; `sadd_std`, `smul_std`, `sm_std`;
**`cp_std`**: `cp n (cm p)` is the code of `p.toExpr n`; **`sh_std`**: `sh (cm p)` is the code of `p.shape`; `sLt_std`: `sLt` is the comparison `Mixed.cmp`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.GeminiFiniteProofL1
open RoadFiniteProof

set_option autoImplicit false

/-! ### Notations -/

theorem cn_oadd (e : ONote) (n : ℕ+) (a : ONote) : cn (.oadd e n a) = om (cn e) (show standard.N from n.natPred) (cn a) := by
  have : (show standard.N from (n : ℕ)) = (show standard.N from n.natPred) + 1 := (PNat.natPred_add_one n).symm
  rw [cn, om, this]
theorem cn_aux (e : ONote) (n : ℕ+) (x : ONote) : cn (ONote.addAux e n x) = ins (cn e) (show standard.N from n.natPred) (cn x) := by
  cases x with
  | zero => rw [Nota.aux_zero, cn_oadd]; exact (if_pos rfl).symm
  | oadd f m b =>
    have h : cN (cn e) (cn f) = e.cmp f := cN_cmp e f
    have k : ins (cn e) (show standard.N from n.natPred) (cn (.oadd f m b)) = sel (e.cmp f) (cn (.oadd f m b)) (om (cn e) ((show standard.N from n.natPred) + (show standard.N from m.natPred) + 1) (cn b))
        (om (cn e) (show standard.N from n.natPred) (cn (.oadd f m b))) := by
      rw [cn_oadd f, ins, if_neg (om_ne _ _ _), ex_om, co_om, re_om, h]
    rw [k]
    rcases Nota.tri e f with l | rfl | l
    · rw [Nota.aux_lt l, show e.cmp f = .lt from l]; rfl
    · rw [Nota.aux_eq, Nota.cmp_refl, cn_oadd]
      refine congrArg (fun z => om (cn e) z (cn b)) ?_
      change (n + m).natPred = n.natPred + m.natPred + 1
      have := PNat.natPred_add_one (n + m); have := PNat.natPred_add_one n; have := PNat.natPred_add_one m; have := PNat.add_coe n m
      omega
    · rw [Nota.aux_gt l, Nota.cmp_swap f e, show f.cmp e = .lt from l, cn_oadd]; rfl
theorem cn_add (a b : ONote) : cn (a + b) = ad (cn a) (cn b) := by
  induction a with
  | zero => exact (ad_zero _).symm
  | oadd e n a _ h => rw [Nota.oadd_add, cn_aux, h, cn_oadd, ad_om]
theorem cn_eq_zero (a : ONote) : cn a = 0 ↔ a = 0 := by
  cases a with
  | zero => exact iff_of_true rfl rfl
  | oadd => exact iff_of_false (cons_ne _ _) (by rintro ⟨⟩)
theorem cn_mul (a f : ONote) : cn (a * Nota.pw f) = mp (cn a) (cn f) := by
  cases a with
  | zero => rw [show (.zero : ONote) = 0 from rfl, Nota.zero_mul]; exact (if_pos rfl).symm
  | oadd e n a =>
    rw [mp, if_neg (by rw [cn_oadd]; exact om_ne _ _ _)]
    by_cases h : f = 0
    · subst h; rw [Nota.mul_one, if_pos (show cn 0 = 0 from rfl)]
    · rw [if_neg (mt (cn_eq_zero f).mp h), Nota.mul_pw _ _ _ h, Nota.pw, cn_oadd, cn_oadd, ex_om, cn_add]; rfl

/-! ### Scripts -/

/-- The code of a script. -/
def cz : Script → standard.N
  | .nil => 0
  | .say p => say (show standard.N from p)
  | .seq s t => seq (cz s) (cz t)
  | .loop s a => loop (cz s) (cz a)
/-- The code of a list of codes, of a word. -/
def cl : List standard.N → standard.N
  | [] => 0
  | a :: l => cons a (cl l)
def cw : List ℕ → standard.N
  | [] => 0
  | p :: w => cons (show standard.N from p) (cw w)

theorem lv_std (t : Script) : lv (cz t) ≠ 0 ↔ t.live = true := by
  induction t with
  | nil => simp [cz, Script.live]
  | say p => simp only [cz, lv_say, Script.live, iff_true]; exact one_ne
  | seq s t h k => rw [cz, lv_seq, h, k, Script.live, Bool.or_eq_true]
  | loop s a h _ => rw [cz, lv_loop, h, Script.live]
theorem lv_std' (t : Script) : lv (cz t) = 0 ↔ t.live = false := by
  have := lv_std t; by_cases h : lv (cz t) = 0 <;> cases k : t.live <;> simp_all
theorem sl_std (i : ℕ) (t : Script) : sl (show standard.N from i) (cz t) = cz (t.select i true) := by
  induction t with
  | nil => exact sl_nil _
  | say p =>
    rw [cz, sl_say, Script.select]
    by_cases h : p = i
    · subst h; simp [cz]
    · rw [if_neg (show ¬ (show standard.N from p) = (show standard.N from i) from h), if_neg (by simp [h])]; rfl
  | seq s t h k => rw [cz, sl_seq, h, k]; rfl
  | loop s a h _ => rw [cz, sl_loop, h]; rfl
theorem sn_std (i : ℕ) (t : Script) : sn (show standard.N from i) (cz t) = cz (t.select i false) := by
  induction t with
  | nil => exact sn_nil _
  | say p =>
    rw [cz, sn_say, Script.select]
    by_cases h : p = i
    · subst h; simp [cz]
    · rw [if_neg (show ¬ (show standard.N from p) = (show standard.N from i) from h), if_pos (by simp [h])]; rfl
  | seq s t h k => rw [cz, sn_seq, h, k]; rfl
  | loop s a h _ => rw [cz, sn_loop, h]; rfl
theorem cf_std (t : Script) : cf (cz t) = cn (cnf t).val := by
  induction t with
  | nil => exact cf_nil
  | say p => rw [cz, cf_say, cnf, Nota.one_val, Nota.pw, cn_oadd]; rfl
  | seq s t h k => rw [cz, cf_seq, h, k, cnf, Nota.add_val, cn_add]
  | loop s a h k => rw [cz, cf_loop, h, k, cnf, Nota.mul_val, Nota.pow_val, cn_mul]

theorem proc_std (i : ℕ) (t x : Script) : proc (show standard.N from i) (cz x) (cz t) = cz (Script.process i x t) := by
  induction t generalizing x with
  | nil => exact proc_nil _ _
  | say p =>
    rw [cz, proc_say, Script.process]
    by_cases h : p = i
    · rw [if_pos (show (show standard.N from p) = (show standard.N from i) from h), if_pos h]; rfl
    · rw [if_neg (show ¬ (show standard.N from p) = (show standard.N from i) from h), if_neg h]; rfl
  | seq s t h k => rw [cz, proc_seq, h, k, Script.process]
  | loop s a h _ =>
    rw [cz, proc_loop, Script.process]
    cases e : a.live
    · rw [if_pos ((lv_std' a).mpr e), h]; rfl
    · rw [if_neg ((lv_std a).mpr e), sl_std, sn_std]
      cases f : (s.select i true).live
      · rw [if_pos ((lv_std' _).mpr f)]; simp [cz, f]
      · rw [if_neg ((lv_std _).mpr f)]; simp [cz, f]
theorem rd_std (w : List ℕ) (i : ℕ) : rd (show standard.N from i) (cw w) = cz (Script.read i w) := by
  induction w generalizing i with
  | nil => exact rd_nil _
  | cons p w h =>
    have := h (i + 1)
    rw [cw, rd_cons, Script.read]
    exact (congrArg _ this).trans (proc_std i _ (.say p))

/-! ### Lists -/

theorem leng_std (l : List standard.N) : leng (cl l) = (show standard.N from l.length) := by
  induction l with
  | nil => exact leng_nil
  | cons a l h => rw [cl, leng_cons, h]; rfl
theorem nth_std (l : List standard.N) (i : ℕ) (h : i < l.length) : nth (cl l) (show standard.N from i) = l[i] := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a l ih =>
    cases i with
    | zero => exact nth_zero _ _
    | succ i => exact (nth_succ _ _ _).trans (ih i (Nat.lt_of_succ_lt_succ h))

/-! ### Sums -/

theorem ST_std (o o' : Option Expr) (e f : NONote) (t s : Cnf) : ST cE (cs ((o, e) :: t)) (cs ((o', f) :: s)) = cmpOptExp o e o' f := by
  rcases o with _ | a <;> rcases o' with _ | b <;> simp only [ST, cs, op_tm, ato_tm, xp_tm, pd_succ, RCA0.succ_ne_zero, if_false, if_true, cN_std, cE_std, cmpOptExp, cmpHead]
  cases cmpExpr a b <;> rfl
theorem son_std (o : Option Expr) (e : NONote) (s x : Cnf) : son (cs x) (cs ((o, e) :: s)) = cs (cnfAddOnto o e ((o, e) :: s) x) := by
  induction x with
  | nil => exact son_zero _
  | cons a x h =>
    obtain ⟨o', f⟩ := a
    have S := ST_std o' o f e x s
    rw [cnfAddOnto]
    rcases o' with _ | a <;> rw [cs] at S ⊢ <;> rw [son_tm, S, h]
    · cases cmpOptExp none f o e <;> rfl
    · cases cmpOptExp (some a) f o e <;> rfl
theorem sadd_std (x y : Cnf) : sadd (cs x) (cs y) = cs (cnfAdd x y) := by
  rcases y with _ | ⟨⟨o, e⟩, s⟩
  · exact sadd_nil _
  · rw [sadd_cons (by rw [Ne, cs_zero]; simp), son_std]; rfl
theorem smul_std (x : Cnf) (f : NONote) : smul (cs x) (cn f.val) = cs (cnfMulPow x f) := by
  rcases x with _ | ⟨⟨o, e⟩, s⟩
  · exact smul_nil _
  · rw [cnfMulPow]
    by_cases h : (0 : NONote) < f
    · have h' : cn f.val ≠ 0 := fun k => (cn_zero f).mp k h
      rw [if_pos h]
      rcases o with _ | a <;> rw [cs, smul_pos h', ← cn_add] <;> rfl
    · rw [if_neg h, (cn_zero f).mpr h, smul_zero']

theorem sm_std (d : ℕ) (kids : Fin d → Expr) (s : Script) : sm (cl (List.ofFn fun i => ce (kids i))) (cz s) = cs (scriptToCnf d kids s) := by
  induction s with
  | nil => exact sm_nil _
  | say p =>
    rw [cz, sm_say, leng_std, List.length_ofFn, scriptToCnf]
    by_cases h : p < d
    · rw [if_pos (show (show standard.N from p) < (show standard.N from d) from h), dif_pos h, nth_std _ p (by simpa using h)]
      simp only [List.getElem_ofFn, cs]; rfl
    · rw [if_neg (show ¬ (show standard.N from p) < (show standard.N from d) from h), dif_neg h]; rfl
  | seq s t h k => rw [cz, sm_seq, h, k, sadd_std]; rfl
  | loop s a h _ => rw [cz, sm_loop, h, cf_std, smul_std]; rfl

/-! ### Sources -/

/-- The code of a source. -/
def cm : Mixed → standard.N
  | .seed => 0
  | .raise t => rai (cm t)
  | .move p q _ kids w => mov (cm p) (cm q) (cl (List.ofFn fun i => cm (kids i))) (cw w)

theorem cpl_std (n : standard.N) (l : List standard.N) : cpl n (cl l) = cl (l.map (cp n)) := by
  induction l with
  | nil => exact cpl_nil _
  | cons a l h => rw [cl, cpl_cons, h]; rfl
theorem shl_std (l : List standard.N) : shl (cl l) = cl (l.map sh) := by
  induction l with
  | nil => exact shl_nil
  | cons a l h => rw [cl, shl_cons, h]; rfl

/-- **On ℕ the expression of a source is the one of the chain.** -/
theorem cp_std (p : Mixed) (n : ℕ) : cp (show standard.N from n) (cm p) = ce (p.toExpr n) := by
  induction p generalizing n with
  | seed => exact cp_seed _
  | raise t h => rw [cm, cp_rai]; exact h (n + 1)
  | move p q d kids w hp hq hk =>
    rw [cm, cp_mov, hp, hq, cpl_std, List.map_ofFn, leng_std, List.length_ofFn, rd_std]
    have : (cp (show standard.N from n) ∘ fun i => cm (kids i)) = fun i => ce ((kids i).toExpr n) := funext fun i => hk i n
    rw [this, sm_std]; rfl

theorem sA_std (d : ℕ) (T : Fin d → Four) (s : Script) : ∀ b : Bool, sA (if b then cl (List.ofFn fun i => cd (T i)) else 0) (cz s) =
    cd (Four.plug (expand (Diagram.fill (.atom 0) T 0) (if b then symbols d (Diagram.fill (.atom 0) T) else fun _ => (1, Diagram.fill (.atom 0) T 0)) s)) := by
  induction s with
  | nil => intro b; exact sA_nil _
  | say p =>
    rintro (_ | _)
    · exact sA_say' _
    · simp only [if_true]
      rw [cz, sA_say, leng_std, List.length_ofFn, expand, symbols]
      by_cases h : p < d
      · rw [if_pos (show (show standard.N from p) < (show standard.N from d) from h), nth_std _ p (by simpa using h), if_pos h]
        simp only [List.getElem_ofFn, Four.plug, Diagram.fill, dif_pos h]; rfl
      · rw [if_neg (show ¬ (show standard.N from p) < (show standard.N from d) from h), if_neg h]; rfl
  | seq s t h k => intro b; rw [cz, sA_seq, h, k]; rfl
  | loop s a h k =>
    intro b
    rw [cz, sA_loop, expand]
    cases e : s.live
    · rw [if_pos ((lv_std' s).mpr e)]; rfl
    · rw [if_neg ((lv_std s).mpr e), h]
      have := k false
      simp only [Bool.false_eq_true, if_false] at this
      rw [this]; rfl

/-- **On ℕ the tree of a source is the one of the chain.** -/
theorem sh_std (p : Mixed) : sh (cm p) = cd p.shape := by
  induction p with
  | seed => exact sh_seed
  | raise t h => rw [cm, sh_rai, h]; rfl
  | move p q d kids w hp hq hk =>
    rw [cm, sh_mov, hp, hq, shl_std, List.map_ofFn, leng_std, List.length_ofFn, rd_std]
    have : (sh ∘ fun i => cm (kids i)) = fun i => cd (kids i).shape := funext hk
    rw [this]
    have := sA_std d (fun i => (kids i).shape) (Script.read d w) true
    simp only [if_true] at this
    rw [this]; rfl

/-- **On ℕ the order of sources is the one of the chain.** -/
theorem sLt_std (p q : Mixed) : sLt (cm p) (cm q) ↔ p.cmp q = .lt := by
  have h (p : Mixed) := cp_std p 0
  unfold sLt
  rw [show (0 : standard.N) = (show standard.N from (0 : ℕ)) from rfl, h, h, cE_std]; rfl

end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.cp_std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.sh_std
