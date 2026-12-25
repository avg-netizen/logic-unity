import LogicUnity.CrossRepo.RoadWeakBaseExprCod
import LogicUnity.CrossRepo.RoadWeakBaseLoeStd
import LogicUnity.CrossRepo.RoadWeakBaseFinSourceStd

/-!
# WEAK BASE: what `neSent` says in ℕ

With the inductive type `Expr` of `PointerCoverExactCompare`: the seed, or ⟨n;p,q;s⟩, where s is a list of pairs of an expression (or none) and a notation below ε₀.
* `IsOrd E C`: the clauses of the order E of expressions and C of sums, word for word as in a definition by recursion. **`cmp_ord`**: the comparison `cmpExpr` satisfies them, for one C; **`ord_unique`**: two pairs (E, C) with these clauses are equal.
* `Ok i u`: no stage in u is below the stage around it, at the start i; each term of a sum has an expression; the sums are sorted.
* **`ne_std`**: `neSent` holds in ℕ iff no sequence of expressions u with `Ok 0 u` descends in `cmpExpr`. `ne_std'`: the same for every E with these clauses. `neSent_nat`: it is true.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.PointerCover.Stack RCA0

set_option autoImplicit false

/-! ### The order by its clauses -/

/-- First r; if this is ≡, then s. -/
def thn (r s : Ordering) : Ordering := match r with | .eq => s | r => r
/-- The entry p of u against v: below v, go on; else u is above. -/
def goP (r s : Ordering) : Ordering := match r with | .lt => s | _ => .gt
/-- The entry q of u against v: below v, go on; above v, u is above; if it is ≡ v, then u ≡ v for the empty sum, and u is above otherwise. -/
def goQ (r : Ordering) (c : Cnf) (s : Ordering) : Ordering := match r with | .lt => s | .eq => (match c with | [] => .eq | _ :: _ => .gt) | .gt => .gt

/-- **The clauses** of the order E of expressions and C of sums. The entry s of u against v is the sum s against the sum with the one pair (v,0). -/
structure IsOrd (E : Expr → Expr → Ordering) (C : Cnf → Cnf → Ordering) : Prop where
  ss : E .seed .seed = .eq
  sm : ∀ n p q s, E .seed (.move n p q s) = .lt
  ms : ∀ n p q s, E (.move n p q s) .seed = .gt
  mm : ∀ n p q s n' p' q' s', E (.move n p q s) (.move n' p' q' s') =
    if n < n' then goP (E p (.move n' p' q' s')) (goQ (E q (.move n' p' q' s')) s (C s [(some (.move n' p' q' s'), 0)]))
    else if n' < n then (goP (E p' (.move n p q s)) (goQ (E q' (.move n p q s)) s' (C s' [(some (.move n p q s), 0)]))).swap
    else match E p p' with
      | .lt => goQ (E q (.move n' p' q' s')) s (C s [(some (.move n' p' q' s'), 0)])
      | .gt => (goQ (E q' (.move n p q s)) s' (C s' [(some (.move n p q s), 0)])).swap
      | .eq => match E q q' with
        | .lt => C s [(some (.move n' p' q' s'), 0)]
        | .gt => (C s' [(some (.move n p q s), 0)]).swap
        | .eq => C s s'
  nn : C [] [] = .eq
  nc : ∀ x t, C [] (x :: t) = .lt
  cn : ∀ x t, C (x :: t) [] = .gt
  cc : ∀ o e t o' e' t', C ((o, e) :: t) ((o', e') :: t') = thn (cmpHead E o e o' e') (C t t')

theorem sel_goP (r s : Ordering) : sel r s .gt .gt = goP r s := by cases r <;> rfl
theorem sel_goQ (r s : Ordering) (c : Cnf) : sel r s (@ite _ (cs c = 0) (Classical.dec _) .eq .gt) .gt = goQ r c s := by
  cases r <;> cases c <;> simp [sel, goQ, cs_zero]
theorem s3_cs (n : ℕ) (p q : Expr) (s : Cnf) (v : Expr) : s3 (ce (.move n p q s)) (ce v) = cC (cs s) (cs [(some v, 0)]) := by
  have h := Wob.s3_bd (ce (.move n p q s)) (ce v)
  rw [h, ce, t3_mv]; rfl
theorem s2_cs (n : ℕ) (p q : Expr) (s : Cnf) (v : Expr) : s2 (ce (.move n p q s)) (ce v) = goQ (cE (ce q) (ce v)) s (cC (cs s) (cs [(some v, 0)])) := by
  have h := s3_cs n p q s v
  rw [← sel_goQ, ← h]
  simp only [s2, S2, s3, ce, t2_mv, t3_mv]
  congr
theorem s1_cs (n : ℕ) (p q : Expr) (s : Cnf) (v : Expr) : s1 (ce (.move n p q s)) (ce v) = goP (cE (ce p) (ce v)) (goQ (cE (ce q) (ce v)) s (cC (cs s) (cs [(some v, 0)]))) := by
  rw [← s2_cs n p q s v, ← sel_goP]
  simp only [s1, S1, s2, ce, t1_mv]

/-- The comparison of sums that belongs to `cmpExpr`. -/
noncomputable def cmpSum (s t : Cnf) : Ordering := cC (cs s) (cs t)
/-- **`cmpExpr` satisfies the clauses.** -/
theorem cmp_ord : IsOrd cmpExpr cmpSum where
  ss := by rw [← cE_std, cE_refl]
  sm n p q s := by rw [← cE_std, cE_def]; simp [SE, ce]
  ms n p q s := by rw [← cE_std, cE_def]; simp [SE, ce]
  mm n p q s n' p' q' s' := by
    simp only [← cE_std, cmpSum]
    rw [cE_ne (by simp [ce]) (by simp [ce]), s1_cs, s1_cs, s2_cs, s2_cs, s3_cs, s3_cs]
    simp only [ce, hd_mv, t1_mv, t2_mv, t3_mv]
    have o (a b : ℕ) : ((show standard.N from a) < (show standard.N from b)) ↔ a < b := Iff.rfl
    simp only [o]
    split_ifs
    · rfl
    · rfl
    · cases cE (ce p) (ce p') <;> cases cE (ce q) (ce q') <;> rfl
  nn := by simp only [cmpSum, cs]; exact cC_refl _
  nc x t := cC_zero (by rw [Ne, cs_zero]; simp)
  cn x t := cC_nil _ (by rw [Ne, cs_zero]; simp)
  cc o e t o' e' t' := by
    rw [cmpSum, cC_ne (by rw [Ne, cs_zero]; simp) (by rw [Ne, cs_zero]; simp), ST_std]
    have a (o : Option Expr) (e : NONote) (t : Cnf) : tl (cs ((o, e) :: t)) = cs t := by cases o <;> exact tl_tm _ _ _
    rw [a, a, cmpOptExp, cmpSum]
    cases cmpHead cmpExpr o e o' e' <;> rfl

theorem wt_pos (u : Expr) : 0 < u.wt := by cases u <;> simp [Expr.wt]
/-- **The clauses determine the order.** -/
theorem ord_unique {E E' : Expr → Expr → Ordering} {C C' : Cnf → Cnf → Ordering} (h : IsOrd E C) (h' : IsOrd E' C') : E = E' ∧ C = C' := by
  have key : ∀ M : ℕ, (∀ u v : Expr, u.wt + v.wt < M → E u v = E' u v) ∧ ∀ s t : Cnf, cnfWt s + cnfWt t < M → C s t = C' s t := by
    intro M
    induction M with
    | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ M ih =>
      obtain ⟨a, b⟩ := ih
      constructor
      · rintro (_ | ⟨n, p, q, s⟩) (_ | ⟨n', p', q', s'⟩) l
        · rw [h.ss, h'.ss]
        · rw [h.sm, h'.sm]
        · rw [h.ms, h'.ms]
        · have := wt_pos p; have := wt_pos q; have := wt_pos p'; have := wt_pos q'
          simp only [Expr.wt] at l
          rw [h.mm, h'.mm, a p, a q, a p', a q', a p p', a q q', b s s', b s [(some _, 0)], b s' [(some _, 0)]] <;> first | omega | (simp only [Expr.wt, cnfWt]; omega)
      · rintro (_ | ⟨⟨o, e⟩, t⟩) (_ | ⟨⟨o', e'⟩, t'⟩) l
        · rw [h.nn, h'.nn]
        · rw [h.nc, h'.nc]
        · rw [h.cn, h'.cn]
        · rw [h.cc, h'.cc]
          rcases o with _ | x <;> rcases o' with _ | y <;> simp only [cnfWt] at l <;> simp only [cmpHead]
          · rw [b t t' (by omega)]
          · rfl
          · rfl
          · rw [a x y (by omega), b t t' (by omega)]
  exact ⟨funext fun u => funext fun v => (key _).1 u v (Nat.lt_succ_self _), funext fun s => funext fun t => (key _).2 s t (Nat.lt_succ_self _)⟩

/-! ### The expressions -/

/-- No pair of the sum is below the next one. -/
def Srt : Cnf → Prop
  | [] => True
  | [_] => True
  | (o, e) :: (o', e') :: t => cmpOptExp o' e' o e ≠ .gt ∧ Srt ((o', e') :: t)
mutual
  /-- The stage of u is at least i, the stages inside u are at least that of u, and so on; all sums are sorted and have an expression in each pair. -/
  def Ok : ℕ → Expr → Prop
    | _, .seed => True
    | i, .move n p q s => i ≤ n ∧ Ok n p ∧ Ok n q ∧ OkS n s ∧ Srt s
  def OkS : ℕ → Cnf → Prop
    | _, [] => True
    | _, (none, _) :: _ => False
    | i, (some a, _) :: t => Ok i a ∧ OkS i t
end

theorem le_n {a b : ℕ} : (show standard.N from a) ≤ (show standard.N from b) ↔ a ≤ b := by
  rw [← not_lt, ← not_lt]; exact Iff.rfl
theorem go_cs : ∀ s : Cnf, Go (cs s) ↔ Srt s
  | [] => iff_of_true go_nil trivial
  | [(o, e)] => by
    refine iff_of_true ?_ trivial
    have n : NF (cn e.val) := (nf_std _).mpr ⟨e, rfl⟩
    cases o <;> exact go_iff.mpr (.inr ⟨by simp only [cs, op_tm, xp_tm, tl_tm], by simp only [cs, xp_tm]; exact n, .inl (by simp only [cs, tl_tm]), by simp only [cs, tl_tm]; exact go_nil⟩)
  | (o, e) :: (o', e') :: t => by
    have n : NF (cn e.val) := (nf_std _).mpr ⟨e, rfl⟩
    have w : cs ((o, e) :: (o', e') :: t) = tm (op (cs ((o, e) :: (o', e') :: t))) (cn e.val) (cs ((o', e') :: t)) := by cases o <;> simp only [cs, op_tm]
    have z : cs ((o, e) :: (o', e') :: t) ≠ 0 := by rw [Ne, cs_zero]; simp
    have z' : cs ((o', e') :: t) ≠ 0 := by rw [Ne, cs_zero]; simp
    have x : xp (cs ((o, e) :: (o', e') :: t)) = cn e.val := by rw [w, xp_tm]
    have y : tl (cs ((o, e) :: (o', e') :: t)) = cs ((o', e') :: t) := by rw [w, tl_tm]
    rw [go_iff, or_iff_right z, x, y, or_iff_right z', ST_std, go_cs ((o', e') :: t), Srt]
    exact ⟨fun h => h.2.2, fun h => ⟨w, n, h⟩⟩
mutual
  theorem hp_ce : ∀ (u : Expr) (i : ℕ), HP (show standard.N from i) (ce u) ↔ Ok i u
    | .seed, i => iff_of_true (hp_seed _) trivial
    | .move n p q s, i => by rw [ce, hp_mv, hp_ce p n, hp_ce q n, hs_cs s n, go_cs s, Ok]; exact and_congr le_n Iff.rfl
  theorem hs_cs : ∀ (s : Cnf) (i : ℕ), HS (show standard.N from i) (cs s) ↔ OkS i s
    | [], i => iff_of_true (hs_nil _) trivial
    | (none, e) :: t, i => iff_of_false (fun h => (hs_tm.mp h).1 rfl) id
    | (some a, e) :: t, i => by rw [cs, hs_tm, pd_succ, hp_ce a i, hs_cs t i, OkS]; exact and_iff_right (succ_ne_zero _)
end
/-- Each expression of the model ℕ is the code of one. -/
theorem hp_ex_ce (x : ℕ) : (∀ i : standard.N, HP i (show standard.N from x) → ∃ u, ce u = x) ∧ ∀ i : standard.N, HS i (show standard.N from x) → Go (show standard.N from x) → ∃ s, cs s = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    refine ⟨fun i h => ?_, fun i h g => ?_⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨.seed, x0.symm⟩
      · obtain ⟨e, -, a, b, c, d⟩ := (hp_iff.mp h).resolve_left x0
        obtain ⟨p, hp⟩ := (ih _ (t1_lt x0)).1 _ a
        obtain ⟨q, hq⟩ := (ih _ (t2_lt x0)).1 _ b
        obtain ⟨s, hs⟩ := (ih _ (t3_lt x0)).2 _ c d
        exact ⟨.move (hd (show standard.N from x)) p q s, by rw [ce, hp, hq, hs]; exact e.symm⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨[], x0.symm⟩
      · obtain ⟨o, a, b⟩ := (hs_iff.mp h).resolve_left x0
        obtain ⟨e, n, -, g'⟩ := (go_iff.mp g).resolve_left x0
        obtain ⟨u, hu⟩ := (ih _ (ato_lt x0)).1 _ a
        obtain ⟨s, hs⟩ := (ih _ (tl_lt x0)).2 _ b g'
        obtain ⟨f, hf⟩ := (nf_std _).mp n
        exact ⟨(some u, f) :: s, by rw [cs, hu, hs, hf, ato, pd_add o]; exact e.symm⟩

/-- **What `neSent` says in ℕ.** -/
theorem ne_std : Tru standard Uni.neSent ↔ ¬ ∃ f : ℕ → Expr, (∀ n, Ok 0 (f n)) ∧ ∀ n, cmpExpr (f (n + 1)) (f n) = .lt := by
  rw [Uni.tru_neSent]
  refine not_congr ⟨fun ⟨F, f, p, r⟩ => ?_, fun ⟨g, p, r⟩ => ?_⟩
  · choose g e using fun n : ℕ => (hp_ex_ce _).1 _ (p n)
    exact ⟨g, fun n => (hp_ce _ 0).mp (by rw [e]; exact p n), fun n => by rw [← cE_std, e, e]; exact r n⟩
  · have f : IsFun (𝔐 := standard) (relSet fun (x : ℕ) y => y = ce (g x)) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (n : ℕ) : f.val n = ce (g n) := f.val_eq.mpr (mem_relSet.mpr rfl)
    exact ⟨_, f, fun n => by rw [v]; exact (hp_ce _ 0).mpr (p n), fun n => by
      have b : f.val (n + 1) = ce (g (Nat.succ n)) := v (Nat.succ n)
      rw [b, v n, cE_std]; exact r n⟩
/-- The same with an order that is given by the clauses only. -/
theorem ne_std' {E : Expr → Expr → Ordering} {C : Cnf → Cnf → Ordering} (h : IsOrd E C) : Tru standard Uni.neSent ↔ ¬ ∃ f : ℕ → Expr, (∀ n, Ok 0 (f n)) ∧ ∀ n, E (f (n + 1)) (f n) = .lt := by
  rw [(ord_unique h cmp_ord).1]; exact ne_std
/-- `neSent` is true in ℕ. -/
theorem neSent_nat : Tru standard Uni.neSent := (Uni.tru_neSent _).mpr (Uni.nd_ne_model.mp (Uni.nd_of_gf ((Uni.tru_gfSent _).mp Uni.gfSent_nat)))

end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.cmp_ord
#print axioms LogicUnity.CrossRepo.WeakBase.Std.ord_unique
#print axioms LogicUnity.CrossRepo.WeakBase.Std.ne_std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.neSent_nat
