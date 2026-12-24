import LogicUnity.CrossRepo.RoadWeakBaseLopNot

/-!
# WEAK BASE, from the canonical codes back to Kruskal's theorem, part 1: insertion into sums, and the raise on expressions

In every model of RCA₀, for the comparators `cE` of expressions and `cC` of sums:
* `ins d s`: the term d is put into the sum s before the first smaller term. **`ins_cmp`**: this keeps the comparison of the sums. **`insL_lt`**: finitely many terms below d put into s give less than d put into s.
* `Bd s u`: s is below the sum with the single atom u. `bd_ins`: this can be read off the atoms.
* `lfe u`, `lfs s`: all stages are raised by one. **`lf_cmp`**: this keeps the comparisons; **`le_lfe`**: u ≤ lfe u.
* Insertion and raise keep "printable and sorted" (`hs_ins`, `go_ins`, `hp_lf`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Wob
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z d e s t v w : 𝔐.N}
open RCA0

set_option autoImplicit false

/-! ### Insertion -/

/-- The comparison of two terms. -/
noncomputable def cT (d e : 𝔐.N) : Ordering := ST cE (cons d 0) (cons e 0)
theorem ofn_cT : OFn fun v : Fin 2 → 𝔐.N => cT (v 0) (v 1) := ofn_ST.app2 (Fn.cons (.var 0) (.const 0)) (Fn.cons (.var 1) (.const 0))
theorem ST_cT (x y : 𝔐.N) : ST cE x y = cT (hd x) (hd y) := ST_congr (by rw [hd_cons]) (by rw [hd_cons])
theorem cT_T3 (x y z : 𝔐.N) : T3 (cT x y) (cT y z) (cT x z) := ST_T3 _ _ _
theorem cT_swap (x y : 𝔐.N) : cT x y = (cT y x).swap := ST_swap _ _
theorem cT_refl (x : 𝔐.N) : cT x x = .eq := ST_refl _
attribute [irreducible] cT
theorem cC_nn (h : s ≠ 0) (k : t ≠ 0) : cC s t = sel (cT (hd s) (hd t)) .lt (cC (tl s) (tl t)) .gt := by rw [cC_ne h k, ST_cT]
theorem cC_cons (d e s t : 𝔐.N) : cC (cons d s) (cons e t) = sel (cT d e) .lt (cC s t) .gt := by
  rw [cC_nn (cons_ne _ _) (cons_ne _ _), hd_cons, hd_cons, tl_cons, tl_cons]

open Classical in
theorem ins_ex : ∃ I : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => I (v 0) (v 1)) ∧
    ∀ d s, I d s = if s = 0 then cons d 0 else if cT d (hd s) = .gt then cons d s else cons (hd s) (I d (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun d s w => if s = 0 then cons d 0 else if cT d (hd s) = .gt then cons d s else cons (hd s) (ent w (pair d (tl s)))) (by odd [OFn.sig, ofn_cT.app2])
  refine ⟨F, hF, fun d s => ?_⟩
  obtain ⟨w, h, val⟩ := e d s
  rw [h]
  by_cases s0 : s = 0
  · rw [if_pos s0, if_pos s0]
  · rw [if_neg s0, if_neg s0, val _ _ (add_lt_add_right (tl_lt s0) d)]
/-- **The term d is put into the sum s**, before the first smaller term. -/
noncomputable def ins (d s : 𝔐.N) : 𝔐.N := ins_ex.choose d s
theorem fn_ins : Fn fun v : Fin 2 → 𝔐.N => ins (v 0) (v 1) := ins_ex.choose_spec.1
@[simp] theorem ins_nil (d : 𝔐.N) : ins d 0 = cons d 0 := by rw [ins, ins_ex.choose_spec.2, if_pos rfl]
theorem ins_gt (h : s ≠ 0) (k : cT d (hd s) = .gt) : ins d s = cons d s := by rw [ins, ins_ex.choose_spec.2, if_neg h, if_pos k]
theorem ins_le (h : s ≠ 0) (k : cT d (hd s) ≠ .gt) : ins d s = cons (hd s) (ins d (tl s)) := by rw [ins, ins_ex.choose_spec.2, if_neg h, if_neg k]; rfl
theorem ins_ne (d s : 𝔐.N) : ins d s ≠ 0 := by
  by_cases h : s = 0
  · rw [h, ins_nil]; exact cons_ne _ _
  by_cases k : cT d (hd s) = .gt
  · rw [ins_gt h k]; exact cons_ne _ _
  · rw [ins_le h k]; exact cons_ne _ _
/-- The first term afterwards is ≥ d. -/
theorem ins_hd (d s : 𝔐.N) : cT d (hd (ins d s)) ≠ .gt := by
  by_cases h : s = 0
  · rw [h, ins_nil, hd_cons, cT_refl]; simp
  by_cases k : cT d (hd s) = .gt
  · rw [ins_gt h k, hd_cons, cT_refl]; simp
  · rwa [ins_le h k, hd_cons]

/-- **Insertion keeps the comparison.** -/
theorem ins_cmp (d s t : 𝔐.N) : cC (ins d s) (ins d t) = cC s t := by
  have zero {t : 𝔐.N} (ht : t ≠ 0) (ih : cC (ins d 0) (ins d (tl t)) ≠ .gt) : cC (ins d 0) (ins d t) = .lt := by
    by_cases k : cT d (hd t) = .gt
    · rw [ins_gt ht k, ins_nil, cC_cons, cT_refl, cC_zero ht]; rfl
    · rw [ins_le ht k, ins_nil, cC_cons, cC_zero (ins_ne _ _)]; revert k; cases cT d (hd t) <;> simp
  have zle (t : 𝔐.N) : cC (ins d 0) (ins d t) ≠ .gt := by
    refine strong1 (R := fun t => cC (ins d 0) (ins d t) ≠ .gt) ((ofn_cC.app2 (fn_ins.app2 (.const _) (.const _)) (fn_ins.app2 (.const _) (.var 0))).sig .gt).not (fun t ih => ?_) t
    by_cases ht : t = 0
    · rw [ht, cC_refl]; simp
    · rw [zero ht (ih _ (tl_lt ht))]; simp
  refine ind_sum2 (R := fun s t => cC (ins d s) (ins d t) = cC s t) (by odd [ofn_cC.app2, fn_ins.app2]) (fun s t ih => ?_) s t
  by_cases hs : s = 0
  · subst hs
    by_cases ht : t = 0
    · rw [ht, cC_refl, cC_refl]
    · rw [zero ht (zle _), cC_zero ht]
  by_cases ht : t = 0
  · subst ht; rw [cC_swap, zero hs (zle _), cC_nil _ hs]; rfl
  have T := cT_T3 (hd s) d (hd t)
  rw [cT_swap (hd s) d] at T
  by_cases k : cT d (hd s) = .gt <;> by_cases l : cT d (hd t) = .gt
  · rw [ins_gt hs k, ins_gt ht l, cC_cons, cT_refl]; rfl
  · rw [ins_gt hs k, ins_le ht l, cC_cons, cC_nn hs ht]
    have a : cT (hd s) (hd t) = .lt := T.2.1 (by rw [k]; rfl) l
    rw [a, sel_lt]
    cases c : cT d (hd t)
    · rfl
    · rw [sel_eq]
      -- s < d ≤ every first term of an insertion of d
      rw [cC_nn hs (ins_ne _ _), (cT_T3 (hd s) d _).2.1 (by rw [cT_swap, k]; rfl) (ins_hd d (tl t))]; rfl
    · exact absurd c l
  · rw [ins_le hs k, ins_gt ht l, cC_cons, cC_nn hs ht]
    have a : cT (hd t) d = .lt := by rw [cT_swap, l]; rfl
    have b : cT (hd s) (hd t) = .gt := by rw [cT_swap, (cT_T3 (hd t) d (hd s)).2.1 a k]; rfl
    rw [b, sel_gt]
    cases c : cT (hd s) d
    · rw [cT_swap, c] at k; exact absurd rfl k
    · rw [sel_eq, cC_nn (ins_ne _ _) ht, cT_swap, (cT_T3 (hd t) d _).2.1 a (ins_hd d (tl s))]; rfl
    · rfl
  · rw [ins_le hs k, ins_le ht l, cC_cons, cC_nn hs ht, ih _ _ (add_lt_add (tl_lt hs) (tl_lt ht))]

/-- Insertion of the terms of a list. -/
noncomputable def insL (L : List 𝔐.N) (s : 𝔐.N) : 𝔐.N := L.foldr ins s
theorem fn_insL (L : List 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => insL L (v 0) := by
  induction L with
  | nil => exact .var 0
  | cons a L ih => exact fn_ins.app2 (.const a) ih
theorem hd_ins (d s : 𝔐.N) : hd (ins d s) = d ∨ s ≠ 0 ∧ hd (ins d s) = hd s := by
  by_cases h : s = 0
  · rw [h, ins_nil, hd_cons]; exact .inl rfl
  by_cases k : cT d (hd s) = .gt
  · rw [ins_gt h k, hd_cons]; exact .inl rfl
  · rw [ins_le h k, hd_cons]; exact .inr ⟨h, rfl⟩
theorem hd_insL (L : List 𝔐.N) (s : 𝔐.N) (h : insL L s ≠ 0) : hd (insL L s) ∈ L ∨ s ≠ 0 ∧ hd (insL L s) = hd s := by
  induction L with
  | nil => exact .inr ⟨h, rfl⟩
  | cons a L ih =>
    rcases hd_ins a (insL L s) with e | ⟨n, e⟩
    · exact .inl (List.mem_cons.mpr (.inl e))
    · rcases ih n with k | k
      · exact .inl (List.mem_cons.mpr (.inr (by change hd (ins a (insL L s)) ∈ L; rwa [e])))
      · exact .inr ⟨k.1, e.trans k.2⟩
/-- Terms below the first term of s go into the rest. -/
theorem insL_le (L : List 𝔐.N) (hs : s ≠ 0) (h : ∀ x ∈ L, cT x (hd s) = .lt) : insL L s = s ∧ L = [] ∨ insL L s = cons (hd s) (insL L (tl s)) := by
  induction L with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons a L ih =>
    right
    have ha := h a (by simp)
    rcases ih fun x hx => h x (by simp [hx]) with ⟨e, rfl⟩ | e
    · exact ins_le hs (by change cT a (hd s) ≠ .gt; rw [ha]; simp)
    · change ins a (insL L s) = _
      rw [e, ins_le (cons_ne _ _) (by rw [hd_cons, ha]; simp), hd_cons, tl_cons]; rfl
/-- **Finitely many terms below d put into s give less than d put into s.** -/
theorem insL_lt (L : List 𝔐.N) (d s : 𝔐.N) (h : ∀ x ∈ L, cT x d = .lt) : cC (insL L s) (ins d s) = .lt := by
  refine strong1 (R := fun s => cC (insL L s) (ins d s) = .lt) (by odd [ofn_cC.app2, fn_ins.app2, (fn_insL L).app1]) (fun s ih => ?_) s
  by_cases r0 : insL L s = 0
  · rw [r0, cC_zero (ins_ne _ _)]
  have small (hs : s = 0 ∨ cT d (hd s) = .gt) : cC (insL L s) (ins d s) = .lt := by
    have e : hd (ins d s) = d := by
      rcases hs with rfl | k
      · rw [ins_nil, hd_cons]
      · by_cases hs : s = 0
        · rw [hs, ins_nil, hd_cons]
        · rw [ins_gt hs k, hd_cons]
    have : cT (hd (insL L s)) d = .lt := by
      rcases hd_insL L s r0 with k | ⟨n, k⟩
      · exact h _ k
      · rw [k, cT_swap, hs.resolve_left n]; rfl
    rw [cC_nn r0 (ins_ne _ _), e, this]; rfl
  by_cases hs : s = 0
  · exact small (.inl hs)
  by_cases k : cT d (hd s) = .gt
  · exact small (.inr k)
  rcases insL_le L hs fun x hx => (cT_T3 x d _).2.1 (h x hx) k with ⟨-, rfl⟩ | e
  · have i := ih _ (tl_lt hs)
    rw [ins_le hs k]; change cC s _ = _
    rw [cC_nn hs (cons_ne _ _), hd_cons, tl_cons, cT_refl]; exact i
  · rw [e, ins_le hs k, cC_cons, cT_refl]; exact ih _ (tl_lt hs)
theorem lt_ins (d s : 𝔐.N) : cC s (ins d s) = .lt := insL_lt [] d s (by simp)
theorem ins_lt (h : cT d e = .lt) (s : 𝔐.N) : cC (ins d s) (ins e s) = .lt := insL_lt [d] e s (by simpa using h)
theorem one_le_ins (d s : 𝔐.N) : cC (cons d 0) (ins d s) ≠ .gt := by rw [← ins_nil, ins_cmp]; exact cC_zero_le s
/-- At least two terms are never ≡ to one. -/
theorem ins_ne_one (h : s ≠ 0) (d e : 𝔐.N) : cC (ins d s) (cons e 0) ≠ .eq := by
  by_cases k : cT d (hd s) = .gt
  · rw [ins_gt h k, cC_cons, cC_nil _ h]; cases cT d e <;> simp
  · rw [ins_le h k, cC_cons, cC_nil _ (ins_ne _ _)]; cases cT (hd s) e <;> simp

/-! ### Atoms -/

/-- The atom x as a term. -/
def at' (x : 𝔐.N) : 𝔐.N := cons (x + 1) 0
theorem cT_at (x y : 𝔐.N) : cT (at' x) (at' y) = cE x y := by
  unfold cT; rw [ST_eq, cA]
  have a (x : 𝔐.N) : op (cons (at' x) 0) = x + 1 ∧ ato (cons (at' x) 0) = x ∧ xp (cons (at' x) 0) = 0 := by simp [op, ato, xp, at']
  simp only [(a _).1, (a _).2.1, (a _).2.2, succ_ne_zero, if_false, cN_refl0]; cases cE x y <;> rfl
/-- **s is below the sum with the single atom u.** -/
def Bd (s u : 𝔐.N) : Prop := cC s (cons (at' u) 0) = .lt
theorem sig_bd : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Bd (v 0) (v 1) := by unfold Bd at'; odd [OFn.sig, ofn_cC.app2, Fn.cons]
theorem bd_nil (u : 𝔐.N) : Bd 0 u := cC_zero (cons_ne _ _)
theorem bd_ne (h : s ≠ 0) (u : 𝔐.N) : Bd s u ↔ cT (hd s) (at' u) = .lt := by
  rw [Bd, cC_nn h (cons_ne _ _), hd_cons, tl_cons]
  by_cases k : tl s = 0
  · rw [k, cC_refl]; cases cT (hd s) (at' u) <;> simp
  · rw [cC_nil _ k]; cases cT (hd s) (at' u) <;> simp
theorem bd_ins {u : 𝔐.N} : Bd (ins d s) u ↔ cT d (at' u) = .lt ∧ Bd s u := by
  rw [bd_ne (ins_ne _ _)]
  constructor
  · intro h
    have a := (cT_T3 _ _ _).2.2.1 (ins_hd d s) h
    refine ⟨a, ?_⟩
    by_cases hs : s = 0
    · rw [hs]; exact bd_nil _
    rw [bd_ne hs]
    by_cases k : cT d (hd s) = .gt
    · exact (cT_T3 _ d _).2.1 (by rw [cT_swap, k]; rfl) (by rw [a]; simp)
    · rwa [ins_le hs k, hd_cons] at h
  · rintro ⟨a, b⟩
    rcases hd_ins d s with e | ⟨n, e⟩
    · rwa [e]
    · rw [e]; exact (bd_ne n u).mp b
theorem bd_insL {u : 𝔐.N} (L : List 𝔐.N) (h : ∀ x ∈ L, cT x (at' u) = .lt) (k : Bd s u) : Bd (insL L s) u := by
  induction L with
  | nil => exact k
  | cons a L ih => exact bd_ins.mpr ⟨h a (by simp), ih fun x hx => h x (by simp [hx])⟩
theorem s3_bd (v u : 𝔐.N) : s3 v u = cC (t3 v) (cons (at' u) 0) := s3_eq v u

/-! ### The raise -/

open Classical in
theorem lf_ex : ∃ E S : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => E (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧
    (∀ u, E u = if u = 0 then 0 else mv (hd u + 1) (E (t1 u)) (E (t2 u)) (S (t3 u))) ∧ ∀ s, S s = if s = 0 then 0 else tm (if op s = 0 then 0 else E (ato s) + 1) (xp s) (S (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if u = 0 then 0 else mv (hd u + 1) (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))))
      (if u = 0 then 0 else tm (if op u = 0 then 0 else fst (ent s (ato u)) + 1) (xp u) (snd (ent s (tl u)))))
    (by simp only [tm]; tdd [Fn.mv, Fn.op, Fn.xp, Fn.ato])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  all_goals
    obtain ⟨s, h, val⟩ := e u
    beta_reduce
    rw [h]
    simp only [fst_pair, snd_pair]
    split_ifs with u0
  · rfl
  · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · rfl
  · rw [val _ (tl_lt u0)]
  · rw [val _ (tl_lt u0), val _ (ato_lt u0)]
/-- **All stages raised by one**, on expressions and on sums. -/
noncomputable def lfe (u : 𝔐.N) : 𝔐.N := lf_ex.choose u
noncomputable def lfs (s : 𝔐.N) : 𝔐.N := lf_ex.choose_spec.choose s
theorem fn_lfe : Fn fun v : Fin 1 → 𝔐.N => lfe (v 0) := lf_ex.choose_spec.choose_spec.1
theorem fn_lfs : Fn fun v : Fin 1 → 𝔐.N => lfs (v 0) := lf_ex.choose_spec.choose_spec.2.1
@[simp] theorem lfe_zero : lfe (0 : 𝔐.N) = 0 := by rw [lfe, lf_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
@[simp] theorem lfs_zero : lfs (0 : 𝔐.N) = 0 := by rw [lfs, lf_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem lfe_ne (h : x ≠ 0) : lfe x = mv (hd x + 1) (lfe (t1 x)) (lfe (t2 x)) (lfs (t3 x)) := by rw [lfe, lf_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
open Classical in
theorem lfs_ne (h : s ≠ 0) : lfs s = tm (if op s = 0 then 0 else lfe (ato s) + 1) (xp s) (lfs (tl s)) := by rw [lfs, lf_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem lfe_eq : lfe x = 0 ↔ x = 0 := ⟨fun h => by by_contra k; rw [lfe_ne k] at h; exact mv_ne _ _ _ _ h, fun h => by rw [h, lfe_zero]⟩
theorem lfs_eq : lfs s = 0 ↔ s = 0 := ⟨fun h => by by_contra k; rw [lfs_ne k] at h; exact tm_ne _ _ _ h, fun h => by rw [h, lfs_zero]⟩
theorem lfs_op (h : s ≠ 0) : (op (lfs s) = 0 ↔ op s = 0) ∧ (op s ≠ 0 → ato (lfs s) = lfe (ato s)) ∧ xp (lfs s) = xp s ∧ tl (lfs s) = lfs (tl s) := by
  rw [lfs_ne h]
  by_cases k : op s = 0
  · simp [k]
  · simp [k, one_ne]

/-- **The raise keeps the comparisons.** -/
theorem lf_cmp (x y : 𝔐.N) : cE (lfe x) (lfe y) = cE x y ∧ cC (lfs x) (lfs y) = cC x y := by
  refine ind_sum2 (R := fun x y => cE (lfe x) (lfe y) = cE x y ∧ cC (lfs x) (lfs y) = cC x y) (by odd [ofn_cE.app2, ofn_cC.app2, fn_lfe.app1, fn_lfs.app1]) (fun x y ih => ?_) x y
  by_cases x0 : x = 0
  · subst x0
    by_cases y0 : y = 0
    · subst y0; simp [cE_refl, cC_refl]
    · rw [lfe_zero, lfs_zero, cE_seed y0, cC_zero y0, cE_seed (lfe_eq.not.mpr y0), cC_zero (lfs_eq.not.mpr y0)]; exact ⟨rfl, rfl⟩
  by_cases y0 : y = 0
  · subst y0
    rw [lfe_zero, lfs_zero, cE_swap, cC_nil _ x0, cC_nil _ (lfs_eq.not.mpr x0), cE_seed (lfe_eq.not.mpr x0), cE_swap x, cE_seed x0]; exact ⟨rfl, rfl⟩
  have L {a : 𝔐.N} (l : a < x) := (ih a y (add_lt_add_left l y)).1
  have L' {a : 𝔐.N} (l : a < y) := (ih x a (add_lt_add_right l x)).1
  have L'' {a : 𝔐.N} (l : a < y) : cE (lfe a) (lfe x) = cE a x := by rw [cE_swap, L' l, ← cE_swap]
  have M {a b : 𝔐.N} (l : a < x) (l' : b < y) := ih a b (add_lt_add l l')
  constructor
  · -- the scan of the sum
    have S {a z : 𝔐.N} (a0 : a ≠ 0) (h : ∀ b, b < a → cE (lfe b) (lfe z) = cE b z) : S3 cE (lfe a) (lfe z) = S3 cE a z := by
      have e : t3 (lfe a) = lfs (t3 a) := by rw [lfe_ne a0, t3_mv]
      unfold S3; rw [e]
      by_cases c : t3 a = 0
      · simp [c]
      obtain ⟨o1, o2, o3, o4⟩ := lfs_op c
      by_cases o : op (t3 a) = 0
      · simp [o, o1.mpr o]
      · simp only [lfs_eq, c, o1, o, o2 o, o3, o4, h _ (ato3_lt a0), or_self, if_false]
    have p {a : 𝔐.N} (a0 : a ≠ 0) : hd (lfe a) = hd a + 1 ∧ t1 (lfe a) = lfe (t1 a) ∧ t2 (lfe a) = lfe (t2 a) ∧ t3 (lfe a) = lfs (t3 a) := by rw [lfe_ne a0]; simp
    rw [cE_def, cE_def x y, SE, SE, if_neg x0, if_neg y0, if_neg (lfe_eq.not.mpr x0), if_neg (lfe_eq.not.mpr y0)]
    simp only [S1, S2, S x0 fun _ l => L l, S y0 fun _ l => L'' l, (p x0).1, (p x0).2.1, (p x0).2.2.1, (p x0).2.2.2, (p y0).1, (p y0).2.1, (p y0).2.2.1, (p y0).2.2.2,
      add_lt_add_iff_right, lfs_eq, L (t1_lt x0), L (t2_lt x0), L'' (t1_lt y0), L'' (t2_lt y0), (M (t1_lt x0) (t1_lt y0)).1, (M (t2_lt x0) (t2_lt y0)).1, (M (t3_lt x0) (t3_lt y0)).2]
  · obtain ⟨o1, o2, o3, o4⟩ := lfs_op x0
    obtain ⟨p1, p2, p3, p4⟩ := lfs_op y0
    rw [cC_ne x0 y0, cC_ne (lfs_eq.not.mpr x0) (lfs_eq.not.mpr y0), o4, p4, (M (tl_lt x0) (tl_lt y0)).2]
    congr 1
    unfold ST
    simp only [o1, p1, o3, p3]
    split_ifs with a b b
    · rfl
    · rfl
    · rfl
    · rw [o2 a, p2 b, (M (ato_lt x0) (ato_lt y0)).1]
/-- **An expression is ≤ the raised one.** -/
theorem le_lf (x : 𝔐.N) : cE x (lfe x) ≠ .gt ∧ cC x (lfs x) ≠ .gt := by
  refine strong1 (R := fun x => cE x (lfe x) ≠ .gt ∧ cC x (lfs x) ≠ .gt) (.and ((ofn_cE.app2 (.var 0) (fn_lfe.app1 (.var 0))).sig .gt).not ((ofn_cC.app2 (.var 0) (fn_lfs.app1 (.var 0))).sig .gt).not) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · subst x0; rw [lfe_zero, lfs_zero, cE_refl, cC_refl]; simp
  constructor
  · refine mv_mono x0 (lfe_eq.not.mpr x0) ?_ ?_ ?_ ?_ <;> rw [lfe_ne x0]
    · rw [hd_mv]; exact le_self_add
    · rw [t1_mv]; exact (ih _ (t1_lt x0)).1
    · rw [t2_mv]; exact (ih _ (t2_lt x0)).1
    · rw [t3_mv]; exact (ih _ (t3_lt x0)).2
  · obtain ⟨o1, o2, o3, o4⟩ := lfs_op x0
    rw [cC_ne x0 (lfs_eq.not.mpr x0), o4]
    have a : ST cE x (lfs x) ≠ .gt := by
      unfold ST; simp only [o1, o3, cN_refl]
      split_ifs with a
      · simp
      · rw [o2 a]; have := (ih _ (ato_lt x0)).1; revert this; cases cE (ato x) (lfe (ato x)) <;> simp
    have b := (ih _ (tl_lt x0)).2
    revert a b; cases ST cE x (lfs x) <;> simp

/-! ### Printable expressions -/

theorem hs_cons {j : 𝔐.N} : HS j (cons (at' d) s) ↔ HP j d ∧ HS j s := (hs_tm (o := d + 1) (e := 0)).trans (by rw [pd_succ]; simp [one_ne])
theorem hs_ins {j : 𝔐.N} (h : HP j d) (k : HS j s) : HS j (ins (at' d) s) := by
  refine strong1 (R := fun s => HS j s → HS j (ins (at' d) s)) (by rdd [sig_hs.ap2, fn_ins.app2]) (fun s ih k => ?_) s k
  by_cases s0 : s = 0
  · rw [s0, ins_nil]; exact hs_cons.mpr ⟨h, hs_nil _⟩
  by_cases c : cT (at' d) (hd s) = .gt
  · rw [ins_gt s0 c]; exact hs_cons.mpr ⟨h, k⟩
  · obtain ⟨a, b, c'⟩ := (hs_iff.mp k).resolve_left s0
    rw [ins_le s0 c, hs_iff]
    refine .inr ⟨?_, ?_, by rw [tl_cons]; exact ih _ (tl_lt s0) c'⟩ <;> simp only [op, ato, hd_cons] at a b ⊢ <;> assumption
theorem go_cons {d : 𝔐.N} : Go (cons (at' d) s) ↔ (s = 0 ∨ cT (hd s) (at' d) ≠ .gt) ∧ Go s := by
  rw [go_iff]
  have : cons (at' d) s = tm (op (cons (at' d) s)) (xp (cons (at' d) s)) (tl (cons (at' d) s)) ∧ xp (cons (at' d) s) = 0 := by simp [op, xp, tm, at']
  rw [ST_cT, tl_cons, hd_cons, this.2]
  rw [tl_cons, this.2] at this
  constructor
  · rintro (h | ⟨-, -, h⟩)
    · exact absurd h (cons_ne _ _)
    · exact h
  · exact fun h => .inr ⟨this.1, nf_zero, h⟩
theorem go_ins (d : 𝔐.N) (k : Go s) : Go (ins (at' d) s) := by
  refine strong1 (R := fun s => Go s → Go (ins (at' d) s)) (by rdd [sig_go.ap1, fn_ins.app2]) (fun s ih k => ?_) s k
  by_cases s0 : s = 0
  · rw [s0, ins_nil]; exact go_cons.mpr ⟨.inl rfl, go_nil⟩
  by_cases c : cT (at' d) (hd s) = .gt
  · rw [ins_gt s0 c]; exact go_cons.mpr ⟨.inr (by rw [cT_swap, c]; simp), k⟩
  · have e := k.eq s0
    obtain ⟨a, b, c'⟩ := k.ne s0
    have i := ih _ (tl_lt s0) c'
    rw [ins_le s0 c, go_iff]
    refine .inr ⟨?_, by simpa only [xp, hd_cons] using a, .inr ?_, by rwa [tl_cons]⟩
    · conv_lhs => rw [e]
      simp [tm, op, xp]
    · rw [ST_cT, tl_cons, hd_cons]
      rcases hd_ins (at' d) (tl s) with q | ⟨n, q⟩ <;> rw [q]
      · exact c
      · rw [← ST_cT]; exact b.resolve_left n
/-- **The raise keeps "printable and sorted"**; the stages go up. -/
theorem hp_lf (x i : 𝔐.N) : (HP i x → HP (i + 1) (lfe x)) ∧ (HS i x → HS (i + 1) (lfs x)) ∧ (Go x → Go (lfs x)) := by
  refine strong2 (R := fun x i => (HP i x → HP (i + 1) (lfe x)) ∧ (HS i x → HS (i + 1) (lfs x)) ∧ (Go x → Go (lfs x))) (by rdd [sig_hp.ap2, sig_hs.ap2, sig_go.ap1, fn_lfe.app1, fn_lfs.app1]) (fun x ih i => ?_) x i
  by_cases x0 : x = 0
  · subst x0; rw [lfe_zero, lfs_zero]; exact ⟨fun _ => hp_seed _, fun _ => hs_nil _, id⟩
  obtain ⟨o1, o2, o3, o4⟩ := lfs_op x0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, l, a, b, c, d⟩ := (hp_iff.mp h).resolve_left x0
    rw [lfe_ne x0]
    exact hp_mv.mpr ⟨add_le_add_left l 1, (ih _ (t1_lt x0) _).1 a, (ih _ (t2_lt x0) _).1 b, (ih _ (t3_lt x0) _).2.1 c, (ih _ (t3_lt x0) 0).2.2 d⟩
  · obtain ⟨a, b, c⟩ := (hs_iff.mp h).resolve_left x0
    exact hs_iff.mpr (.inr ⟨o1.not.mpr a, by rw [o2 a]; exact (ih _ (ato_lt x0) _).1 b, by rw [o4]; exact (ih _ (tl_lt x0) _).2.1 c⟩)
  · obtain ⟨a, b, c⟩ := h.ne x0
    refine go_iff.mpr (.inr ⟨by rw [lfs_ne x0]; simp, by rwa [o3], ?_, by rw [o4]; exact (ih _ (tl_lt x0) 0).2.2 c⟩)
    rw [o4]
    by_cases t0 : tl x = 0
    · exact .inl (lfs_eq.mpr t0)
    · right
      have b := b.resolve_left t0
      obtain ⟨p1, p2, p3, p4⟩ := lfs_op t0
      revert b; unfold ST; simp only [o1, p1, o3, p3]
      split_ifs with u v v
      · exact id
      · exact id
      · exact id
      · rw [o2 v, p2 u, (lf_cmp _ _).1]; exact id

end LogicUnity.CrossRepo.WeakBase.Wob
