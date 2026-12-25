import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdNot
import LogicUnity.CrossRepo.RoadWeakBaseRasSum
import LogicUnity.CrossRepo.RoadWeakBaseFnlSlow

/-!
# WEAK BASE: the expressions of the canonical codes in the system M, with the order, in every model of RCA₀

M (`Mo`, `RoadWeakBaseSwapOrdNot`) has the stages 0, 1, 2 and all exponents 0. In the expressions of the canonical codes the stages rise from outside to inside without a bound, and the exponents are notations below ε₀.
* `up x` = ⟨0; 0, 0; x⟩, `wr x` = ⟨1; 0, 0; x⟩. `num k`: the number k, k times `up` over the seed. `EE e`: the notation e as a sum.
* **`jj i u`**, for u with all stages ≥ i: a stage i + k gives k times `wr`; under it ⟨i; p, q; s⟩ becomes ⟨0; up (jj p), jj q; `JJ s`⟩, and a term (a, e) of the sum s becomes the atom ⟨0; 0, up (jj a); `EE e`⟩.
* **`jj_cmp`: the comparator gives for the images what it gives for the expressions**, `cE (jj i u) (jj i v) = cE u v`; the same for sums.
* `mo_jj`: the images are in M. `jj_top`: they are below ⟨2; 0, 0; 0⟩.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Ras (sg cC_sg seed_mv sg_ne)
open LogicUnity.CrossRepo.WeakBase.Swo (Mo Ms mo_mv ms_iff mo_seed ms_nil sig_mo sig_ms)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b e i k n p q s t u v x y P Q S V : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The comparator at moves -/

/-- The scan of q and s against x, and that of p, q and s. -/
noncomputable def sc2 (q s x : 𝔐.N) : Ordering := open Classical in sel (cE q x) (cC s (sg x)) (if s = 0 then .eq else .gt) .gt
noncomputable def sc1 (p q s x : 𝔐.N) : Ordering := sel (cE p x) (sc2 q s x) .gt .gt
theorem sc2_eq (n p q s x : 𝔐.N) : S2 cE (mv n p q s) x = sc2 q s x := by
  rw [S2, sc2, show S3 cE (mv n p q s) x = cC s (sg x) by have := s3_eq (mv n p q s) x; rw [t3_mv] at this; exact this, t2_mv, t3_mv]
theorem cE_same (n p q s p' q' s' : 𝔐.N) : cE (mv n p q s) (mv n p' q' s') =
    sel (cE p p') (sc2 q s (mv n p' q' s')) (sel (cE q q') (cC s (sg (mv n p' q' s'))) (cC s s') (cC s' (sg (mv n p q s))).swap) (sc2 q' s' (mv n p q s)).swap := by
  have h (p q s x : 𝔐.N) : S3 cE (mv n p q s) x = cC s (sg x) := by have := s3_eq (mv n p q s) x; rw [t3_mv] at this; exact this
  rw [cE_def, SE, if_neg (mv_ne _ _ _ _), if_neg (mv_ne _ _ _ _), hd_mv, hd_mv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), sc2_eq, sc2_eq, h, h, t1_mv, t1_mv, t2_mv, t2_mv, t3_mv, t3_mv]
theorem cE_less {n n' : 𝔐.N} (l : n < n') (p q s p' q' s' : 𝔐.N) : cE (mv n p q s) (mv n' p' q' s') = sc1 p q s (mv n' p' q' s') := by
  rw [cE_def, SE, if_neg (mv_ne _ _ _ _), if_neg (mv_ne _ _ _ _), hd_mv, hd_mv, if_pos l, S1, sc2_eq, t1_mv, sc1]

/-! ### `up` and `wr` -/

/-- ⟨0; 0, 0; s⟩ for a sum s, and for the sum of one atom x. -/
def uS (s : 𝔐.N) : 𝔐.N := mv 0 0 0 s
def up (x : 𝔐.N) : 𝔐.N := uS (sg x)
def wr (x : 𝔐.N) : 𝔐.N := mv 1 0 0 (sg x)
theorem cE_uS (s t : 𝔐.N) : cE (uS s) (uS t) = cC s t := by rw [uS, uS, cE_same]; simp [cE_refl]
theorem cE_up (x y : 𝔐.N) : cE (up x) (up y) = cE x y := (cE_uS _ _).trans (cC_sg _ _)
theorem cE_wr (x y : 𝔐.N) : cE (wr x) (wr y) = cE x y := by rw [wr, wr, cE_same]; simp [cE_refl, cC_sg]
/-- **V is above the small expressions**: it is ⟨n; p, q; s⟩ with n ≠ 0 or p ≠ 0. -/
def Gv (V : 𝔐.N) : Prop := ∃ n p q s, V = mv n p q s ∧ (n ≠ 0 ∨ p ≠ 0)
theorem Gv.pos (h : Gv V) : cE 0 V = .lt := by obtain ⟨n, p, q, s, rfl, -⟩ := h; exact seed_mv _ _ _ _
theorem mv0_ne (h : p ≠ 0) : cE 0 p = .lt := by rw [cE_def]; simp [SE, h]
/-- ⟨0; 0, q; s⟩ against such a V: only q and s count. -/
theorem Gv.cmp (h : Gv V) (q s : 𝔐.N) : cE (mv 0 0 q s) V = sc2 q s V := by
  have h0 := h.pos
  obtain ⟨n, p, q', s', rfl, h⟩ := h
  by_cases n0 : n = 0
  · subst n0; rw [cE_same, mv0_ne (h.resolve_left fun h => h rfl)]; rfl
  · rw [cE_less (pos_iff_ne_zero.mpr n0), sc1, h0]; rfl
theorem Gv.uS (h : Gv V) (s : 𝔐.N) : cE (uS s) V = cC s (sg V) := by rw [SepF.uS, h.cmp, sc2, h.pos]; rfl
theorem Gv.up (h : Gv V) (x : 𝔐.N) : cE (up x) V = cE x V := (h.uS _).trans (cC_sg _ _)
/-- A sum is below an atom V if its first atom is. -/
theorem cC_sg_lt (h : cE a V = .lt) (e s : 𝔐.N) : cC (tm (a + 1) e s) (sg V) = .lt := by
  rw [sg, cC_ne (tm_ne _ _ _) (tm_ne _ _ _)]; simp [ST, h, one_ne]

/-! ### Numbers and notations below ε₀ -/

open Classical in
theorem num_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ k, F k = if k = 0 then 0 else up (F (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun k s => if k = 0 then 0 else up (ent s (pd k))) (by unfold up uS sg; simp only [tm]; tdd [Fn.mv])
  refine ⟨F, hF, fun k => ?_⟩
  obtain ⟨s, h, val⟩ := e k
  rw [h]; split_ifs with k0
  · rfl
  · rw [val _ (pd_lt k0)]
/-- **The number k as an expression.** -/
noncomputable def num (k : 𝔐.N) : 𝔐.N := num_ex.choose k
theorem fn_num : Fn fun v : Fin 1 → 𝔐.N => num (v 0) := num_ex.choose_spec.1
theorem num_zero : num (0 : 𝔐.N) = 0 := by rw [num, num_ex.choose_spec.2, if_pos rfl]
theorem num_succ (k : 𝔐.N) : num (k + 1) = up (num k) := by rw [num, num_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
theorem num_cmp (k : 𝔐.N) : ∀ l, cE (num k) (num l) = cO k l := by
  refine strong2 (R := fun k l => cE (num k) (num l) = cO k l) (by odd [ofn_cE.app2, ofn_cO.app2, fn_num.app1]) (fun k ih l => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩ <;> rcases zero_or_succ l with rfl | ⟨l, rfl⟩
  · rw [cE_refl, Fnl.cO_self]
  · rw [num_zero, num_succ, up, uS, seed_mv, (cO_lt.mpr (lt_of_le_of_lt zero_le (lt_succ_self l)))]
  · rw [num_zero, num_succ, up, uS, cE_swap, seed_mv, (cO_gt.mpr (lt_of_le_of_lt zero_le (lt_succ_self k)))]; rfl
  · rw [num_succ, num_succ, cE_up, ih k (lt_succ_self k), Fnl.cO_s]
theorem num_low (h : cE 0 V = .lt) (u : ∀ x, cE x V = .lt → cE (up x) V = .lt) (k : 𝔐.N) : cE (num k) V = .lt := by
  refine strong1 (R := fun k => cE (num k) V = .lt) (by odd [OFn.sig, ofn_cE.app2, fn_num.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [num_zero]
  · rw [num_succ]; exact u _ (ih k (lt_succ_self k))

open Classical in
theorem ee_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ e, F e = if e = 0 then 0 else tm (mv 0 0 (uS (F (hd e))) (sg (num (hd (tl e)))) + 1) 0 (F (tl (tl e))) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun e s => if e = 0 then 0 else tm (mv 0 0 (uS (ent s (hd e))) (sg (num (hd (tl e)))) + 1) 0 (ent s (tl (tl e)))) (by unfold uS sg; simp only [tm]; tdd [Fn.mv, fn_num.app1])
  refine ⟨F, hF, fun e' => ?_⟩
  obtain ⟨s, h, val⟩ := e e'
  rw [h]; split_ifs with k0
  · rfl
  · rw [val _ (hd_lt k0), val _ ((tl_le _).trans_lt (tl_lt k0))]
/-- **The notation e as a sum**: ω^d·k + r gives the atom ⟨0; 0, ⟨0;0,0;d⟩; k⟩ and then r. -/
noncomputable def EE (e : 𝔐.N) : 𝔐.N := ee_ex.choose e
/-- Its first atom. -/
noncomputable def EA (e : 𝔐.N) : 𝔐.N := mv 0 0 (uS (EE (hd e))) (sg (num (hd (tl e))))
theorem fn_EE : Fn fun v : Fin 1 → 𝔐.N => EE (v 0) := ee_ex.choose_spec.1
theorem EE_zero : EE (0 : 𝔐.N) = 0 := by rw [EE, ee_ex.choose_spec.2, if_pos rfl]
theorem EE_ne (h : e ≠ 0) : EE e = tm (EA e + 1) 0 (EE (tl (tl e))) := by rw [EE, ee_ex.choose_spec.2, if_neg h]; rfl
theorem EE_eq0 : EE e = 0 ↔ e = 0 := ⟨fun h => by by_contra k; rw [EE_ne k] at h; exact tm_ne _ _ _ h, fun h => by rw [h, EE_zero]⟩
/-- **These sums are below every V as above.** -/
theorem EE_low (h : Gv V) (e : 𝔐.N) : cC (EE e) (sg V) = .lt := by
  refine strong1 (R := fun e => cC (EE e) (sg V) = .lt) (by odd [OFn.sig, ofn_cC.app2, fn_EE.app1]) (fun e ih => ?_) e
  by_cases e0 : e = 0
  · rw [e0, EE_zero]; exact cC_zero (sg_ne _)
  · rw [EE_ne e0]
    refine cC_sg_lt ?_ _ _
    rw [EA, h.cmp, sc2, h.uS, ih _ (hd_lt e0), sel_lt, cC_sg]
    exact num_low h.pos (fun x l => by rwa [h.up]) _
theorem sel_sel (a b c : Ordering) : sel (sel a .lt b .gt) .lt c .gt = sel a .lt (sel b .lt c .gt) .gt := by cases a <;> rfl
theorem ST_at (a b e f r s : 𝔐.N) : ST cE (tm (a + 1) e r) (tm (b + 1) f s) = sel (cE a b) .lt (cN e f) .gt := by simp [ST, one_ne]
theorem cC_at (a b r s : 𝔐.N) : cC (tm (a + 1) 0 r) (tm (b + 1) 0 s) = sel (cE a b) .lt (cC r s) .gt := by
  rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_at, cN_refl, tl_tm, tl_tm]; cases cE a b <;> rfl
theorem EA_cmp' (h : cC (EE (hd a)) (EE (hd b)) = cN (hd a) (hd b)) (l : cN (hd a) (hd b) ≠ .gt) : cE (EA a) (EA b) = sel (cN (hd a) (hd b)) .lt (cO (hd (tl a)) (hd (tl b))) .gt := by
  rw [EA, EA, cE_same, cE_refl, sel_eq, cE_uS, h]
  cases e : cN (hd a) (hd b)
  · rw [sel_lt, sel_lt, cC_sg]
    refine num_low (seed_mv _ _ _ _) (fun x l => ?_) _
    rw [up, uS, cE_same, cE_refl, sel_eq, uS, seed_mv, sel_lt, cC_sg]; exact l
  · rw [sel_eq, sel_eq, cC_sg, num_cmp]
  · exact absurd e l
theorem EA_cmp (h : cC (EE (hd a)) (EE (hd b)) = cN (hd a) (hd b)) : cE (EA a) (EA b) = sel (cN (hd a) (hd b)) .lt (cO (hd (tl a)) (hd (tl b))) .gt := by
  by_cases l : cN (hd a) (hd b) = .gt
  · have h' : cC (EE (hd b)) (EE (hd a)) = cN (hd b) (hd a) := by rw [cC_swap, h, ← cN_swap]
    have l' : cN (hd b) (hd a) = .lt := by rw [cN_swap, l]; rfl
    rw [cE_swap, EA_cmp' h' (by rw [l']; simp), l, l']; rfl
  · exact EA_cmp' h l
/-- **The order of the notations is kept.** -/
theorem EE_cmp (a b : 𝔐.N) : cC (EE a) (EE b) = cN a b := by
  refine ind_sum2 (R := fun a b => cC (EE a) (EE b) = cN a b) (by odd [ofn_cC.app2, ofn_cN.app2, fn_EE.app1]) (fun a b ih => ?_) a b
  by_cases a0 : a = 0
  · rw [a0, EE_zero]
    by_cases b0 : b = 0
    · rw [b0, EE_zero, cC_refl, cN_refl]
    · rw [EE_ne b0, cC_zero (tm_ne _ _ _), cN_def, if_pos rfl, if_neg b0]
  by_cases b0 : b = 0
  · rw [b0, EE_zero, EE_ne a0, cC_nil _ (tm_ne _ _ _), cN_nil _ a0]
  rw [cN_def, if_neg a0, if_neg b0, EE_ne a0, EE_ne b0, cC_at, EA_cmp (ih _ _ (add_lt_add (hd_lt a0) (hd_lt b0))), sel_sel, ih _ _ (add_lt_add ((tl_le _).trans_lt (tl_lt a0)) ((tl_le _).trans_lt (tl_lt b0)))]

/-! ### Iterating `wr` -/

open Classical in
theorem it_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ x k, F x k = if k = 0 then x else wr (F x (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun x k s => if k = 0 then x else wr (ent s (pair x (pd k)))) (by unfold wr sg; simp only [tm]; tdd [Fn.mv])
  refine ⟨F, hF, fun x k => ?_⟩
  obtain ⟨s, h, val⟩ := e x k
  rw [h]; split_ifs with k0
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt k0) x)]
/-- k times `wr`. -/
noncomputable def itw (k x : 𝔐.N) : 𝔐.N := it_ex.choose x k
theorem fn_itw : Fn fun v : Fin 2 → 𝔐.N => itw (v 0) (v 1) := Fn.app2 (F := it_ex.choose) it_ex.choose_spec.1 (.var 1) (.var 0)
theorem itw_zero (x : 𝔐.N) : itw 0 x = x := by rw [itw, it_ex.choose_spec.2, if_pos rfl]
theorem itw_succ (k x : 𝔐.N) : itw (k + 1) x = wr (itw k x) := by rw [itw, it_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
theorem itw_cmp (k a b x y : 𝔐.N) : cE (itw (k + a) x) (itw (k + b) y) = cE (itw a x) (itw b y) := by
  refine strong1 (R := fun k => cE (itw (k + a) x) (itw (k + b) y) = cE (itw a x) (itw b y)) (by odd [ofn_cE.app2, fn_itw.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [_root_.zero_add, _root_.zero_add]
  · rw [add_right_comm k 1 a, add_right_comm k 1 b, itw_succ, itw_succ, cE_wr]; exact ih k (lt_succ_self k)

/-! ### The map -/

/-- ⟨0; up P, Q; S⟩. -/
def cr (P Q S : 𝔐.N) : 𝔐.N := mv 0 (up P) Q S
/-- The atom for the term (a, e) of a sum, x the image of a. -/
noncomputable def ta (x e : 𝔐.N) : 𝔐.N := mv 0 0 (up x) (EE e)
theorem gv_cr (P Q S : 𝔐.N) : Gv (cr P Q S) := ⟨_, _, _, _, rfl, .inr (mv_ne _ _ _ _)⟩
theorem gv_wr (x : 𝔐.N) : Gv (wr x) := ⟨_, _, _, _, rfl, .inl one_ne⟩
theorem gv_itw (h : Gv x) (k : 𝔐.N) : Gv (itw k x) := by
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [itw_zero]
  · rw [itw_succ]; exact gv_wr _
open Classical in
theorem jj_ex : ∃ F G : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => G (v 0) (v 1)) ∧
    (∀ i u, F i u = if u = 0 then 0 else itw (mns (hd u) i) (cr (F (hd u) (t1 u)) (F (hd u) (t2 u)) (G (hd u) (t3 u)))) ∧
    ∀ i s, G i s = if s = 0 then 0 else tm (ta (F i (ato s)) (xp s) + 1) 0 (G i (tl s)) := by
  let f (s i u : 𝔐.N) : 𝔐.N := fst (ent s (pair 0 (pair i u)))
  let g (s i u : 𝔐.N) : 𝔐.N := snd (ent s (pair 0 (pair i u)))
  obtain ⟨F, hF, eq⟩ := rec_stage (𝔐 := 𝔐) (H := fun _ i u s => pair (if u = 0 then 0 else itw (mns (hd u) i) (cr (f s (hd u) (t1 u)) (f s (hd u) (t2 u)) (g s (hd u) (t3 u))))
      (if u = 0 then 0 else tm (ta (f s i (ato u)) (xp u) + 1) 0 (g s i (tl u))))
    (by simp only [f, g, cr, ta, up, uS, sg, tm]; tdd [Fn.mv, fn_itw.app2, fn_mns.app2, fn_EE.app1, Fn.ato, Fn.xp])
  refine ⟨fun i u => fst (F 0 i u), fun i u => snd (F 0 i u), by rdd [hF.app3], by rdd [hF.app3], fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq 0 i u
    beta_reduce
    rw [h, fst_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · have l : hd u ≤ i + u := (hd_le u).trans le_add_self
      rw [if_neg u0, if_neg u0]; simp only [f, g, val _ _ l (t1_lt u0), val _ _ l (t2_lt u0), val _ _ l (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq 0 i u
    beta_reduce
    rw [h, snd_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [if_neg u0, if_neg u0]; simp only [f, g, val _ _ le_self_add (ato_lt u0), val _ _ le_self_add (tl_lt u0)]
/-- **The image of an expression with stages ≥ i.** -/
noncomputable def jj (i u : 𝔐.N) : 𝔐.N := jj_ex.choose i u
/-- The image of a sum. -/
noncomputable def JJ (i s : 𝔐.N) : 𝔐.N := jj_ex.choose_spec.choose i s
theorem fn_jj : Fn fun v : Fin 2 → 𝔐.N => jj (v 0) (v 1) := jj_ex.choose_spec.choose_spec.1
theorem fn_JJ : Fn fun v : Fin 2 → 𝔐.N => JJ (v 0) (v 1) := jj_ex.choose_spec.choose_spec.2.1
theorem jj_seed (i : 𝔐.N) : jj i 0 = 0 := by rw [jj, jj_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem jj_mv (i n p q s : 𝔐.N) : jj i (mv n p q s) = itw (mns n i) (cr (jj n p) (jj n q) (JJ n s)) := by
  rw [jj, jj_ex.choose_spec.choose_spec.2.2.1, if_neg (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]; rfl
theorem JJ_nil (i : 𝔐.N) : JJ i 0 = 0 := by rw [JJ, jj_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem JJ_ne (i : 𝔐.N) (h : s ≠ 0) : JJ i s = tm (ta (jj i (ato s)) (xp s) + 1) 0 (JJ i (tl s)) := by rw [JJ, jj_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem JJ_eq0 : JJ i s = 0 ↔ s = 0 := ⟨fun h => by by_contra k; rw [JJ_ne i k] at h; exact tm_ne _ _ _ h, fun h => by rw [h, JJ_nil]⟩
theorem mns_self (n : 𝔐.N) : mns n n = 0 := add_left_cancel (a := n) (by rw [mns_add le_rfl, _root_.add_zero])
theorem jj_core (n p q s : 𝔐.N) : jj n (mv n p q s) = cr (jj n p) (jj n q) (JJ n s) := by rw [jj_mv, mns_self, itw_zero]
theorem gv_jj (i n p q s : 𝔐.N) : Gv (jj i (mv n p q s)) := by rw [jj_mv]; exact gv_itw (gv_cr _ _ _) _
/-- The image at a lower stage. -/
theorem jj_low {m : 𝔐.N} (h : i ≤ m) (k : m ≤ n) (p q s : 𝔐.N) : jj i (mv n p q s) = itw (mns m i) (jj m (mv n p q s)) := by
  have e : mns n i = mns m i + mns n m := add_left_cancel (a := i) (by rw [mns_add (h.trans k), ← add_assoc, mns_add h, mns_add k])
  rw [jj_mv, jj_mv, e]
  refine strong1 (R := fun c => itw (c + mns n m) (cr (jj n p) (jj n q) (JJ n s)) = itw c (itw (mns n m) (cr (jj n p) (jj n q) (JJ n s)))) (by rdd [fn_itw.app2]) (fun c ih => ?_) (mns m i)
  rcases zero_or_succ c with rfl | ⟨c, rfl⟩
  · rw [_root_.zero_add, itw_zero]
  · rw [add_right_comm, itw_succ, itw_succ, ih c (lt_succ_self c)]

/-! ### The comparison of the images -/

/-- The atom of a term (a, e) against V. -/
theorem ta_cmp (h : Gv V) (x e : 𝔐.N) : cE (ta x e) V = open Classical in sel (cE x V) .lt (if e = 0 then .eq else .gt) .gt := by
  rw [ta, h.cmp, sc2, h.up, EE_low h]; simp only [EE_eq0]
/-- The atoms of two terms. -/
theorem ta_ta' (x e y f : 𝔐.N) (g : y = 0 ∨ Gv y) (l : cE x y ≠ .gt) : cE (ta x e) (ta y f) = sel (cE x y) .lt (cN e f) .gt := by
  have d : cE (ta x e) (ta y f) = sel (cE x y) (cC (EE e) (sg (ta y f))) (cC (EE e) (EE f)) (cC (EE f) (sg (ta x e))).swap := by rw [ta, ta, cE_same, cE_refl, sel_eq, cE_up]
  rw [d, EE_cmp]
  cases h : cE x y
  · rw [sel_lt, sel_lt]
    have gy : Gv y := g.resolve_left fun y0 => by subst y0; rw [cE_def] at h; revert h; by_cases x0 : x = 0 <;> simp [SE, x0]
    have a := parts (mv_ne 0 0 (up y) (EE f))
    rw [t2_mv] at a
    have b := parts (mv_ne 0 0 0 (sg y))
    rw [t3_mv] at b
    have b' : cE y (up y) ≠ .gt := by rw [← cC_sg]; exact b.2.2.2
    have c : cC (sg y) (sg (ta y f)) ≠ .gt := by rw [cC_sg]; exact (cE_T3 _ _ _).1 b' a.2.1
    exact (cC_T3 _ (sg y) _).2.1 (EE_low gy e) c
  · rfl
  · exact absurd h l
theorem ta_ta {x y : 𝔐.N} (e f : 𝔐.N) (g : x = 0 ∨ Gv x) (g' : y = 0 ∨ Gv y) : cE (ta x e) (ta y f) = sel (cE x y) .lt (cN e f) .gt := by
  by_cases l : cE x y = .gt
  · have l' : cE y x = .lt := by rw [cE_swap, l]; rfl
    rw [cE_swap, ta_ta' y f x e g (by rw [l']; simp), l, l']; rfl
  · exact ta_ta' x e y f g' l
theorem gv_or (h : HP i u) : jj i u = 0 ∨ Gv (jj i u) := by
  rcases hp_iff.mp h with rfl | ⟨e, -⟩
  · exact .inl (jj_seed _)
  · rw [e]; exact .inr (gv_jj _ _ _ _ _)

/-- What the images of parts give for scans: `cE` with V for the parts of u. -/
theorem JJ_sg (h : s = 0 ∨ op s ≠ 0) (g : Gv V) {v : 𝔐.N} (l : s ≠ 0 → cE (jj n (ato s)) V = cE (ato s) v) : cC (JJ n s) (sg V) = cC s (sg v) := by
  by_cases s0 : s = 0
  · rw [s0, JJ_nil, cC_zero (sg_ne _), cC_zero (sg_ne _)]
  · have h := h.resolve_left s0
    rw [JJ_ne n s0, sg, cC_at, ta_cmp g, l s0, sg, cC_ne s0 (tm_ne _ _ _), tl_tm]
    simp only [ST, h, if_false, op_tm, succ_ne_zero, ato_tm, pd_succ, xp_tm]
    cases cE (ato s) v
    · rfl
    · rcases cN_zero (xp s) with ⟨-, e0⟩ | ⟨-, e0⟩
      · rw [if_pos e0, e0, cN_refl, sel_eq, sel_eq, sel_eq]
        by_cases t0 : tl s = 0
        · rw [t0, JJ_nil]
        · rw [cC_nil _ t0, cC_nil _ (fun h => t0 (JJ_eq0.mp h))]
      · rw [if_neg e0, cN_nil _ e0]; rfl
    · rfl

section
variable {p q s p' q' s' m : 𝔐.N}
/-- The scan of q and s. -/
theorem sc2_jj (g : Gv V) (h : s = 0 ∨ op s ≠ 0) (a : cE (jj n q) V = cE q v) (l : s ≠ 0 → cE (jj n (ato s)) V = cE (ato s) v) : sc2 (jj n q) (JJ n s) V = sc2 q s v := by
  rw [sc2, sc2, a, JJ_sg h g l]; simp only [JJ_eq0]
/-- The core below an image of a higher stage. -/
theorem cr_less (g : Gv V) (nV : V = cr P Q S ∨ ∃ x, V = wr x) (b : ∃ x, V = wr x) (h : s = 0 ∨ op s ≠ 0) (c : cE (jj n p) V = cE p v) (a : cE (jj n q) V = cE q v) (l : s ≠ 0 → cE (jj n (ato s)) V = cE (ato s) v) :
    cE (cr (jj n p) (jj n q) (JJ n s)) V = sc1 p q s v := by
  obtain ⟨x, rfl⟩ := b
  rw [cr, wr, cE_less (by have := lt_succ_self (0 : 𝔐.N); rwa [_root_.zero_add] at this), ← wr, sc1, sc1, g.up, c, sc2_jj g h a l]
end

/-- **The comparator gives for the images what it gives for the expressions and the sums.** -/
theorem jj_all (k i : 𝔐.N) : ∀ w : 𝔐.N, fst w + snd w = k → (HP i (fst w) → HP i (snd w) → cE (jj i (fst w)) (jj i (snd w)) = cE (fst w) (snd w)) ∧ (HS i (fst w) → HS i (snd w) → cC (JJ i (fst w)) (JJ i (snd w)) = cC (fst w) (snd w)) := by
  refine strong3 (R := fun k i w => fst w + snd w = k → (HP i (fst w) → HP i (snd w) → cE (jj i (fst w)) (jj i (snd w)) = cE (fst w) (snd w)) ∧ (HS i (fst w) → HS i (snd w) → cC (JJ i (fst w)) (JJ i (snd w)) = cC (fst w) (snd w)))
    (by odd [ofn_cE.app2, ofn_cC.app2, fn_jj.app2, fn_JJ.app2, sig_hp.ap2, sig_hs.ap2]) (fun k ih i w e => ?_) k i
  have I {i a b : 𝔐.N} (l : a + b < k) : HP i a → HP i b → cE (jj i a) (jj i b) = cE a b := by have := (ih _ l i (pair a b) (by rw [fst_pair, snd_pair])).1; rwa [fst_pair, snd_pair] at this
  have I' {i a b : 𝔐.N} (l : a + b < k) : HS i a → HS i b → cC (JJ i a) (JJ i b) = cC a b := by have := (ih _ l i (pair a b) (by rw [fst_pair, snd_pair])).2; rwa [fst_pair, snd_pair] at this
  generalize fst w = u at e ⊢
  generalize snd w = v at e ⊢
  subst e
  constructor
  · intro hu hv
    rcases hp_iff.mp hu with rfl | ⟨eu, hu⟩
    · rw [jj_seed]
      rcases hp_iff.mp hv with rfl | ⟨ev, -⟩
      · rw [jj_seed]
      · rw [ev, (gv_jj _ _ _ _ _).pos, seed_mv]
    rcases hp_iff.mp hv with rfl | ⟨ev, hv⟩
    · rw [jj_seed, eu, cE_swap, (gv_jj _ _ _ _ _).pos, cE_swap, seed_mv]
    have u0 : u ≠ 0 := by rw [eu]; exact mv_ne _ _ _ _
    have v0 : v ≠ 0 := by rw [ev]; exact mv_ne _ _ _ _
    -- the parts of an expression against another one, at the stage of the first
    have key {u v : 𝔐.N} (u0 : u ≠ 0) (I : ∀ {i a b : 𝔐.N}, a + b < u + v → HP i a → HP i b → cE (jj i a) (jj i b) = cE a b)
        (hu : HP (hd u) (t1 u) ∧ HP (hd u) (t2 u) ∧ HS (hd u) (t3 u)) (hv : HP (hd u) v) : cE (jj (hd u) (t1 u)) (jj (hd u) v) = cE (t1 u) v ∧ cE (jj (hd u) (t2 u)) (jj (hd u) v) = cE (t2 u) v ∧
          (t3 u = 0 ∨ op (t3 u) ≠ 0) ∧ (t3 u ≠ 0 → cE (jj (hd u) (ato (t3 u))) (jj (hd u) v) = cE (ato (t3 u)) v) :=
      ⟨I (add_lt_add_left (t1_lt u0) v) hu.1 hv, I (add_lt_add_left (t2_lt u0) v) hu.2.1 hv, (hs_iff.mp hu.2.2).imp id And.left,
        fun s0 => I (add_lt_add_left ((ato_le _).trans_lt (t3_lt u0)) v) ((hs_iff.mp hu.2.2).resolve_left s0).2.1 hv⟩
    -- a lower stage on the left
    have less {u v : 𝔐.N} (u0 : u ≠ 0) (I : ∀ {i a b : 𝔐.N}, a + b < u + v → HP i a → HP i b → cE (jj i a) (jj i b) = cE a b) (eu : u = mv (hd u) (t1 u) (t2 u) (t3 u)) (ev : v = mv (hd v) (t1 v) (t2 v) (t3 v))
        (iu : i ≤ hd u) (hu : HP (hd u) (t1 u) ∧ HP (hd u) (t2 u) ∧ HS (hd u) (t3 u)) (hv : HP (hd v) v) (l : hd u < hd v) : cE (jj i u) (jj i v) = cE u v := by
      obtain ⟨k1, k2, k3, k4⟩ := key u0 I hu (hp_mono l.le hv)
      have g : Gv (jj (hd u) v) := by rw [ev]; exact gv_jj _ _ _ _ _
      have w : ∃ x, jj (hd u) v = wr x := by
        rw [ev, jj_mv]
        rcases zero_or_succ (mns (hd v) (hd u)) with z | ⟨z, e⟩
        · have := mns_add l.le; rw [z, _root_.add_zero] at this; exact absurd this l.ne
        · exact ⟨_, by rw [e, itw_succ]⟩
      have r := cr_less (P := 0) (Q := 0) (S := 0) g (.inr w) w k3 k1 k2 k4
      have eu' : jj i u = itw (mns (hd u) i) (cr (jj (hd u) (t1 u)) (jj (hd u) (t2 u)) (JJ (hd u) (t3 u))) := by conv_lhs => rw [eu, jj_mv]
      have ev' : jj i v = itw (mns (hd u) i) (jj (hd u) v) := by conv_lhs => rw [ev, jj_low iu l.le, ← ev]
      have := itw_cmp (mns (hd u) i) 0 0 (cr (jj (hd u) (t1 u)) (jj (hd u) (t2 u)) (JJ (hd u) (t3 u))) (jj (hd u) v)
      rw [_root_.add_zero, itw_zero, itw_zero] at this
      rw [eu', ev', this, r]
      conv_rhs => rw [eu, ev, cE_less l, ← ev]
    have wu : HP (hd u) (t1 u) ∧ HP (hd u) (t2 u) ∧ HS (hd u) (t3 u) := ⟨hu.2.1, hu.2.2.1, hu.2.2.2.1⟩
    have wv : HP (hd v) (t1 v) ∧ HP (hd v) (t2 v) ∧ HS (hd v) (t3 v) := ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
    have hu' : HP (hd u) u := hp_iff.mpr (.inr ⟨eu, le_rfl, hu.2⟩)
    have hv' : HP (hd v) v := hp_iff.mpr (.inr ⟨ev, le_rfl, hv.2⟩)
    rcases lt_trichotomy (hd u) (hd v) with l | l | l
    · exact less u0 I eu ev hu.1 wu hv' l
    · -- the same stage
      obtain ⟨-, a2, a3, a4⟩ := key u0 I wu (l ▸ hv')
      obtain ⟨-, b2, b3, b4⟩ := key v0 (v := u) (fun l => I (by rw [add_comm u v]; exact l)) wv (l ▸ hu')
      have eu' : jj (hd u) u = cr (jj (hd u) (t1 u)) (jj (hd u) (t2 u)) (JJ (hd u) (t3 u)) := (congrArg (jj (hd u)) eu).trans (jj_core _ _ _ _)
      have ev' : jj (hd u) v = cr (jj (hd u) (t1 v)) (jj (hd u) (t2 v)) (JJ (hd u) (t3 v)) := by rw [l]; exact (congrArg (jj (hd v)) ev).trans (jj_core _ _ _ _)
      have gu : Gv (jj (hd u) u) := by rw [eu']; exact gv_cr _ _ _
      have gv : Gv (jj (hd u) v) := by rw [ev']; exact gv_cr _ _ _
      rw [← l] at b2 b4 wv
      have low : cE (jj i u) (jj i v) = cE (jj (hd u) u) (jj (hd u) v) := by
        have := itw_cmp (mns (hd u) i) 0 0 (jj (hd u) u) (jj (hd u) v)
        rw [_root_.add_zero, itw_zero, itw_zero] at this
        rw [← this]
        congr 1
        · conv_lhs => rw [eu, jj_low hu.1 le_rfl, ← eu]
        · conv_lhs => rw [ev, jj_low hu.1 l.le, ← ev]
      rw [low]
      have R1 : cE (jj (hd u) u) (jj (hd u) v) = sel (cE (jj (hd u) (t1 u)) (jj (hd u) (t1 v))) (sc2 (jj (hd u) (t2 u)) (JJ (hd u) (t3 u)) (jj (hd u) v)) (sel (cE (jj (hd u) (t2 u)) (jj (hd u) (t2 v))) (cC (JJ (hd u) (t3 u)) (sg (jj (hd u) v)))
          (cC (JJ (hd u) (t3 u)) (JJ (hd u) (t3 v))) (cC (JJ (hd u) (t3 v)) (sg (jj (hd u) u))).swap) (sc2 (jj (hd u) (t2 v)) (JJ (hd u) (t3 v)) (jj (hd u) u)).swap := by
        conv_lhs => rw [eu', ev', cr, cr, cE_same, cE_up, ← cr, ← cr, ← eu', ← ev']
      have R2 : cE u v = sel (cE (t1 u) (t1 v)) (sc2 (t2 u) (t3 u) v) (sel (cE (t2 u) (t2 v)) (cC (t3 u) (sg v)) (cC (t3 u) (t3 v)) (cC (t3 v) (sg u)).swap) (sc2 (t2 v) (t3 v) u).swap := by
        conv_lhs => rw [eu, ev, ← l, cE_same, ← eu, l, ← ev]
      rw [R1, R2, I (add_lt_add (t1_lt u0) (t1_lt v0)) wu.1 wv.1, I (add_lt_add (t2_lt u0) (t2_lt v0)) wu.2.1 wv.2.1, I' (add_lt_add (t3_lt u0) (t3_lt v0)) wu.2.2 wv.2.2,
        sc2_jj gv a3 a2 a4, sc2_jj gu b3 b2 b4, JJ_sg a3 gv a4, JJ_sg b3 gu b4]
    · have := less v0 (fun l => I (by rw [add_comm u v]; exact l)) ev eu hv.1 wv hu' l
      rw [cE_swap, this, ← cE_swap]
  · intro hu hv
    by_cases u0 : u = 0
    · rw [u0, JJ_nil]
      by_cases v0 : v = 0
      · rw [v0, JJ_nil]
      · rw [cC_zero (fun h => v0 (JJ_eq0.mp h)), cC_zero v0]
    by_cases v0 : v = 0
    · rw [v0, JJ_nil, cC_nil _ (fun h => u0 (JJ_eq0.mp h)), cC_nil _ u0]
    obtain ⟨a1, a2, a3⟩ := (hs_iff.mp hu).resolve_left u0
    obtain ⟨b1, b2, b3⟩ := (hs_iff.mp hv).resolve_left v0
    rw [JJ_ne i u0, JJ_ne i v0, cC_at, ta_ta _ _ (gv_or a2) (gv_or b2), I (add_lt_add (ato_lt u0) (ato_lt v0)) a2 b2, I' (add_lt_add (tl_lt u0) (tl_lt v0)) a3 b3, cC_ne u0 v0]
    simp only [ST, a1, b1, if_false]
/-- **The order of the expressions is kept, in both directions.** -/
theorem jj_cmp (h : HP i u) (k : HP i v) : cE (jj i u) (jj i v) = cE u v := by have := (jj_all _ i (pair u v) rfl).1; rw [fst_pair, snd_pair] at this; exact this h k

/-! ### The images are in M -/

theorem mo_uS : Mo (uS s) ↔ Ms s := by rw [uS, mo_mv]; simp
theorem ms_sg : Ms (sg x) ↔ Mo x := by rw [ms_iff]; simp [sg, one_ne]
theorem mo_up : Mo (up x) ↔ Mo x := mo_uS.trans ms_sg
theorem ms_at : Ms (tm (x + 1) 0 s) ↔ (s = 0 ∨ ST cE s (tm (x + 1) 0 s) ≠ .gt) ∧ Mo x ∧ Ms s := by rw [ms_iff]; simp [one_ne]
theorem mo_num (k : 𝔐.N) : Mo (num k) := by
  refine strong1 (R := fun k => Mo (num k)) (by rdd [sig_mo.ap1, fn_num.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [num_zero]; exact mo_seed
  · rw [num_succ, mo_up]; exact ih k (lt_succ_self k)
theorem ms_EE (e : 𝔐.N) : NF e → Ms (EE e) := by
  refine strong1 (R := fun e => NF e → Ms (EE e)) (by rdd [sig_ms.ap1, fn_EE.app1, sig_nf.ap1]) (fun e ih h => ?_) e
  rcases nf_iff.mp h with rfl | ⟨eq, h1, h2, h3⟩
  · rw [EE_zero]; exact ms_nil
  have e0 : e ≠ 0 := by rw [eq]; exact om_ne _ _ _
  rw [EE_ne e0, ms_at]
  refine ⟨?_, ?_, ih _ (re_lt e0) h2⟩
  · by_cases r0 : tl (tl e) = 0
    · left; rw [r0, EE_zero]
    · right
      have b : cN (hd (tl (tl e))) (hd e) = .lt := h3.resolve_left r0
      rw [EE_ne r0, ST_at, EA_cmp (EE_cmp _ _), b]; simp
  · rw [EA, mo_mv]; exact ⟨.inl rfl, mo_seed, mo_uS.mpr (ih _ (ex_lt e0) h1), ms_sg.mpr (mo_num _)⟩
theorem mo_itw (h : Mo x) (k : 𝔐.N) : Mo (itw k x) := by
  refine strong1 (R := fun k => Mo (itw k x)) (by rdd [sig_mo.ap1, fn_itw.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [itw_zero]
  · rw [itw_succ, wr, mo_mv]; exact ⟨.inr (.inl ⟨rfl, rfl⟩), mo_seed, mo_seed, ms_sg.mpr (ih k (lt_succ_self k))⟩
/-- **The images are in M.** -/
theorem mo_all (u : 𝔐.N) : ∀ i, (HP i u → Mo (jj i u)) ∧ (HS i u → Go u → Ms (JJ i u)) := by
  refine strong2 (R := fun u i => (HP i u → Mo (jj i u)) ∧ (HS i u → Go u → Ms (JJ i u))) (by rdd [sig_mo.ap1, sig_ms.ap1, fn_jj.app2, fn_JJ.app2, sig_hp.ap2, sig_hs.ap2, sig_go.ap1]) (fun u ih i => ⟨fun h => ?_, fun h g => ?_⟩) u
  · rcases hp_iff.mp h with rfl | ⟨e, h1, h2, h3, h4, h5⟩
    · rw [jj_seed]; exact mo_seed
    have u0 : u ≠ 0 := by rw [e]; exact mv_ne _ _ _ _
    rw [e, jj_mv]
    exact mo_itw (mo_mv.mpr ⟨.inl rfl, mo_up.mpr ((ih _ (t1_lt u0) _).1 h2), (ih _ (t2_lt u0) _).1 h3, (ih _ (t3_lt u0) _).2 h4 h5⟩) _
  · by_cases u0 : u = 0
    · rw [u0, JJ_nil]; exact ms_nil
    obtain ⟨-, a2, a3⟩ := (hs_iff.mp h).resolve_left u0
    obtain ⟨-, b2, b3, b4⟩ := (go_iff.mp g).resolve_left u0
    rw [JJ_ne i u0, ms_at]
    refine ⟨?_, mo_mv.mpr ⟨.inl rfl, mo_seed, mo_up.mpr ((ih _ (ato_lt u0) _).1 a2), ms_EE _ b2⟩, (ih _ (tl_lt u0) _).2 a3 b4⟩
    by_cases t0 : tl u = 0
    · left; rw [t0, JJ_nil]
    · right
      obtain ⟨c1, c2, -⟩ := (hs_iff.mp a3).resolve_left t0
      have b := b3.resolve_left t0
      rw [JJ_ne i t0, ST_at, ta_ta _ _ (gv_or c2) (gv_or a2), jj_cmp c2 a2, cN_refl]
      have o : op u ≠ 0 := ((hs_iff.mp h).resolve_left u0).1
      simp only [ST, c1, o, if_false] at b
      revert b; cases cE (ato (tl u)) (ato u) <;> cases cN (xp (tl u)) (xp u) <;> simp
theorem mo_jj (h : HP i u) : Mo (jj i u) := (mo_all u i).1 h

/-! ### An upper bound -/

/-- ⟨2; 0, 0; 0⟩, above all images. -/
def KM : 𝔐.N := mv (1 + 1) 0 0 0
theorem mo_KM : Mo (KM : 𝔐.N) := mo_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), mo_seed, mo_seed, ms_nil⟩
theorem gv_KM : Gv (KM : 𝔐.N) := ⟨_, _, _, _, rfl, .inl (succ_ne_zero _)⟩
theorem wr_top (h : cE x KM = .lt) : cE (wr x) KM = .lt := by
  rw [wr, KM, cE_less (lt_succ_self 1), ← KM, sc1, gv_KM.pos, sel_lt, sc2, gv_KM.pos, sel_lt, cC_sg, h]
theorem jj_top (u : 𝔐.N) : ∀ i, HP i u → cE (jj i u) KM = .lt := by
  refine strong2 (R := fun u i => HP i u → cE (jj i u) KM = .lt) (by odd [OFn.sig, ofn_cE.app2, fn_jj.app2, sig_hp.ap2]) (fun u ih i h => ?_) u
  rcases hp_iff.mp h with rfl | ⟨e, h1, h2, h3, h4, h5⟩
  · rw [jj_seed]; exact gv_KM.pos
  have u0 : u ≠ 0 := by rw [e]; exact mv_ne _ _ _ _
  have s : cC (JJ (hd u) (t3 u)) (sg KM) = .lt := by
    by_cases s0 : t3 u = 0
    · rw [s0, JJ_nil]; exact cC_zero (sg_ne _)
    · rw [JJ_ne _ s0]
      refine cC_sg_lt ?_ _ _
      rw [ta_cmp gv_KM, ih _ ((ato_le _).trans_lt (t3_lt u0)) _ ((hs_iff.mp h4).resolve_left s0).2.1]; rfl
  have c : cE (cr (jj (hd u) (t1 u)) (jj (hd u) (t2 u)) (JJ (hd u) (t3 u))) KM = .lt := by
    rw [cr, KM, cE_less (lt_of_lt_of_le (lt_succ_self 0) (by rw [_root_.zero_add]; exact (lt_succ_self 1).le)), ← KM, sc1, gv_KM.up, ih _ (t1_lt u0) _ h2, sel_lt, sc2, ih _ (t2_lt u0) _ h3, sel_lt, s]
  rw [e, jj_mv]
  refine strong1 (R := fun k => cE (itw k (cr (jj (hd u) (t1 u)) (jj (hd u) (t2 u)) (JJ (hd u) (t3 u)))) KM = .lt) (by odd [OFn.sig, ofn_cE.app2, fn_itw.app2]) (fun k ih => ?_) _
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [itw_zero]
  · rw [itw_succ]; exact wr_top (ih k (lt_succ_self k))
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.jj_cmp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.mo_jj
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.jj_top
