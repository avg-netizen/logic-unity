import LogicUnity.CrossRepo.RoadWeakBaseCovUpOrd
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 2: names for sets of labels, and their values

After `cover-order/PROOF.md`, section 3, in a form with finite descriptions only. Two kinds of sets, each with a name (a number):
* sets of label trees: 0 is E (all trees); `nS m M` = S_F with F(d) free for d < m, and for d ≥ m by the list M of segments (`nB T n`: "F(d) = T for d < k", n = k + 1, or n = 0 without a bound), the highest segment first; `nD W` = the trees that have a reading as a word in the set W;
* sets of words, given by the list of their parts: `nC X Y` (a word of X, then one of Y), `nE` (the empty word), `nL T` (one letter from T), `nB T n` (one letter that is a label b in T with rd b < k; n = k + 1, or n = 0 without a bound), `nW X` (all words over X).
PROOF.md has for F one member for each depth d < M and a last one for all others. With segments a cut makes at most one new member, and not a number of copies that depends on the tree.
* `v T`, for a tree name or a part, is an expression; `V X`, for a list of parts, is the sum of their values. `v 0` = ℓ.
* `kx_v`: the values are built from the seed by F. **`ml_v`**: they are expressions of M_ℓ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d q' s' X Y M T T' X' Y' M' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob hiding V A V_def V_ne fn_V

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The names -/

/-- The first numbers of the model. -/
def sc : ℕ → 𝔐.N
  | 0 => 0
  | n + 1 => sc n + 1
theorem sc_inj {i j : ℕ} : (sc i : 𝔐.N) = sc j ↔ i = j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => simp
    | succ j => simp only [sc]; exact iff_of_false (succ_ne_zero _).symm (by omega)
  | succ i ih => cases j with
    | zero => simp only [sc]; exact iff_of_false (succ_ne_zero _) (by omega)
    | succ j =>
      have : (sc (i + 1) : 𝔐.N) = sc (j + 1) ↔ (sc i : 𝔐.N) = sc j := ⟨fun h => by have := congrArg pd h; simpa only [sc, pd_succ] using this, fun h => by simp only [sc, h]⟩
      rw [this, ih]; omega
def nC (X Y : 𝔐.N) : 𝔐.N := node (sc 0) X Y 0
def nE : 𝔐.N := node (sc 1) 0 0 0
def nL (T : 𝔐.N) : 𝔐.N := node (sc 2) T 0 0
def nB (T n : 𝔐.N) : 𝔐.N := node (sc 3) T n 0
def nW (X : 𝔐.N) : 𝔐.N := node (sc 4) X 0 0
def nD (X : 𝔐.N) : 𝔐.N := node (sc 5) X 0 0
def nS (m M : 𝔐.N) : 𝔐.N := node (sc 6) m M 0

/-! ### The values -/

/-- F q s with one more seed in the sum: so it is never ≡ to an atom of s. -/
noncomputable def H (q s : 𝔐.N) : 𝔐.N := F q (Wob.ins (at' 0) s)
theorem fn_H : Fn fun v : Fin 2 → 𝔐.N => H (v 0) (v 1) := by unfold H; rdd [fn_F.app2, Wob.fn_ins.app2]
/-- The sum with one atom. -/
noncomputable def I (x s : 𝔐.N) : 𝔐.N := Wob.ins (at' x) s
theorem fn_I : Fn fun v : Fin 2 → 𝔐.N => I (v 0) (v 1) := by unfold I at'; rdd [Wob.fn_ins.app2]
open Classical in
/-- The value of the bound n of a set of labels. -/
noncomputable def nu (n : 𝔐.N) : 𝔐.N := if n = 0 then H 0 (I (F 0 0) 0) else Nj (pd n)
theorem fn_nu : Fn fun v : Fin 1 → 𝔐.N => nu (v 0) := by unfold nu; tdd [fn_H.app2, fn_I.app2, fn_F.app2, fn_Nj.app1, fn_rs.app1]
section
variable (f g : 𝔐.N → 𝔐.N)
open Classical in
/-- One step of the value of a list. -/
noncomputable def sV (X : 𝔐.N) : 𝔐.N := if X = 0 then 0 else I (g (hd X)) (f (tl X))
open Classical in
/-- One step of the value of a part or a tree name. -/
noncomputable def sv (X : 𝔐.N) : 𝔐.N :=
  if X = 0 then Cml.ell else
  if lb X = sc 0 then H 0 (I (H 0 (f (t1 X))) (I (H 0 (f (t2 X))) 0)) else
  if lb X = sc 1 then 0 else
  if lb X = sc 2 then H 0 (I (g (t1 X)) 0) else
  if lb X = sc 3 then H 0 (I (g (t1 X)) (I (nu (t2 X)) 0)) else
  if lb X = sc 4 then H (Nj 0) (f (t1 X)) else
  if lb X = sc 5 then H 0 (f (t1 X)) else
  if lb X = sc 6 then H (Nj (t1 X + 1)) (f (t2 X)) else Cml.ell
end
section
attribute [local irreducible] sc H I nu Nj Cml.ell
theorem fn_step : Fn fun x : Fin 2 → 𝔐.N => pair (sV (fun y => fst (ent (x 1) y)) (fun y => snd (ent (x 1) y)) (x 0)) (sv (fun y => fst (ent (x 1) y)) (fun y => snd (ent (x 1) y)) (x 0)) := by
  have l (c : 𝔐.N) : Sig0 𝔐 fun x : Fin 2 → 𝔐.N => lb (x 0) = c := by tdd
  have z : Sig0 𝔐 fun x : Fin 2 → 𝔐.N => x 0 = 0 := by tdd
  have f {t : 𝔐.N → 𝔐.N} (h : Fn fun x : Fin 1 → 𝔐.N => t (x 0)) : Fn fun x : Fin 2 → 𝔐.N => fst (ent (x 1) (t (x 0))) := by have := h.app1 (.var (n := 2) 0); tdd [this]
  have g {t : 𝔐.N → 𝔐.N} (h : Fn fun x : Fin 1 → 𝔐.N => t (x 0)) : Fn fun x : Fin 2 → 𝔐.N => snd (ent (x 1) (t (x 0))) := by have := h.app1 (.var (n := 2) 0); tdd [this]
  have f1 : Fn fun x : Fin 1 → 𝔐.N => t1 (x 0) := by tdd
  have f2 : Fn fun x : Fin 1 → 𝔐.N => t2 (x 0) := by tdd
  have fh : Fn fun x : Fin 1 → 𝔐.N => hd (x 0) := by tdd
  have ft : Fn fun x : Fin 1 → 𝔐.N => tl (x 0) := by tdd
  have c (a : 𝔐.N) : Fn fun _ : Fin 2 → 𝔐.N => a := .const a
  have H' {a b : (Fin 2 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => H (a x) (b x) := fn_H.app2 h k
  have I' {a b : (Fin 2 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => I (a x) (b x) := fn_I.app2 h k
  unfold sV sv
  refine .pair (.ite z (c _) (I' (g fh) (f ft))) (.ite z (c _) (.ite (l _) (H' (c _) (I' (H' (c _) (f f1)) (I' (H' (c _) (f f2)) (c _)))) (.ite (l _) (c _) (.ite (l _) (H' (c _) (I' (g f1) (c _)))
    (.ite (l _) (H' (c _) (I' (g f1) (I' (fn_nu.app1 (f2.app1 (.var 0))) (c _)))) (.ite (l _) (H' (c _) (f f1)) (.ite (l _) (H' (c _) (f f1)) (.ite (l _) (H' (fn_Nj.app1 ?_) (f f2)) (c _)))))))))
  tdd
end
theorem val_ex : ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ ∀ X, G X = pair (sV (fun x => fst (G x)) (fun x => snd (G x)) X) (sv (fun x => fst (G x)) (fun x => snd (G x)) X) := by
  obtain ⟨G, hG, e⟩ := rec_one (𝔐 := 𝔐) (H := fun X s => pair (sV (fun x => fst (ent s x)) (fun x => snd (ent s x)) X) (sv (fun x => fst (ent s x)) (fun x => snd (ent s x)) X)) fn_step
  refine ⟨G, hG, fun X => ?_⟩
  obtain ⟨s, h, val⟩ := e X
  rw [h]
  by_cases X0 : X = 0
  · simp only [sV, sv, if_pos X0]
  · simp only [sV, sv, val _ (hd_lt X0), val _ (tl_lt X0), val _ (t1_lt X0), val _ (t2_lt X0)]
/-- **The value of a list of parts.** -/
noncomputable def V (X : 𝔐.N) : 𝔐.N := fst (val_ex.choose X)
/-- **The value of a tree name or a part.** -/
noncomputable def v (X : 𝔐.N) : 𝔐.N := snd (val_ex.choose X)
theorem fn_V : Fn fun x : Fin 1 → 𝔐.N => V (x 0) := by have := (val_ex (𝔐 := 𝔐)).choose_spec.1; unfold V; rdd [this.app1]
theorem fn_v : Fn fun x : Fin 1 → 𝔐.N => v (x 0) := by have := (val_ex (𝔐 := 𝔐)).choose_spec.1; unfold v; rdd [this.app1]
theorem V_eq (X : 𝔐.N) : V X = sV V v X := by have := congrArg fst (val_ex.choose_spec.2 X); rwa [fst_pair] at this
theorem v_eq (X : 𝔐.N) : v X = sv V v X := by have := congrArg snd (val_ex.choose_spec.2 X); rwa [snd_pair] at this
@[simp] theorem V_nil : V (0 : 𝔐.N) = 0 := by rw [V_eq, sV, if_pos rfl]
@[simp] theorem V_cons (b X : 𝔐.N) : V (cons b X) = I (v b) (V X) := by rw [V_eq, sV, if_neg (cons_ne _ _), hd_cons, tl_cons]
@[simp] theorem v_E : v (0 : 𝔐.N) = Cml.ell := by rw [v_eq, sv, if_pos rfl]
@[simp] theorem v_nC (X Y : 𝔐.N) : v (nC X Y) = H 0 (I (H 0 (V X)) (I (H 0 (V Y)) 0)) := by rw [v_eq, sv, nC, if_neg (node_ne _ _ _ _)]; simp only [lb_node, t1_node, t2_node, if_true]
@[simp] theorem v_nE : v (nE : 𝔐.N) = 0 := by rw [v_eq, sv, nE, if_neg (node_ne _ _ _ _)]; simp [lb_node, sc_inj]
@[simp] theorem v_nL (T : 𝔐.N) : v (nL T) = H 0 (I (v T) 0) := by rw [v_eq, sv, nL, if_neg (node_ne _ _ _ _)]; simp [lb_node, t1_node, sc_inj]
@[simp] theorem v_nB (T n : 𝔐.N) : v (nB T n) = H 0 (I (v T) (I (nu n) 0)) := by rw [v_eq, sv, nB, if_neg (node_ne _ _ _ _)]; simp [lb_node, t1_node, t2_node, sc_inj]
@[simp] theorem v_nW (X : 𝔐.N) : v (nW X) = H (Nj 0) (V X) := by rw [v_eq, sv, nW, if_neg (node_ne _ _ _ _)]; simp [lb_node, t1_node, sc_inj]
@[simp] theorem v_nD (X : 𝔐.N) : v (nD X) = H 0 (V X) := by rw [v_eq, sv, nD, if_neg (node_ne _ _ _ _)]; simp [lb_node, t1_node, sc_inj]
@[simp] theorem v_nS (m M : 𝔐.N) : v (nS m M) = H (Nj (m + 1)) (V M) := by rw [v_eq, sv, nS, if_neg (node_ne _ _ _ _)]; simp [lb_node, t1_node, t2_node, sc_inj]

/-! ### The values are of stage 0 and below ℓ -/

theorem kx_H (h : Ks s) : Kx (H q s) := kx_F.mpr ⟨nq_ins s, ks_ins kx_seed h⟩
theorem ks_I (h : Kx x) (k : Ks s) : Ks (I x s) := ks_ins h k
theorem kx_nu (n : 𝔐.N) : Kx (nu n) := by
  unfold nu; split_ifs
  · exact kx_H (ks_I (kx_F.mpr ⟨nq_nil, ks_nil⟩) ks_nil)
  · exact kx_nj _
theorem kx_ell : Kx (Cml.ell : 𝔐.N) := by rw [ell_F]; exact kx_F.mpr ⟨nq_nil, ks_nil⟩
theorem ks_V_kx_v (X : 𝔐.N) : Ks (V X) ∧ Kx (v X) := by
  refine strong1 (R := fun X => Ks (V X) ∧ Kx (v X)) ((sig_ks.ap1 (fn_V.app1 (.var 0))).and (sig_kx.ap1 (fn_v.app1 (.var 0)))) (fun X ih => ?_) X
  by_cases X0 : X = 0
  · rw [X0, V_nil, v_E]; exact ⟨ks_nil, kx_ell⟩
  refine ⟨?_, ?_⟩
  · rw [V_eq, sV, if_neg X0]; exact ks_I (ih _ (hd_lt X0)).2 (ih _ (tl_lt X0)).1
  · have i1 := ih _ (t1_lt X0); have i2 := ih _ (t2_lt X0)
    rw [v_eq, sv, if_neg X0]; split_ifs
    · exact kx_H (ks_I (kx_H i1.1) (ks_I (kx_H i2.1) ks_nil))
    · exact kx_seed
    · exact kx_H (ks_I i1.2 ks_nil)
    · exact kx_H (ks_I i1.2 (ks_I (kx_nu _) ks_nil))
    · exact kx_H i1.1
    · exact kx_H i1.1
    · exact kx_H i2.1
    · exact kx_ell
theorem ks_V (X : 𝔐.N) : Ks (V X) := (ks_V_kx_v X).1
theorem kx_v (X : 𝔐.N) : Kx (v X) := (ks_V_kx_v X).2

/-! ### Comparisons -/

theorem H_cmp (q s s' : 𝔐.N) : cE (H q s) (H q s') = cC s s' := by rw [H, H, F_same, Wob.ins_cmp]
theorem I_cmp (x s s' : 𝔐.N) : cC (I x s) (I x s') = cC s s' := Wob.ins_cmp _ _ _
theorem I_lt (h : cE x y = .lt) (s : 𝔐.N) : cC (I x s) (I y s) = .lt := Wob.ins_lt (by rw [cT_at, h]) s
theorem I_comm_lt (h : cE x y = .lt) (k : cE z y = .lt) (s : 𝔐.N) : cC (I x (I z s)) (I y s) = .lt :=
  Wob.insL_lt [at' x, at' z] (at' y) s (by simp [cT_at, h, k])
theorem I_drop (y s : 𝔐.N) : cC s (I y s) = .lt := Wob.lt_ins _ _
theorem bd_I : Bd (I x s) u ↔ cE x u = .lt ∧ Bd s u := by rw [I, Wob.bd_ins, cT_at]
theorem H_ne (q s : 𝔐.N) : H q s ≠ 0 := F_ne _ _
/-- The atoms of s are below H q s. -/
theorem bd_H (h : Ks s) (q : 𝔐.N) : Bd s (H q s) := (bd_I.mp (bd_self (q := q) (nq_ins s) (ks_ins kx_seed h))).2
/-- H q′ s′ < F q s, if q′ < q and the atoms of s′ are below F q s. -/
theorem H_less (h : cE q' q = .lt) (k : Bd s' (F q s)) : cE (H q' s') (F q s) = .lt := F_less h (bd_I.mpr ⟨F_pos _ _, k⟩)
theorem lt_eq (h : cE x y = .lt) (k : cE y z ≠ .gt) : cE x z = .lt := (cE_T3 x y z).2.1 h k


/-! ### The values are in M_ℓ -/

theorem mls_cons : Cml.Mls (cons (at' d) s) ↔ (s = 0 ∨ cT (hd s) (at' d) ≠ .gt) ∧ Cml.Ml d ∧ Cml.Mls s := by
  rw [Cml.mls_iff, ST_cT, tl_cons, hd_cons]
  have o : op (cons (at' d) s) = d + 1 := by simp [op, at']
  have e : cons (at' d) s = tm (d + 1) 0 s := rfl
  rw [ato, o, pd_succ]
  simp [e, one_ne]
theorem mls_I {d s : 𝔐.N} (h : Cml.Ml d) (k : Cml.Mls s) : Cml.Mls (I d s) := by
  unfold I
  refine strong1 (R := fun s => Cml.Mls s → Cml.Mls (Wob.ins (at' d) s)) (by rdd [Cml.sig_mls.ap1, Wob.fn_ins.app2]) (fun s ih k => ?_) s k
  by_cases s0 : s = 0
  · rw [s0, Wob.ins_nil]; exact mls_cons.mpr ⟨.inl rfl, h, Cml.mls_nil⟩
  by_cases c : cT (at' d) (hd s) = .gt
  · rw [Wob.ins_gt s0 c]; exact mls_cons.mpr ⟨.inr (by rw [cT_swap, c]; simp), h, k⟩
  · obtain ⟨o, e, b, a1, a2⟩ := (Cml.mls_iff.mp k).resolve_left s0
    have eh : hd s = at' (ato s) := by
      have : hd s = cons (op s) 0 := by conv_lhs => rw [e]
                                        simp [tm]
      rw [this, at', ato, pd_add o]
    rw [Wob.ins_le s0 c, eh, mls_cons]
    refine ⟨.inr ?_, a1, ih _ (tl_lt s0) a2⟩
    rw [← eh]
    rcases hd_ins (at' d) (tl s) with q | ⟨n, q⟩ <;> rw [q]
    · exact c
    · rw [← ST_cT]; exact b.resolve_left n
theorem ml_F : Cml.Ml (F q s) ↔ Cml.Ml q ∧ Cml.Mls s := by rw [F, Cml.ml_mv]; simp
theorem ml_H (h : Cml.Ml q) (k : Cml.Mls s) : Cml.Ml (H q s) := ml_F.mpr ⟨h, mls_I Cml.ml_seed k⟩
theorem mls_rs (n : 𝔐.N) : Cml.Mls (rs n) := by
  refine strong1 (R := fun n => Cml.Mls (rs n)) (Cml.sig_mls.ap1 (fn_rs.app1 (.var 0))) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩
  · rw [rs_zero]; exact Cml.mls_nil
  · rw [rs_succ]
    refine mls_cons.mpr ⟨?_, Cml.ml_seed, ih m (lt_succ_self m)⟩
    rcases zero_or_succ m with rfl | ⟨l, rfl⟩
    · exact .inl rs_zero
    · right; rw [rs_succ, hd_cons, cT_refl]; simp
theorem ml_Nj (j : 𝔐.N) : Cml.Ml (Nj j) := ml_F.mpr ⟨Cml.ml_seed, mls_rs j⟩
theorem ml_nu (n : 𝔐.N) : Cml.Ml (nu n) := by
  unfold nu; split_ifs
  · exact ml_H Cml.ml_seed (mls_I (ml_F.mpr ⟨Cml.ml_seed, Cml.mls_nil⟩) Cml.mls_nil)
  · exact ml_Nj _
theorem ml_V_v (X : 𝔐.N) : Cml.Mls (V X) ∧ Cml.Ml (v X) := by
  refine strong1 (R := fun X => Cml.Mls (V X) ∧ Cml.Ml (v X)) ((Cml.sig_mls.ap1 (fn_V.app1 (.var 0))).and (Cml.sig_ml.ap1 (fn_v.app1 (.var 0)))) (fun X ih => ?_) X
  have z := Cml.ml_seed (𝔐 := 𝔐)
  by_cases X0 : X = 0
  · rw [X0, V_nil, v_E]; exact ⟨Cml.mls_nil, Cml.ml_ell⟩
  refine ⟨?_, ?_⟩
  · rw [V_eq, sV, if_neg X0]; exact mls_I (ih _ (hd_lt X0)).2 (ih _ (tl_lt X0)).1
  · have i1 := ih _ (t1_lt X0); have i2 := ih _ (t2_lt X0)
    rw [v_eq, sv, if_neg X0]; split_ifs
    · exact ml_H z (mls_I (ml_H z i1.1) (mls_I (ml_H z i2.1) Cml.mls_nil))
    · exact z
    · exact ml_H z (mls_I i1.2 Cml.mls_nil)
    · exact ml_H z (mls_I i1.2 (mls_I (ml_nu _) Cml.mls_nil))
    · exact ml_H (ml_Nj _) i1.1
    · exact ml_H z i1.1
    · exact ml_H (ml_Nj _) i2.1
    · exact Cml.ml_ell
/-- **The values of the names are expressions of M_ℓ.** -/
theorem ml_v (X : 𝔐.N) : Cml.Ml (v X) := (ml_V_v X).2

end LogicUnity.CrossRepo.WeakBase.Cup
