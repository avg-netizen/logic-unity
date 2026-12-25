import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabDef
import LogicUnity.CrossRepo.RoadWeakBaseGamUpVal

/-!
# WEAK BASE, the well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 2: values, and why they go down

After `nt-order/PROOF.md`, section 3. In every model of RCA₀.
* `vp b`, `Vl X`: the value of a part, the sum of the values for a list. v(X × Y) = G(G(X), G(Y)), v(X*) = φ₁(X), **v(T(A,C)) = φ_{G(A)}(C)**, v(Lab) = Γ; each argument with one more seed (`Cup.H`).
* `q1`, `q2`, `Qt`: the quotients. **`val_dn`**: for t in b both parts of b/t have smaller values than b, and for t in X the list X/t has a smaller value than X (Lemma 3 and Lemma 4, the values).
* `Clo u`: u is closed under φ₀ and φ₁; **`ix_lt`**: an expression below the index q is below φ_q(s).
* `mg_vp`: the values are in M_Γ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Rk
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k m n p q r s t u v w x y z a b c d e x' y' A C X Y Z T T' X' Y' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob hiding V A V_def V_ne fn_V
open Cup (sc sc_inj F H I fn_H fn_I fn_F fn_Nj Nj F_cmp F_same F_less F_ne F_pos H_ne H_cmp H_less I_cmp I_lt I_comm_lt bd_I bd_H Kx Ks kx_F kx_H ks_I kx_seed ks_nil ks_ins ks_cons ks_cases kx_cases nq_nil sig_kx sig_ks Cd nj0 bd_mono bd_self nq_ins)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The values -/

section
variable (f g : 𝔐.N → 𝔐.N)
open Classical in
/-- One step of the value of a part, for given values g of parts and f of lists. -/
noncomputable def sv (X : 𝔐.N) : 𝔐.N :=
  if X = 0 then 0 else
  if lb X = sc 1 then Nj 0 else
  if lb X = sc 2 then H 0 (I (H 0 (f (t1 X))) (I (H 0 (f (t2 X))) 0)) else
  if lb X = sc 3 then H (Nj 0) (f (t1 X)) else
  if lb X = sc 4 then H (H 0 (f (t1 X))) (f (t2 X)) else Ntg.gam
end
section
attribute [local irreducible] sc H I Nj Ntg.gam
theorem fn_step : Fn fun x : Fin 2 → 𝔐.N => pair (Cup.sV (fun y => fst (ent (x 1) y)) (fun y => snd (ent (x 1) y)) (x 0)) (sv (fun y => fst (ent (x 1) y)) (x 0)) := by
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
  unfold Cup.sV sv
  exact .pair (.ite z (c _) (I' (g fh) (f ft))) (.ite z (c _) (.ite (l _) (c _) (.ite (l _) (H' (c _) (I' (H' (c _) (f f1)) (I' (H' (c _) (f f2)) (c _))))
    (.ite (l _) (H' (c _) (f f1)) (.ite (l _) (H' (H' (c _) (f f1)) (f f2)) (c _))))))
end
theorem val_ex : ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ ∀ X, G X = pair (Cup.sV (fun x => fst (G x)) (fun x => snd (G x)) X) (sv (fun x => fst (G x)) X) := by
  obtain ⟨G, hG, e⟩ := rec_one (𝔐 := 𝔐) (H := fun X s => pair (Cup.sV (fun x => fst (ent s x)) (fun x => snd (ent s x)) X) (sv (fun x => fst (ent s x)) X)) fn_step
  refine ⟨G, hG, fun X => ?_⟩
  obtain ⟨s, h, val⟩ := e X
  rw [h]
  by_cases X0 : X = 0
  · simp only [Cup.sV, sv, if_pos X0]
  · simp only [Cup.sV, sv, val _ (hd_lt X0), val _ (tl_lt X0), val _ (t1_lt X0), val _ (t2_lt X0)]
/-- **The value of a list of parts.** -/
noncomputable def Vl (X : 𝔐.N) : 𝔐.N := fst (val_ex.choose X)
/-- **The value of a part.** -/
noncomputable def vp (X : 𝔐.N) : 𝔐.N := snd (val_ex.choose X)
theorem fn_Vl : Fn fun x : Fin 1 → 𝔐.N => Vl (x 0) := by have := (val_ex (𝔐 := 𝔐)).choose_spec.1; unfold Vl; rdd [this.app1]
theorem fn_vp : Fn fun x : Fin 1 → 𝔐.N => vp (x 0) := by have := (val_ex (𝔐 := 𝔐)).choose_spec.1; unfold vp; rdd [this.app1]
theorem Vl_eq (X : 𝔐.N) : Vl X = Cup.sV Vl vp X := by have := congrArg fst (val_ex.choose_spec.2 X); rwa [fst_pair] at this
theorem vp_eq (X : 𝔐.N) : vp X = sv Vl X := by have := congrArg snd (val_ex.choose_spec.2 X); rwa [snd_pair] at this
@[simp] theorem Vl_nil : Vl (0 : 𝔐.N) = 0 := by rw [Vl_eq, Cup.sV, if_pos rfl]
@[simp] theorem Vl_cons (b X : 𝔐.N) : Vl (cons b X) = I (vp b) (Vl X) := by rw [Vl_eq, Cup.sV, if_neg (cons_ne _ _), hd_cons, tl_cons]
@[simp] theorem vp_nil : vp (0 : 𝔐.N) = 0 := by rw [vp_eq, sv, if_pos rfl]
@[simp] theorem vp_U : vp (pU : 𝔐.N) = Nj 0 := by rw [vp_eq, sv, pU, if_neg (nd_ne _ _ _)]; simp
@[simp] theorem vp_P (X Y : 𝔐.N) : vp (pP X Y) = H 0 (I (H 0 (Vl X)) (I (H 0 (Vl Y)) 0)) := by rw [vp_eq, sv, pP, if_neg (nd_ne _ _ _)]; simp [sc_inj]
@[simp] theorem vp_W (X : 𝔐.N) : vp (pW X) = H (Nj 0) (Vl X) := by rw [vp_eq, sv, pW, if_neg (nd_ne _ _ _)]; simp [sc_inj]
@[simp] theorem vp_T (A C : 𝔐.N) : vp (pT A C) = H (H 0 (Vl A)) (Vl C) := by rw [vp_eq, sv, pT, if_neg (nd_ne _ _ _)]; simp [sc_inj]
@[simp] theorem vp_L : vp (pL : 𝔐.N) = Ntg.gam := by rw [vp_eq, sv, pL, if_neg (nd_ne _ _ _)]; simp [sc_inj]

/-! ### The quotients -/

section
variable (f g h : 𝔐.N → 𝔐.N → 𝔐.N)
/-- The list with the two parts of b/t. -/
def qs (t b : 𝔐.N) : 𝔐.N := cons (f t b) (cons (g t b) 0)
open Classical in
noncomputable def s1 (t T : 𝔐.N) : 𝔐.N :=
  if T = 0 ∨ lb T = sc 1 then 0 else
  if lb T = sc 2 then pP (h (t1 t) (t1 T)) (t2 T) else
  if lb T = sc 3 then pW (h (t1 t) (t1 T)) else
  if lb T = sc 4 then
    (if lb t = sc 0 then pT (t1 T) (h (t1 t) (t2 T)) else
     if lb t = sc 2 then pT (h (t1 t) (t1 T)) (cons (pP (t1 T) (qs f g (t2 t) T)) (t2 T)) else
     pP (cons (pW (cons (bx (t1 T)) (cons (bx (qs f g (t1 t) T)) (cons (bx (qs f g (t2 t) T)) 0)))) 0) (t2 T)) else
  pT (cons (bx (qs f g (t1 t) T)) (cons (bx (qs f g (t2 t) T)) 0)) oL
open Classical in
noncomputable def s2 (t T : 𝔐.N) : 𝔐.N :=
  if lb T = sc 2 then pP (t1 T) (h (t2 t) (t2 T)) else
  if lb T = sc 3 then pP (cons (pW (h (t1 t) (t1 T))) 0) (cons (pP (t1 T) (qs f g (t2 t) T)) 0) else 0
open Classical in
noncomputable def s3 (t T : 𝔐.N) : 𝔐.N :=
  if T = 0 then 0 else if lb t = sc 0 then cons (f (t1 t) (hd T)) (cons (g (t1 t) (hd T)) (tl T)) else cons (hd T) (h (t1 t) (tl T))
end
section
attribute [local irreducible] sc
theorem fn_pP : Fn fun v : Fin 2 → 𝔐.N => pP (v 0) (v 1) := fn_nd 2
theorem fn_pT : Fn fun v : Fin 2 → 𝔐.N => pT (v 0) (v 1) := fn_nd 4
theorem fn_pW : Fn fun v : Fin 1 → 𝔐.N => pW (v 0) := (fn_nd 3).app2 (.var 0) (.const _)
theorem fn_bx : Fn fun v : Fin 1 → 𝔐.N => bx (v 0) := fn_pP.app2 (.var 0) (.const _)
open Classical in
theorem fn_quo_step : Fn fun v : Fin 3 → 𝔐.N => if v 0 = 0 then (0 : 𝔐.N) else pair (s1 (fun t b => fst (ent (v 2) (pair t b))) (fun t b => fst (snd (ent (v 2) (pair t b)))) (fun t b => snd (snd (ent (v 2) (pair t b)))) (v 0) (v 1))
    (pair (s2 (fun t b => fst (ent (v 2) (pair t b))) (fun t b => fst (snd (ent (v 2) (pair t b)))) (fun t b => snd (snd (ent (v 2) (pair t b)))) (v 0) (v 1))
      (s3 (fun t b => fst (ent (v 2) (pair t b))) (fun t b => fst (snd (ent (v 2) (pair t b)))) (fun t b => snd (snd (ent (v 2) (pair t b)))) (v 0) (v 1))) := by
  have l (i : ℕ) (j : Fin 3) : Sig0 𝔐 fun x : Fin 3 → 𝔐.N => lb (x j) = sc i := by generalize (sc i : 𝔐.N) = c; tdd
  have z (j : Fin 3) : Sig0 𝔐 fun x : Fin 3 → 𝔐.N => x j = 0 := by tdd
  have qf {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => qs (fun t b => fst (ent (x 2) (pair t b))) (fun t b => fst (snd (ent (x 2) (pair t b)))) (a x) (b x) := by unfold qs; tdd [h, k]
  have t1' (j : Fin 3) : Fn fun x : Fin 3 → 𝔐.N => t1 (x j) := by tdd
  have t2' (j : Fin 3) : Fn fun x : Fin 3 → 𝔐.N => t2 (x j) := by tdd
  have B {a : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) : Fn fun x => bx (a x) := fn_bx.app1 h
  have c0 : Fn fun _ : Fin 3 → 𝔐.N => (0 : 𝔐.N) := .const _
  have h' {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => snd (snd (ent (x 2) (pair (a x) (b x)))) := by tdd [h, k]
  unfold s1 s2 s3
  refine .ite (z 0) c0 (.pair (.ite ((z 1).or (l 1 1)) c0 (.ite (l 2 1) (fn_pP.app2 (h' (t1' 0) (t1' 1)) (t2' 1)) (.ite (l 3 1) (fn_pW.app1 (h' (t1' 0) (t1' 1)))
    (.ite (l 4 1) (.ite (l 0 0) (fn_pT.app2 (t1' 1) (h' (t1' 0) (t2' 1))) (.ite (l 2 0) (fn_pT.app2 (h' (t1' 0) (t1' 1)) (.cons (fn_pP.app2 (t1' 1) (qf (t2' 0) (.var 1))) (t2' 1)))
      (fn_pP.app2 (.cons (fn_pW.app1 (.cons (B (t1' 1)) (.cons (B (qf (t1' 0) (.var 1))) (.cons (B (qf (t2' 0) (.var 1))) c0)))) c0) (t2' 1))))
      (fn_pT.app2 (.cons (B (qf (t1' 0) (.var 1))) (.cons (B (qf (t2' 0) (.var 1))) c0)) (.const _))))))
    (.pair (.ite (l 2 1) (fn_pP.app2 (t1' 1) (h' (t2' 0) (t2' 1))) (.ite (l 3 1) (fn_pP.app2 (.cons (fn_pW.app1 (h' (t1' 0) (t1' 1))) c0) (.cons (fn_pP.app2 (t1' 1) (qf (t2' 0) (.var 1))) c0)) c0))
      (.ite (z 1) c0 (.ite (l 0 0) ?_ ?_))))
  · tdd
  · tdd
end
theorem quo_ex : ∃ a b c : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => a (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => b (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => c (v 0) (v 1)) ∧
    (∀ T, a 0 T = 0 ∧ b 0 T = 0 ∧ c 0 T = 0) ∧ ∀ t T, t ≠ 0 → a t T = s1 a b c t T ∧ b t T = s2 a b c t T ∧ c t T = s3 a b c t T := by
  classical
  obtain ⟨G, hG, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t T s => if t = 0 then (0 : 𝔐.N) else pair (s1 (fun t b => fst (ent s (pair t b))) (fun t b => fst (snd (ent s (pair t b)))) (fun t b => snd (snd (ent s (pair t b)))) t T)
    (pair (s2 (fun t b => fst (ent s (pair t b))) (fun t b => fst (snd (ent s (pair t b)))) (fun t b => snd (snd (ent s (pair t b)))) t T)
      (s3 (fun t b => fst (ent s (pair t b))) (fun t b => fst (snd (ent s (pair t b)))) (fun t b => snd (snd (ent s (pair t b)))) t T))) fn_quo_step
  refine ⟨fun t T => fst (G t T), fun t T => fst (snd (G t T)), fun t T => snd (snd (G t T)), by rdd [hG.app2], by rdd [hG.app2], by rdd [hG.app2], fun T => ?_, fun t T t0 => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0 T
    rw [if_pos rfl] at h
    have f0 : fst (0 : 𝔐.N) = 0 := le_antisymm (fst_le _) _root_.zero_le
    have s0 : snd (0 : 𝔐.N) = 0 := le_antisymm (snd_le _) _root_.zero_le
    simp only [h, f0, s0, and_self]
  · obtain ⟨s, h, val⟩ := e t T
    have a1 {S : 𝔐.N} (l : S ≤ T) := val _ _ (add_lt_add_of_lt_of_le (t1_lt t0) l)
    have a2 {S : 𝔐.N} (l : S ≤ T) := val _ _ (add_lt_add_of_lt_of_le (t2_lt t0) l)
    rw [if_neg t0] at h
    simp only [h, fst_pair, snd_pair, s1, s2, s3, qs, a1 (t1_le T), a1 (t2_le T), a1 (hd_le T), a1 (tl_le T), a1 (le_refl T), a2 (t2_le T), a2 (le_refl T), and_self]
/-- **The first part of b/t.** -/
noncomputable def q1 (t b : 𝔐.N) : 𝔐.N := quo_ex.choose t b
/-- **The second part of b/t.** -/
noncomputable def q2 (t b : 𝔐.N) : 𝔐.N := quo_ex.choose_spec.choose t b
/-- **The list X/t.** -/
noncomputable def Qt (t X : 𝔐.N) : 𝔐.N := quo_ex.choose_spec.choose_spec.choose t X
/-- The set b/t as a list. -/
noncomputable def qq (t b : 𝔐.N) : 𝔐.N := cons (q1 t b) (cons (q2 t b) 0)
theorem fn_q1 : Fn fun v : Fin 2 → 𝔐.N => q1 (v 0) (v 1) := quo_ex.choose_spec.choose_spec.choose_spec.1
theorem fn_q2 : Fn fun v : Fin 2 → 𝔐.N => q2 (v 0) (v 1) := quo_ex.choose_spec.choose_spec.choose_spec.2.1
theorem fn_Qt : Fn fun v : Fin 2 → 𝔐.N => Qt (v 0) (v 1) := quo_ex.choose_spec.choose_spec.choose_spec.2.2.1
theorem q_zero (T : 𝔐.N) : q1 0 T = 0 ∧ q2 0 T = 0 ∧ Qt 0 T = 0 := quo_ex.choose_spec.choose_spec.choose_spec.2.2.2.1 T
theorem q_eq (t0 : t ≠ 0) (T : 𝔐.N) : q1 t T = s1 q1 q2 Qt t T ∧ q2 t T = s2 q1 q2 Qt t T ∧ Qt t T = s3 q1 q2 Qt t T := quo_ex.choose_spec.choose_spec.choose_spec.2.2.2.2 t T t0
theorem qs_eq (t b : 𝔐.N) : qs q1 q2 t b = qq t b := rfl
section
variable {i : ℕ}
@[simp] theorem q1_0 (T : 𝔐.N) : q1 0 T = 0 := (q_zero T).1
@[simp] theorem q2_0 (T : 𝔐.N) : q2 0 T = 0 := (q_zero T).2.1
@[simp] theorem Qt_inl (u w b X : 𝔐.N) : Qt (nd 0 u w) (cons b X) = cons (q1 u b) (cons (q2 u b) X) := by rw [(q_eq (nd_ne _ _ _) _).2.2, s3, if_neg (cons_ne _ _)]; simp
@[simp] theorem Qt_inr (u w b X : 𝔐.N) : Qt (nd 1 u w) (cons b X) = cons b (Qt u X) := by rw [(q_eq (nd_ne _ _ _) _).2.2, s3, if_neg (cons_ne _ _)]; simp [sc_inj]
@[simp] theorem q1_P (u w X Y : 𝔐.N) : q1 (nd i u w) (pP X Y) = pP (Qt u X) Y := by rw [(q_eq (nd_ne _ _ _) _).1, s1, pP, if_neg (by simp [sc_inj])]; simp
@[simp] theorem q2_P (u w X Y : 𝔐.N) : q2 (nd i u w) (pP X Y) = pP X (Qt w Y) := by rw [(q_eq (nd_ne _ _ _) _).2.1, s2, pP]; simp
@[simp] theorem q1_W (u w X : 𝔐.N) : q1 (nd i u w) (pW X) = pW (Qt u X) := by rw [(q_eq (nd_ne _ _ _) _).1, s1, pW, if_neg (by simp [sc_inj])]; simp [sc_inj]
@[simp] theorem q2_W (u w X : 𝔐.N) : q2 (nd i u w) (pW X) = pP (cons (pW (Qt u X)) 0) (cons (pP X (qq w (pW X))) 0) := by
  rw [(q_eq (nd_ne _ _ _) _).2.1, s2]; simp only [qs_eq]; simp [pW, sc_inj]
@[simp] theorem q2_T (u w A C : 𝔐.N) : q2 (nd i u w) (pT A C) = 0 := by rw [(q_eq (nd_ne _ _ _) _).2.1, s2, pT]; simp [sc_inj]
@[simp] theorem q2_L (u w : 𝔐.N) : q2 (nd i u w) pL = 0 := by rw [(q_eq (nd_ne _ _ _) _).2.1, s2, pL]; simp [sc_inj]
@[simp] theorem q1_T0 (u w A C : 𝔐.N) : q1 (nd 0 u w) (pT A C) = pT A (Qt u C) := by
  rw [(q_eq (nd_ne _ _ _) _).1, s1, if_neg (by simp [pT, sc_inj])]; simp only [qs_eq]; simp [pT, sc_inj]
@[simp] theorem q1_T2 (u w A C : 𝔐.N) : q1 (nd 2 u w) (pT A C) = pT (Qt u A) (cons (pP A (qq w (pT A C))) C) := by
  rw [(q_eq (nd_ne _ _ _) _).1, s1, if_neg (by simp [pT, sc_inj])]; simp only [qs_eq]; simp [pT, sc_inj]
/-- The letters of the words that stand for T(A,C)/b(u,w). -/
noncomputable def lt3 (u w A C : 𝔐.N) : 𝔐.N := cons (bx A) (cons (bx (qq u (pT A C))) (cons (bx (qq w (pT A C))) 0))
@[simp] theorem q1_T3 (u w A C : 𝔐.N) : q1 (nd 3 u w) (pT A C) = pP (cons (pW (lt3 u w A C)) 0) C := by
  rw [(q_eq (nd_ne _ _ _) _).1, s1, if_neg (by simp [pT, sc_inj])]; simp only [qs_eq]; simp [pT, sc_inj, lt3]
@[simp] theorem q1_L (u w : 𝔐.N) : q1 (nd i u w) pL = pT (cons (bx (qq u pL)) (cons (bx (qq w pL)) 0)) oL := by
  rw [(q_eq (nd_ne _ _ _) _).1, s1, if_neg (by simp [pL, sc_inj])]; simp only [qs_eq]; simp [pL, sc_inj]
end

/-! ### An expression below the index is below the whole -/

theorem Fpt (q s : 𝔐.N) : cE q (F q s) ≠ .gt ∧ cC s (cons (at' (F q s)) 0) ≠ .gt := by
  obtain ⟨-, p2, -, p4⟩ := parts (F_ne q s)
  rw [show t2 (F q s) = q from t2_mv _ _ _ _] at p2; rw [show t3 (F q s) = s from t3_mv _ _ _ _] at p4; exact ⟨p2, p4⟩
/-- **x < q implies x < φ_q(s)**. -/
theorem ix_lt (h : cE x q = .lt) (s : 𝔐.N) : cE x (F q s) = .lt := (cE_T3 x q _).2.1 h (Fpt q s).1
theorem bd_ix (h : Bd a q) (s : 𝔐.N) : Bd a (F q s) := by
  by_cases a0 : a = 0
  · rw [a0]; exact bd_nil _
  · rw [bd_ne a0] at h ⊢
    rcases (cT_T3 (hd a) (at' q) (at' (F q s))) with ⟨-, k, -⟩
    exact k h (by rw [cT_at]; exact (Fpt q s).1)
/-- **The atoms of s are below H q s.** -/
theorem bdH (q s : 𝔐.N) : Bd s (H q s) := by
  have h : Bd (Wob.ins (at' 0) s) (H q s) := by
    have a := (Fpt q (Wob.ins (at' 0) s)).2
    have b := Cup.nq_ne (nq_ins s) (F_ne q (Wob.ins (at' 0) s))
    show cC _ _ = .lt
    unfold H
    revert a b; cases cC (Wob.ins (at' 0) s) (cons (at' (F q (Wob.ins (at' 0) s))) 0) <;> simp
  exact (bd_I.mp h).2

/-! ### Closed values -/

/-- u is closed under φ₀ and φ₁. -/
def Clo (u : 𝔐.N) : Prop := (∀ s, Bd s u → cE (H 0 s) u = .lt) ∧ (∀ s, Bd s u → cE (H (Nj 0) s) u = .lt) ∧ cE (Nj 0) u = .lt ∧ cE 0 u = .lt
theorem clo_F (h : cE (Nj 0) q = .lt) : Clo (F q s) :=
  ⟨fun _ k => Cup.cl0 ⟨q, s, rfl, h⟩ k, fun _ k => Cup.cl1 ⟨q, s, rfl, h⟩ k, F_less (cE_lt_trans nj0 h) (by rw [Cup.rs_zero]; exact bd_nil _), F_pos _ _⟩
theorem bd_gam : Bd s Ntg.gam ↔ cC s (tm (Ntg.gam + 1) 0 (0 : 𝔐.N)) = .lt := Iff.rfl
theorem gam_cl (h : cE q (Ntg.gam : 𝔐.N) = .lt) (k : Bd s (Ntg.gam : 𝔐.N)) : cE (H q s) (Ntg.gam : 𝔐.N) = .lt :=
  Ntg.gam_lt h (bd_gam.mp (bd_I.mpr ⟨Cml.seed_lt Ntg.gam_ne, k⟩))
theorem nj_gam : cE (Nj 0) (Ntg.gam : 𝔐.N) = .lt := Ntg.gam_lt (Cml.seed_lt Ntg.gam_ne) (by rw [Cup.rs_zero]; exact Ntg.nil_gam)
theorem clo_gam : Clo (Ntg.gam : 𝔐.N) := ⟨fun _ k => gam_cl (Cml.seed_lt Ntg.gam_ne) k, fun _ k => gam_cl nj_gam k, nj_gam, Cml.seed_lt Ntg.gam_ne⟩
theorem bd_Vl_cons : Bd (Vl (cons b X)) u ↔ cE (vp b) u = .lt ∧ Bd (Vl X) u := by rw [Vl_cons, bd_I]
section
variable (h : Clo u)
include h
theorem clP (k : Bd (Vl X) u) (l : Bd (Vl Y) u) : cE (vp (pP X Y)) u = .lt := by
  rw [vp_P]; exact h.1 _ (bd_I.mpr ⟨h.1 _ k, bd_I.mpr ⟨h.1 _ l, bd_nil _⟩⟩)
theorem clW (k : Bd (Vl X) u) : cE (vp (pW X)) u = .lt := by rw [vp_W]; exact h.2.1 _ k
theorem cloL : Bd (Vl oL) u := by rw [oL, bd_Vl_cons, vp_U, Vl_nil]; exact ⟨h.2.2.1, bd_nil _⟩
theorem clB (k : Bd (Vl X) u) : cE (vp (bx X)) u = .lt := clP h k (cloL h)
theorem clq (k : cE (vp (q1 t b)) u = .lt ∧ cE (vp (q2 t b)) u = .lt) : Bd (Vl (qq t b)) u := by
  rw [qq, bd_Vl_cons, bd_Vl_cons, Vl_nil]; exact ⟨k.1, k.2, bd_nil _⟩
end

/-! ### Without Γ all values are of stage 0. The values as members of M_Γ -/

theorem mg_F (h : Ntg.Mg q) (k : Ntg.Mgs s) : Ntg.Mg (F q s) := Ntg.mg_mv.mpr ⟨.inl rfl, Ntg.mg_seed, h, k⟩
theorem mg_H (h : Ntg.Mg q) (k : Ntg.Mgs s) : Ntg.Mg (H q s) := mg_F h (mgs_I Ntg.mg_seed k)
theorem mg_Nj : Ntg.Mg (Nj (0 : 𝔐.N)) := Ntg.ml_mg (Cup.ml_Nj 0)
theorem mg_val (X : 𝔐.N) : Ntg.Mgs (Vl X) ∧ Ntg.Mg (vp X) := by
  refine strong1 (R := fun X => Ntg.Mgs (Vl X) ∧ Ntg.Mg (vp X)) ((Ntg.sig_mgs.ap1 (fn_Vl.app1 (.var 0))).and (Ntg.sig_mg.ap1 (fn_vp.app1 (.var 0)))) (fun X ih => ?_) X
  have z := Ntg.mg_seed (𝔐 := 𝔐)
  by_cases X0 : X = 0
  · rw [X0, Vl_nil, vp_nil]; exact ⟨Ntg.mgs_nil, z⟩
  refine ⟨?_, ?_⟩
  · rw [Vl_eq, Cup.sV, if_neg X0]; exact mgs_I (ih _ (hd_lt X0)).2 (ih _ (tl_lt X0)).1
  · have i1 := ih _ (t1_lt X0); have i2 := ih _ (t2_lt X0)
    rw [vp_eq, sv, if_neg X0]; split_ifs
    · exact mg_Nj
    · exact mg_H z (mgs_I (mg_H z i1.1) (mgs_I (mg_H z i2.1) Ntg.mgs_nil))
    · exact mg_H mg_Nj i1.1
    · exact mg_H (mg_H z i1.1) i2.1
    · exact Ntg.mg_gam


/-! ### Each quotient has a smaller value -/

theorem nj_H (s : 𝔐.N) : cE (Nj 0) (H 0 s) = .lt := by
  rw [Nj, H, F_same, Cup.rs_zero]; exact cC_zero (Wob.ins_ne _ _)
theorem oneP (h : cC (Vl X') (Vl X) = .lt) (Y : 𝔐.N) : cE (vp (pP X' Y)) (vp (pP X Y)) = .lt := by
  rw [vp_P, vp_P, H_cmp]; exact I_lt (by rw [H_cmp, h]) _
theorem twoP (X : 𝔐.N) (h : cC (Vl Y') (Vl Y) = .lt) : cE (vp (pP X Y')) (vp (pP X Y)) = .lt := by
  rw [vp_P, vp_P, H_cmp, I_cmp]; exact I_lt (by rw [H_cmp, h]) _
/-- **Lemmas 3 and 4, the values.** -/
theorem val_dn (t T : 𝔐.N) : (Ip t T → cE (vp (q1 t T)) (vp T) = .lt ∧ cE (vp (q2 t T)) (vp T) = .lt) ∧ (Il t T → cC (Vl (Qt t T)) (Vl T) = .lt) := by
  refine strong2 (R := fun t T => (Ip t T → cE (vp (q1 t T)) (vp T) = .lt ∧ cE (vp (q2 t T)) (vp T) = .lt) ∧ (Il t T → cC (Vl (Qt t T)) (Vl T) = .lt))
    (by odd [OFn.sig, ofn_cE.app2, ofn_cC.app2, fn_vp.app1, fn_Vl.app1, fn_q1.app2, fn_q2.app2, fn_Qt.app2, sig_ip.ap2, sig_il.ap2]) (fun t ih T => ⟨fun h => ?_, fun h => ?_⟩) t T
  · rcases ip_form h with ⟨rfl, rfl⟩ | ⟨X, Y, rfl⟩ | ⟨X, rfl⟩ | ⟨A, C, rfl⟩ | rfl
    · rw [q1_0, q2_0, vp_nil, vp_U]; exact ⟨nj0, nj0⟩
    · obtain ⟨u, w, rfl, a, b⟩ := ip_P.mp h
      rw [q1_P, q2_P]
      exact ⟨oneP ((ih u (lt_nd1 _ _ _) X).2 a) Y, twoP X ((ih w (lt_nd2 _ _ _) Y).2 b)⟩
    · rcases ip_W.mp h with rfl | ⟨u, w, rfl, a, b⟩
      · rw [q1_0, q2_0, vp_nil, vp_W]; exact ⟨Cml.seed_lt (H_ne _ _), Cml.seed_lt (H_ne _ _)⟩
      have i1 := (ih u (lt_nd1 _ _ _) X).2 a
      have i2 := (ih w (lt_nd2 _ _ _) (pW X)).1 b
      have z {s : 𝔐.N} (k : Bd s (vp (pW X))) : cE (H 0 s) (vp (pW X)) = .lt := by rw [vp_W] at k ⊢; exact H_less nj0 k
      have n1 : cE (Nj 0) (vp (pW X)) = .lt := by
        rw [vp_W]
        have e : Nj (0 : 𝔐.N) = F 0 0 := by rw [Nj, Cup.rs_zero]
        rw [show cE (Nj (0 : 𝔐.N)) (H (Nj 0) (Vl X)) = cE (F 0 0) (H (Nj 0) (Vl X)) by rw [← e]]
        exact F_less nj0 (bd_nil _)
      have p {Y Z : 𝔐.N} (k : Bd (Vl Y) (vp (pW X))) (l : Bd (Vl Z) (vp (pW X))) : cE (vp (pP Y Z)) (vp (pW X)) = .lt := by
        rw [vp_P]; exact z (bd_I.mpr ⟨z k, bd_I.mpr ⟨z l, bd_nil _⟩⟩)
      have d1 : cE (vp (pW (Qt u X))) (vp (pW X)) = .lt := by rw [vp_W, vp_W, H_cmp, i1]
      rw [q1_W, q2_W]
      refine ⟨d1, p (bd_Vl_cons.mpr ⟨d1, by rw [Vl_nil]; exact bd_nil _⟩) (bd_Vl_cons.mpr ⟨p (by rw [vp_W]; exact bdH _ _) ?_, by rw [Vl_nil]; exact bd_nil _⟩)⟩
      rw [qq, bd_Vl_cons, bd_Vl_cons, Vl_nil]; exact ⟨i2.1, i2.2, bd_nil _⟩
    · have c : Clo (vp (pT A C)) := by rw [vp_T]; exact clo_F (nj_H _)
      have bA : Bd (Vl A) (vp (pT A C)) := by rw [vp_T]; exact bd_ix (bdH _ _) _
      have bC : Bd (Vl C) (vp (pT A C)) := by rw [vp_T]; exact bdH _ _
      have z : Bd (Vl (0 : 𝔐.N)) (vp (pT A C)) := by rw [Vl_nil]; exact bd_nil _
      rcases ip_T.mp h with ⟨u, rfl, a⟩ | ⟨u, w, rfl, a, b⟩ | ⟨u, w, rfl, a, b⟩
      · rw [q1_T0, q2_T, vp_nil]
        exact ⟨by rw [vp_T, vp_T, H_cmp]; exact (ih u (lt_nd1 _ _ _) C).2 a, c.2.2.2⟩
      · rw [q1_T2, q2_T, vp_nil]
        refine ⟨?_, c.2.2.2⟩
        have k : Bd (Vl (cons (pP A (qq w (pT A C))) C)) (vp (pT A C)) := bd_Vl_cons.mpr ⟨clP c bA (clq c ((ih w (lt_nd2 _ _ _) (pT A C)).1 b)), bC⟩
        rw [vp_T] at k
        rw [vp_T, vp_T]; exact H_less (by rw [H_cmp]; exact (ih u (lt_nd1 _ _ _) A).2 a) k
      · rw [q1_T3, q2_T, vp_nil]
        refine ⟨clP c (bd_Vl_cons.mpr ⟨clW c ?_, z⟩) bC, c.2.2.2⟩
        exact bd_Vl_cons.mpr ⟨clB c bA, bd_Vl_cons.mpr ⟨clB c (clq c ((ih u (lt_nd1 _ _ _) (pT A C)).1 a)), bd_Vl_cons.mpr ⟨clB c (clq c ((ih w (lt_nd2 _ _ _) (pT A C)).1 b)), z⟩⟩⟩
    · rcases ip_L.mp h with rfl | ⟨u, w, rfl, a, b⟩ | ⟨u, w, rfl, a, b⟩
      · rw [q1_0, q2_0, vp_nil, vp_L]; exact ⟨clo_gam.2.2.2, clo_gam.2.2.2⟩
      all_goals
        have c := clo_gam (𝔐 := 𝔐)
        have j1 := (ih u (lt_nd1 _ _ _) pL).1 a; have j2 := (ih w (lt_nd2 _ _ _) pL).1 b
        rw [vp_L] at j1 j2
        rw [q1_L, q2_L, vp_nil, vp_L, vp_T]
        refine ⟨gam_cl (c.1 _ ?_) (cloL c), c.2.2.2⟩
        exact bd_Vl_cons.mpr ⟨clB c (clq c j1), bd_Vl_cons.mpr ⟨clB c (clq c j2), by rw [Vl_nil]; exact bd_nil _⟩⟩
  · obtain ⟨b, Y, rfl, ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩⟩ := il_cases h
    · have i1 := (ih u (lt_nd1 _ _ _) b).1 a
      rw [Qt_inl, Vl_cons, Vl_cons, Vl_cons]; exact I_comm_lt i1.1 i1.2 _
    · rw [Qt_inr, Vl_cons, Vl_cons, I_cmp]; exact (ih u (lt_nd1 _ _ _) Y).2 a

end LogicUnity.CrossRepo.WeakBase.Gup.Rk
