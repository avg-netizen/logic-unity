import LogicUnity.CrossRepo.RoadWeakBaseCovUpQuo

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 6: the quotient goes down

After `cover-order/PROOF.md`, Lemmas 2 to 4. In every model of RCA₀.
* **`quo_lt`**: if t is in T, then v(T/t) < v(T). By induction on t + T, together with the same for lists of parts (`qW`), for the cut of the segments (`qC`), and "not up" for `qM`.
* **`quo_ell`**: v(T/t) < ℓ, if v(T) ≤ ℓ; so all quotients of E, of quotients of E, and so on have values below ℓ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d X Y Z M T S : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob hiding V A V_def V_ne fn_V

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Values by kinds -/

theorem V_ne' (h : X ≠ 0) : V X = I (v (hd X)) (V (tl X)) := by rw [V_eq, sV, if_neg h]
theorem kv0 (h : Kd 0 b) : v b = v (nC (t1 b) (t2 b)) := by rw [v_nC, v_eq, sv, if_neg h.1]; simp [h.2]
theorem kv2 (h : Kd 2 b) : v b = v (nL (t1 b)) := by rw [v_nL, v_eq, sv, if_neg h.1]; simp [h.2, sc_inj]
theorem kv3 (h : Kd 3 b) : v b = v (nB (t1 b) (t2 b)) := by rw [v_nB, v_eq, sv, if_neg h.1]; simp [h.2, sc_inj]
theorem kv4 (h : Kd 4 b) : v b = v (nW (t1 b)) := by rw [v_nW, v_eq, sv, if_neg h.1]; simp [h.2, sc_inj]
theorem kv5 (h : Kd 5 b) : v b = v (nD (t1 b)) := by rw [v_nD, kd_v h]
theorem kv6 (h : Kd 6 b) : v b = v (nS (t1 b) (t2 b)) := by rw [v_nS, kd_v6 h]
theorem bd_ap {u w x : 𝔐.N} (h : Bd (V u) x) (k : Bd (V w) x) : Bd (V (ap u w)) x := by
  revert h
  have h1 : Fn fun v : Fin 1 → 𝔐.N => ap (v 0) w := fn_ap.app2 (.var 0) (.const _)
  refine strong1 (R := fun u => Bd (V u) x → Bd (V (ap u w)) x) ((sig_bd.ap2 (fn_V.app1 (.var 0)) (.const _)).imp (sig_bd.ap2 (fn_V.app1 h1) (.const _))) (fun u ih h => ?_) u
  by_cases u0 : u = 0
  · rwa [u0, ap_nil]
  · have e : ap u w = cons (hd u) (ap (tl u) w) := by rw [ap, ap_ex.choose_spec.2, if_neg u0]; rfl
    rw [V_ne' u0, bd_I] at h
    rw [e, V_cons, bd_I]; exact ⟨h.1, ih _ (tl_lt u0) h.2⟩
theorem bd_le {s t x : 𝔐.N} (h : cC s t ≠ .gt) (k : Bd t x) : Bd s x := by
  unfold Bd at *; exact (cC_T3 s t _).2.2.1 h k
/-- A list below [x] has its atoms below x. -/
theorem bd_one {s b : 𝔐.N} (h : cC s (V (cons b 0)) = .lt) : Bd s (v b) := by rw [V_cons, V_nil, I, Wob.ins_nil] at h; exact h
theorem I_two {c c' b : 𝔐.N} (h : cE (v c) (v b) = .lt) (k : cE (v c') (v b) = .lt) (s : 𝔐.N) : cC (I (v c) (I (v c') s)) (I (v b) s) = .lt := I_comm_lt h k s

/-! ### The four claims -/

/-- The four claims for t and X. -/
def Dw (t X : 𝔐.N) : Prop :=
  (qT t X ≠ 0 → cE (v (pd (qT t X))) (v X) = .lt) ∧ (qW t X ≠ 0 → cC (V (pd (qW t X))) (V X) = .lt) ∧ (qC t X ≠ 0 → cC (V (pd (qC t X))) (V X) = .lt) ∧ cC (V (qM t X)) (V X) ≠ .gt
theorem sig_dw : Sig0 𝔐 fun x : Fin 2 → 𝔐.N => Dw (x 0) (x 1) := by
  have z (c : 𝔐.N) : Fn fun _ : Fin 2 → 𝔐.N => c := .const _
  have x1 : Fn fun x : Fin 2 → 𝔐.N => x 1 := .var 1
  have p {f : (Fin 2 → 𝔐.N) → 𝔐.N} (h : Fn f) : Fn fun x => pd (f x) := by tdd [h]
  exact ((Fn.eqF fn_qT (z 0)).not.imp ((ofn_cE.app2 (fn_v.app1 (p fn_qT)) (fn_v.app1 x1)).sig .lt)).and (((Fn.eqF fn_qW (z 0)).not.imp ((ofn_cC.app2 (fn_V.app1 (p fn_qW)) (fn_V.app1 x1)).sig .lt)).and
    (((Fn.eqF fn_qC (z 0)).not.imp ((ofn_cC.app2 (fn_V.app1 (p fn_qC)) (fn_V.app1 x1)).sig .lt)).and ((ofn_cC.app2 (fn_V.app1 fn_qM) (fn_V.app1 x1)).sig .gt).not))

section
variable (ih : ∀ a b : 𝔐.N, a + b < t + X → Dw a b)
include ih
theorem dw_W : qW t X ≠ 0 → cC (V (pd (qW t X))) (V X) = .lt := by
  obtain ⟨s1, s2, s3, sch, -, e, -, -⟩ := prog t X
  rw [e]
  by_cases X0 : X = 0
  · rw [pL, if_pos X0]; exact fun h => absurd rfl h
  have le1 {a b : 𝔐.N} (h : a ≤ t) (k : b < X) : a + b < t + X := add_lt_add_of_le_of_lt h k
  have le2 {a b : 𝔐.N} (h : a < t) (k : b ≤ X) : a + b < t + X := add_lt_add_of_lt_of_le h k
  have l0 : snd (hd t) ≤ t := (snd_le _).trans (hd_le _)
  have P : pW qT qW s1 s2 t (hd X) (tl X) X ≠ 0 → cC (V (pd (pW qT qW s1 s2 t (hd X) (tl X) X))) (I (v (hd X)) (V (tl X))) = .lt := by
    unfold pW; split_ifs with k0 σ k1 w0 k2 c k3 c k4 w0 σ <;> intro h <;> first | exact absurd rfl h | rw [pd_succ]
    · obtain ⟨l, a, m1, m2⟩ := (sch.1 _ _ (hx_lt X0) (hy_lt X0)).2 σ
      have l' := (ap_le (fst (pd (s1 t (t1 (hd X)) (t2 (hd X))))) (snd (pd (s1 t (t1 (hd X)) (t2 (hd X)))))).1
      rw [a] at l'
      rw [V_cons, V_cons, kv0 k0]
      exact I_two (C_left ((ih _ _ (le1 l (hx_lt X0))).2.1 m1) _) (C_right _ ((ih _ _ (le1 l' (hy_lt X0))).2.1 m2)) _
    · exact I_drop _ _
    · rw [V_cons, kv2 k2]; exact I_lt (L_down ((ih _ _ (le1 l0 (hx_lt X0))).1 c.2)) _
    · rw [V_cons, V_cons, kv3 k3]; exact I_two (B_down ((ih _ _ (le1 l0 (hx_lt X0))).1 c.2.1) _) (B_bound _ c.2.2) _
    · exact I_drop _ _
    · have g := (lt_succ_le _ _).mp k4.2
      obtain ⟨l, a, u0, m1, m2⟩ := (sch.2.1 _ (hx_lt X0) g).2 σ
      have l' := (ap_le (fst (pd (s2 t (t1 (hd X)) 0))) (snd (pd (s2 t (t1 (hd X)) 0)))).2 u0
      rw [a] at l'
      have q := W_new ((ih _ _ (le1 l (hx_lt X0))).2.1 m1) (bd_one ((ih _ _ (le2 l' g)).2.1 m2))
      rw [nw, bd_V_cons, bd_V_cons] at q
      rw [V_cons, V_cons, kv4 k4.1]
      exact I_two q.1 q.2.1 _
  rw [pL, if_neg X0]; split_ifs with p0 w0
  · exact fun h => absurd rfl h
  · intro _; rw [pd_succ, V_cons, V_ne' X0, I_cmp]; exact (ih _ _ (le1 le_rfl (tl_lt X0))).2.1 w0
  · intro _; rw [V_ne' X0]; exact P p0
/-- F ∖ P in a segment. -/
theorem dw_sb (X0 : X ≠ 0) (k3 : Kd 3 (hd X)) : v (nB (sb qT (kl t) (t1 (hd X))) (t2 (hd X))) = v (hd X) ∨ cE (v (nB (sb qT (kl t) (t1 (hd X))) (t2 (hd X)))) (v (hd X)) = .lt := by
  have l : kl t + t1 (hd X) < t + X := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) (hx_lt X0)
  rw [kv3 k3, sb]; split_ifs with m
  · exact .inl rfl
  · exact .inr (B_down ((ih _ _ l).1 m) _)
theorem dw_C : qC t X ≠ 0 → cC (V (pd (qC t X))) (V X) = .lt := by
  obtain ⟨s1, s2, s3, sch, -, -, e, -⟩ := prog t X
  rw [e]
  unfold pC; split_ifs with c g m c' <;> intro h <;> first | exact absurd rfl h | rw [pd_succ]
  all_goals
    obtain ⟨X0, k3⟩ := not_or.mp c
    replace k3 := not_not.mp k3
  · have i := (ih t (tl X) (add_lt_add_right (tl_lt X0) t)).2.2.1 m
    rw [V_cons, V_ne' X0]
    rcases dw_sb ih X0 k3 with a | a
    · rw [a, I_cmp]; exact i
    · exact lt_tr (by rw [I_cmp]; exact i) (I_lt a _)
  · have l : kl t + t1 (hd X) < t + X := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) (hx_lt X0)
    rw [V_cons, V_cons, V_ne' X0, kv3 k3]
    exact I_two (B_down ((ih _ _ l).1 c'.2) _) (B_bound _ c'.1) _
open Classical in
theorem dw_M : cC (V (qM t X)) (V X) ≠ .gt := by
  obtain ⟨s1, s2, s3, sch, -, -, -, e⟩ := prog t X
  rw [e]
  by_cases X0 : X = 0
  · rw [pM, if_pos X0, X0, cC_refl]; simp
  have i := (ih t (tl X) (add_lt_add_right (tl_lt X0) t)).2.2.2
  rw [pM, if_neg X0, V_cons, V_ne' X0]
  have a : v (if Kd 3 (hd X) then nB (sb qT (kl t) (t1 (hd X))) (t2 (hd X)) else hd X) = v (hd X) ∨ cE (v (if Kd 3 (hd X) then nB (sb qT (kl t) (t1 (hd X))) (t2 (hd X)) else hd X)) (v (hd X)) = .lt := by
    split_ifs with k3
    · exact dw_sb ih X0 k3
    · exact .inl rfl
  rcases a with a | a
  · rw [a, I_cmp]; exact i
  · exact cC_trans (by rw [I_cmp]; exact i) (by rw [I_lt a]; simp)
theorem dw_T : qT t X ≠ 0 → cE (v (pd (qT t X))) (v X) = .lt := by
  obtain ⟨s1, s2, s3, sch, e, -, -, -⟩ := prog t X
  rw [e]
  have nil {u : 𝔐.N} (h : Cd u) : cE (v (nD 0)) u = .lt := cl_D h (by rw [V_nil]; exact bd_nil _)
  unfold pT; split_ifs with X0 t0 m k5 σ k6 t0 m l c <;> intro h <;> first | exact absurd rfl h | rw [pd_succ]
  · rw [X0]; exact nil cd_E
  · subst X0
    obtain ⟨-, m⟩ := not_or.mp m
    obtain ⟨m1, m2⟩ := not_or.mp m
    have o (a : 𝔐.N) (l : a < t) := (ih a 0 (add_lt_add_left l 0)).1
    exact S_new cd_E (o _ (kr_lt t0) m1) (E_less _ (bd_V_cons.mpr ⟨cl_B cd_E (o _ (kl_lt t0) m2) 0, by rw [V_nil]; exact bd_nil _⟩))
  · obtain ⟨l, -, m⟩ := (sch.2.2 _ (t1_lt X0)).2 σ
    rw [kv5 k5]; exact D_down ((ih _ _ (add_lt_add_of_le_of_lt l (t1_lt X0))).2.1 m)
  · rw [kv6 k6]; exact nil (cd_S _ _)
  · obtain ⟨m1, m2⟩ := not_or.mp (not_or.mp m).2
    have i1 := (ih _ _ (add_lt_add_left (kr_lt t0) X)).1 m1
    have i2 := (ih _ _ (add_lt_add_left (kl_lt t0) X)).1 m2
    have i3 := (ih t (t2 X) (add_lt_add_right (t2_lt X0) t)).2.2.2
    rw [kv6 k6] at i1 i2 ⊢
    refine S_new (cd_S _ _) i1 (S_less l (bd_ap (bd_le i3 (bd_S _ _)) (bd_V_cons.mpr ⟨cl_B (cd_S _ _) i2 _, by rw [V_nil]; exact bd_nil _⟩)))
  · obtain ⟨m1, m2⟩ := not_or.mp (not_or.mp m).2
    have i1 := (ih _ _ (add_lt_add_left (kr_lt t0) X)).1 m1
    have i3 := (ih t (t2 X) (add_lt_add_right (t2_lt X0) t)).2.2.1 c
    rw [kv6 k6] at i1 ⊢
    exact S_new (cd_S _ _) i1 (S_same _ i3)
end

theorem dw_all (t X : 𝔐.N) : Dw t X := by
  have key := strong2 (𝔐 := 𝔐) (R := fun n p => fst p + snd p = n → Dw (fst p) (snd p)) (by have := sig_dw (𝔐 := 𝔐); tdd [this.ap2]) (fun n ih p h => ?_) (t + X) (pair t X) (by rw [fst_pair, snd_pair])
  · rwa [fst_pair, snd_pair] at key
  · have ih' (a b : 𝔐.N) (l : a + b < fst p + snd p) : Dw a b := by
      have := ih _ (h ▸ l) (pair a b) (by rw [fst_pair, snd_pair]); rwa [fst_pair, snd_pair] at this
    exact ⟨dw_T ih', dw_W ih', dw_C ih', dw_M ih'⟩
/-- **v(T/t) < v(T), if t is in T.** -/
theorem quo_lt (h : Mem t T) : cE (v (quo t T)) (v T) = .lt := (dw_all t T).1 h
/-- **v(T/t) < ℓ.** -/
theorem quo_ell (h : Mem t T) (k : cE (v T) Cml.ell ≠ .gt) : cE (v (quo t T)) Cml.ell = .lt := lt_eq (quo_lt h) k

end LogicUnity.CrossRepo.WeakBase.Cup
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.quo_lt
