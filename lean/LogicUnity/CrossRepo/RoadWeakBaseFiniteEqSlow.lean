import LogicUnity.CrossRepo.RoadWeakBaseWoBackSen
import LogicUnity.CrossRepo.RoadWeakBaseFiniteTerms
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen

/-!
# WEAK BASE, the finite forms for terms and for canonical codes, part 1: slowing down a finite descent of expressions

In every model of RCA₀.
* `X a P Q`: the expression ⟨0; 0, 0; s⟩, where s has the atom `up a`, then P times the atom `up 0`, then Q times the atom 0. It is compared first by a, then by P, then by Q (`X_a`, `X_p`, `X_q`).
* `Adds f C`: the size f of `X a P Q` is at most f(a) + C·(1 + P + Q).
* **`slow`**: for such a size f and each k there is K such that each descent U of length K + n with f(U i) ≤ 2^(k^(i+1)) gives a descent B of length n with f(B t) ≤ K + t. The numbers are those of `clock` (`RoadWeakBaseFiniteSetsSlow`) and `beat` (`RoadWeakBaseFiniteTermsMap`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase RCA0 Wob
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b c n p q r s t x y P Q P' Q' j C : 𝔐.N}

set_option autoImplicit false

/-! ### Copies of an atom -/

open Classical in
theorem cq_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ c n, F c n = if n = 0 then snd c else cons (at' (fst c)) (F c (pd n)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c n s => if n = 0 then snd c else cons (at' (fst c)) (ent s (pair c (pd n)))) (by unfold at'; tdd)
  refine ⟨F, hF, fun c n => ?_⟩
  obtain ⟨s, h, val⟩ := e c n
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) c)]
/-- n times the atom x, then s. -/
noncomputable def cq (x n s : 𝔐.N) : 𝔐.N := cq_ex.choose (pair x s) n
theorem fn_cq : Fn fun v : Fin 3 → 𝔐.N => cq (v 0) (v 1) (v 2) := (cq_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.pair (.var 0) (.var 2)) (.var 1)
@[simp] theorem cq_zero (x s : 𝔐.N) : cq x 0 s = s := by rw [cq, cq_ex.choose_spec.2, if_pos rfl, snd_pair]
theorem cq_succ (x n s : 𝔐.N) : cq x (n + 1) s = cons (at' x) (cq x n s) := by rw [cq, cq_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ, fst_pair]; rfl
theorem cq_cmp (x n s t : 𝔐.N) : cC (cq x n s) (cq x n t) = cC s t := by
  refine strong1 (R := fun n => cC (cq x n s) (cq x n t) = cC s t) (by odd [ofn_cC.app2, fn_cq.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero, cq_zero]
  · rw [cq_succ, cq_succ, cC_cons, cT_refl, sel_eq, ih n (lt_succ_self n)]
theorem hs_cq (h : HP j x) (k : HS j s) (n : 𝔐.N) : HS j (cq x n s) := by
  refine strong1 (R := fun n => HS j (cq x n s)) (by rdd [sig_hs.ap2, fn_cq.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rwa [cq_zero]
  · rw [cq_succ]; exact Wob.hs_cons.mpr ⟨h, ih n (lt_succ_self n)⟩
theorem go_cq (h : s = 0 ∨ cT (hd s) (at' x) ≠ .gt) (k : Go s) (n : 𝔐.N) : (cq x n s = 0 ∨ cT (hd (cq x n s)) (at' x) ≠ .gt) ∧ Go (cq x n s) := by
  refine strong1 (R := fun n => (cq x n s = 0 ∨ cT (hd (cq x n s)) (at' x) ≠ .gt) ∧ Go (cq x n s)) (by unfold at'; odd [OFn.sig, ofn_cT.app2, sig_go.ap1, fn_cq.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; exact ⟨h, k⟩
  · rw [cq_succ, hd_cons, cT_refl]; exact ⟨.inr (by simp), go_cons.mpr (ih n (lt_succ_self n))⟩

/-! ### The expression X -/

/-- The expression with the single atom a. -/
noncomputable def up (a : 𝔐.N) : 𝔐.N := gE (cons (at' a) 0)
theorem fn_up : Fn fun v : Fin 1 → 𝔐.N => up (v 0) := by unfold up gE at'; rdd [Fn.mv]
theorem up_cmp (a b : 𝔐.N) : cE (up a) (up b) = cE a b := by rw [up, up, cE_gE, cC_cons, cT_at, cC_refl]; cases cE a b <;> rfl
theorem up_ne (a : 𝔐.N) : up a ≠ 0 := mv_ne _ _ _ _
theorem seed_le (a : 𝔐.N) : cE 0 a ≠ .gt := by
  by_cases h : a = 0
  · rw [h, cE_refl]; simp
  · rw [cE_seed h]; simp
/-- P times the atom `up 0`, then Q times the atom 0. -/
noncomputable def zz (P Q : 𝔐.N) : 𝔐.N := cq (up 0) P (cq 0 Q 0)
theorem fn_zz : Fn fun v : Fin 2 → 𝔐.N => zz (v 0) (v 1) := by unfold zz; rdd [fn_cq.app3]
theorem zz_q (h : Q < Q') (P : 𝔐.N) : cC (zz P Q) (zz P Q') = .lt := by
  rw [zz, zz, cq_cmp]
  revert h
  refine strong2 (R := fun Q Q' => Q < Q' → cC (cq 0 Q 0) (cq 0 Q' 0) = .lt) (by odd [OFn.sig, ofn_cC.app2, fn_cq.app3]) (fun Q ih Q' h => ?_) Q Q'
  obtain ⟨R, rfl⟩ := (zero_or_succ Q').resolve_left (_root_.zero_le.trans_lt h).ne'
  rcases zero_or_succ Q with rfl | ⟨Q, rfl⟩
  · rw [cq_zero, cq_succ, cC_zero (cons_ne _ _)]
  · rw [cq_succ, cq_succ, cC_cons, cT_refl, sel_eq]; exact ih Q (lt_succ_self Q) R (lt_of_add_lt_add_right h)
theorem zz_p (h : P < P') (Q Q' : 𝔐.N) : cC (zz P Q) (zz P' Q') = .lt := by
  revert h
  refine strong2 (R := fun P P' => P < P' → cC (zz P Q) (zz P' Q') = .lt) (by odd [OFn.sig, ofn_cC.app2, fn_zz.app2]) (fun P ih P' h => ?_) P P'
  obtain ⟨R, rfl⟩ := (zero_or_succ P').resolve_left (_root_.zero_le.trans_lt h).ne'
  rcases zero_or_succ P with rfl | ⟨P, rfl⟩
  · rw [zz, zz, cq_zero, cq_succ]
    rcases zero_or_succ Q with rfl | ⟨Q, rfl⟩
    · rw [cq_zero, cC_zero (cons_ne _ _)]
    · rw [cq_succ, cC_cons, cT_at, cE_seed (up_ne _), sel_lt]
  · have := ih P (lt_succ_self P) R (lt_of_add_lt_add_right h)
    rw [zz, zz] at this ⊢
    rw [cq_succ, cq_succ, cC_cons, cT_refl, sel_eq]; exact this
/-- **⟨0; 0, 0; up a, (up 0)^P, 0^Q⟩.** -/
noncomputable def X (a P Q : 𝔐.N) : 𝔐.N := gE (cons (at' (up a)) (zz P Q))
theorem fn_X : Fn fun v : Fin 3 → 𝔐.N => X (v 0) (v 1) (v 2) := by unfold X gE at'; rdd [Fn.mv, fn_up.app1, fn_zz.app2]
theorem X_a (h : cE a b = .lt) (P Q P' Q' : 𝔐.N) : cE (X a P Q) (X b P' Q') = .lt := by rw [X, X, cE_gE, cC_cons, cT_at, up_cmp, h]; rfl
theorem X_p (h : P < P') (a Q Q' : 𝔐.N) : cE (X a P Q) (X a P' Q') = .lt := by rw [X, X, cE_gE, cC_cons, cT_refl, sel_eq, zz_p h]
theorem X_q (h : Q < Q') (a P : 𝔐.N) : cE (X a P Q) (X a P Q') = .lt := by rw [X, X, cE_gE, cC_cons, cT_refl, sel_eq, zz_q h]
theorem hs_zz (P Q : 𝔐.N) : HS 0 (zz P Q) := hs_cq (hp_gE rfl ⟨Wob.hs_cons.mpr ⟨hp_seed _, hs_nil _⟩, go_cons.mpr ⟨.inl rfl, go_nil⟩⟩) (hs_cq (hp_seed _) (hs_nil _) Q) P
theorem hp_up (h : HP 0 a) : HP 0 (up a) := hp_gE rfl ⟨Wob.hs_cons.mpr ⟨h, hs_nil _⟩, go_cons.mpr ⟨.inl rfl, go_nil⟩⟩
theorem hp_X (h : HP 0 a) (P Q : 𝔐.N) : HP 0 (X a P Q) := by
  have g0 := go_cq (x := (0 : 𝔐.N)) (.inl rfl) go_nil Q
  have le0 : cT (at' (0 : 𝔐.N)) (at' (up 0)) ≠ .gt := by rw [cT_at]; exact seed_le _
  have g1 := go_cq (x := up (0 : 𝔐.N)) (g0.1.imp_right fun k => (cT_T3 _ _ _).1 k le0) g0.2 P
  have le1 : cT (at' (up 0)) (at' (up a)) ≠ .gt := by rw [cT_at, up_cmp]; exact seed_le _
  exact hp_gE rfl ⟨Wob.hs_cons.mpr ⟨hp_up h, hs_zz P Q⟩, go_cons.mpr ⟨g1.1.imp_right fun k => (cT_T3 _ _ _).1 k le1, g1.2⟩⟩

/-! ### Slowing down -/

/-- **The size f grows by at most C for each new atom.** -/
structure Adds (f : 𝔐.N → 𝔐.N) (C : 𝔐.N) : Prop where
  fn : Fn fun v : Fin 1 → 𝔐.N => f (v 0)
  le : ∀ a P Q, HP 0 a → f (X a P Q) ≤ f a + C * (1 + P + Q)

/-- **A finite descent with sizes ≤ 2^(k^(i+1)) gives one with sizes ≤ K + t.** The length needed is n + K, where K depends on k and C only. -/
theorem slow {f : 𝔐.N → 𝔐.N} (ad : Adds f C) (k : 𝔐.N) : ∃ K : 𝔐.N, ∀ (n : 𝔐.N) (U : 𝔐.N → 𝔐.N), Fn (fun v : Fin 1 → 𝔐.N => U (v 0)) →
    (∀ i, i < K + n → HP 0 (U i) ∧ f (U i) ≤ Fnl.hh k i) → (∀ i, i + 1 < K + n → cE (U (i + 1)) (U i) = .lt) →
    ∃ B : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => B (v 0)) ∧ (∀ t, t < n → HP 0 (B t) ∧ f (B t) ≤ K + t) ∧ ∀ t, t + 1 < n → cE (B (t + 1)) (B t) = .lt := by
  obtain ⟨K1, I, P, Q, hI, hP, hQ, h⟩ := Gts.Fns.clock (k + (1 + 1))
  obtain ⟨S, R, hS, hR, hb⟩ := Ftm.beat C
  refine ⟨(C + 1) * K1 + (C + C * (1 + C)), fun n U hU sz de => ?_⟩
  have IK i : I i ≤ K1 + i := (le_add_self.trans (Fnl.lin_le k (I i))).trans ((le_self_add.trans le_self_add).trans (h i).1)
  have St t : S t ≤ t := ((le_iff _ _).mpr ⟨S t * C, by ring⟩ : S t ≤ S t * (C + 1)).trans (hb t).1
  have KK : K1 ≤ (C + 1) * K1 + (C + C * (1 + C)) := (le_iff _ _).mpr ⟨C * K1 + (C + C * (1 + C)), by ring⟩
  have lt {i : 𝔐.N} (l : i < n) : I i < (C + 1) * K1 + (C + C * (1 + C)) + n := (IK i).trans_lt (add_lt_add_of_le_of_lt KK l)
  -- the first step
  have d1 i (l : i + 1 < n) : cE (X (U (I (i + 1))) (P (i + 1)) (Q (i + 1))) (X (U (I i)) (P i) (Q i)) = .lt := by
    rcases (h i).2 with e | ⟨e, l'⟩ | ⟨e, e', l'⟩
    · have := lt l
      rw [e] at this ⊢; exact X_a (de _ this) _ _ _ _
    · rw [e]; exact X_p l' _ _ _
    · rw [e, e']; exact X_q l' _ _
  refine ⟨fun t => X (X (U (I (S t))) (P (S t)) (Q (S t))) 0 (R t), by rdd [fn_X.app3, hU.app1, hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1], fun t l => ?_, fun t l => ?_⟩
  · have lS := (St t).trans_lt l
    obtain ⟨u1, u2⟩ := sz _ (lt lS)
    refine ⟨hp_X (hp_X u1 _ _) _ _, ?_⟩
    beta_reduce
    calc _ ≤ f (U (I (S t))) + C * (1 + P (S t) + Q (S t)) + C * (1 + 0 + R t) := (ad.le _ _ _ (hp_X u1 _ _)).trans (add_le_add_left (ad.le _ _ _ u1) _)
      _ ≤ Fnl.hh (k + (1 + 1)) (I (S t)) + C * (1 + P (S t) + Q (S t)) + C * (1 + 0 + C) := add_le_add (add_le_add_left (u2.trans (Fnl.hh_mono le_self_add _)) _) (mul_le _ _ _ _ le_rfl (add_le_add_right (hb t).2.1 _))
      _ ≤ (C + 1) * (Fnl.hh (k + (1 + 1)) (I (S t)) + (1 + 1) * P (S t) + Q (S t)) + (C + C * (1 + C)) := (le_iff _ _).mpr ⟨C * Fnl.hh (k + (1 + 1)) (I (S t)) + (C + (1 + 1)) * P (S t) + Q (S t), by ring⟩
      _ ≤ (C + 1) * (K1 + S t) + (C + C * (1 + C)) := add_le_add_left (mul_le _ _ _ _ le_rfl (h _).1) _
      _ = (C + 1) * K1 + (C + C * (1 + C)) + S t * (C + 1) := by ring
      _ ≤ _ := add_le_add_right (hb t).1 _
  · beta_reduce
    rcases (hb t).2.2 with e | ⟨e, l'⟩
    · have := (St (t + 1)).trans_lt l
      rw [e] at this ⊢; exact X_a (d1 _ this) _ _ _ _
    · rw [e]; exact X_q l' _ _
end LogicUnity.CrossRepo.WeakBase.Feq
