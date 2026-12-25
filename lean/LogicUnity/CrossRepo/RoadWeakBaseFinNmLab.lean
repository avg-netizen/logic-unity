import LogicUnity.CrossRepo.RoadWeakBaseFinGamHt
import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabRef

/-!
# WEAK BASE, the finite form for M_Γ: the heights of the sets of labels in a quotient

For `finite-tapes-exact`. In every model of RCA₀, for the heights `hn`, `hc`, `er`, `ml` of `RoadWeakBaseFinGamHt`.
* **`hc_quo`**: the parts of b/t, and the list X/t, are at most 12·hn t + 12 higher than b, X. No hypothesis.
* **`hn_map`**: the code of x in the quotient by t is at most 8·hn t + 8 higher than x, for t, x in the set with not t ≤ x.
* `hn_kap`, `hn_cd`: the code of a label b in the set of L has at most the height wt b + 1 + 8·er L.
* **`ml_quo`**: ml (L/b) ≤ 128·(ml L + wt b + 1), for the sets of labels with the map `theMp`.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap.Hts
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc (cc hh kk Lab sig_lab lab_cases)
open LogicUnity.CrossRepo.WeakBase.Gup.Rk
open LogicUnity.CrossRepo.WeakBase.Cup (sc sc_inj)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d e g n r t u v w x y z A B C L T X Y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Bounds B + m with a numeral m -/

/-- u is at most B + m. -/
def Up (u B : 𝔐.N) (m : ℕ) : Prop := u ≤ B + (m : 𝔐.N)
theorem cast_mono {i j : ℕ} (h : i ≤ j) : (i : 𝔐.N) ≤ (j : 𝔐.N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [Nat.cast_add]; exact le_self_add
theorem Up.mono {i j : ℕ} (h : Up u B i) (l : i ≤ j) : Up u B j := h.trans (add_le_add_right (cast_mono l) B)
theorem up_zero : Up (0 : 𝔐.N) B 0 := _root_.zero_le
theorem up_of (h : u ≤ B) : Up u B 0 := h.trans le_self_add
theorem Up.max {i j : ℕ} (h : Up u B i) (k : Up v B j) : Up (Max.max u v) B (Max.max i j) := max_le (h.mono (le_max_left _ _)) (k.mono (le_max_right _ _))
theorem Up.succ {i : ℕ} (h : Up u B i) : Up (u + 1) B (i + 1) := by unfold Up; rw [Nat.cast_succ, ← add_assoc]; exact add_le_add_left h 1
theorem sc_cast (i : ℕ) : (sc i : 𝔐.N) = (i : 𝔐.N) := by
  induction i with
  | zero => rw [Nat.cast_zero]; rfl
  | succ i ih => rw [Nat.cast_succ, ← ih]; rfl
theorem c_cons {i j : ℕ} (h : Up (hc b) B i) (k : Up (hc X) B j) : Up (hc (cons b X)) B (Max.max i j + 1) := by rw [hc_cons]; exact (h.max k).succ
theorem c_nd (s : ℕ) {i j : ℕ} (h : Up (hc X) B i) (k : Up (hc Y) B j) : Up (hc (nd s X Y)) B (Max.max (s + 1) (Max.max i (Max.max j 0 + 1) + 1) + 1) := by
  have e : Up (hc (sc s + 1 : 𝔐.N)) B (s + 1) := (hc_le _).trans (by rw [sc_cast, Nat.cast_succ]; exact le_add_self)
  exact c_cons e (c_cons h (c_cons k (by rw [hc_zero]; exact up_zero)))
theorem c_oL : Up (hc (oL : 𝔐.N)) B 5 := by
  have z : Up (hc (0 : 𝔐.N)) B 0 := by rw [hc_zero]; exact up_zero
  exact (c_cons (c_nd 1 z z) z).mono (by decide)
theorem c_bx {i : ℕ} (h : Up (hc X) B i) : Up (hc (bx X)) B (Max.max (i + 2) 8) := (c_nd 2 h c_oL).mono (by omega)
theorem n_nd (s : ℕ) {i j : ℕ} (h : Up (hn x) B i) (k : Up (hn y) B j) : Up (hn (nd s x y)) B (Max.max i j + 1) := by rw [hn_nd]; exact (h.max k).succ
theorem n_t1 {i : ℕ} (h : Up (hn r) B (i + 1)) : Up (hn (t1 r)) B i := by
  by_cases r0 : r = 0
  · rw [r0, show t1 (0 : 𝔐.N) = 0 from le_antisymm (Gup.Rk.t1_le _) _root_.zero_le, hn_zero]; exact _root_.zero_le
  · have := (hn_t1 r0).trans h; rw [Nat.cast_succ, ← add_assoc] at this; exact le_of_add_le_add_right this
theorem n_t2 {i : ℕ} (h : Up (hn r) B (i + 1)) : Up (hn (t2 r)) B i := by
  by_cases r0 : r = 0
  · rw [r0, show t2 (0 : 𝔐.N) = 0 from le_antisymm (Gup.Rk.t2_le _) _root_.zero_le, hn_zero]; exact _root_.zero_le
  · have := (hn_t2 r0).trans h; rw [Nat.cast_succ, ← add_assoc] at this; exact le_of_add_le_add_right this
theorem n_0 : Up (hn (0 : 𝔐.N)) B 0 := by rw [hn_zero]; exact up_zero
theorem n_o0 : Up (hn (o0 : 𝔐.N)) B 1 := n_nd 0 n_0 n_0

/-! ### The sets -/

/-- **The parts of b/t, and the list X/t, are at most 12·hn t + 12 higher.** -/
theorem hc_all (t T : 𝔐.N) : hc (q1 t T) ≤ hc T + 12 * hn t + 12 ∧ hc (q2 t T) ≤ hc T + 12 * hn t + 12 ∧ hc (Qt t T) ≤ hc T + 12 * hn t + 12 := by
  have b0 : Fn fun v : Fin 2 → 𝔐.N => hc (v 1) + 12 * hn (v 0) + 12 := .add (.add (fn_hc.app1 (.var 1)) (.mul (.const _) (fn_hn.app1 (.var 0)))) (.const _)
  refine strong2 (R := fun t T => hc (q1 t T) ≤ hc T + 12 * hn t + 12 ∧ hc (q2 t T) ≤ hc T + 12 * hn t + 12 ∧ hc (Qt t T) ≤ hc T + 12 * hn t + 12)
    (.and (Fn.leF (fn_hc.app1 fn_q1) b0) (.and (Fn.leF (fn_hc.app1 fn_q2) b0) (Fn.leF (fn_hc.app1 fn_Qt) b0))) (fun t ih T => ?_) t T
  by_cases t0 : t = 0
  · obtain ⟨a, b, c⟩ := q_zero T
    rw [t0, a, b, c, hc_zero]; exact ⟨_root_.zero_le, _root_.zero_le, _root_.zero_le⟩
  obtain ⟨e1, e2, e3⟩ := q_eq t0 T
  have ed := hn_ne t0
  generalize hd' : Max.max (hn (t1 t)) (hn (t2 t)) = D at ed
  have h1 : hn (t1 t) ≤ D := hd' ▸ le_max_left _ _
  have h2 : hn (t2 t) ≤ D := hd' ▸ le_max_right _ _
  have fin {v : 𝔐.N} (h : Up v (hc T + 12 * D) 24) : v ≤ hc T + 12 * hn t + 12 := by
    refine h.trans (le_of_eq ?_); rw [ed]; push_cast; ring
  have low {v s S : 𝔐.N} (hs : hn s ≤ D) (hS : hc S ≤ hc T) (h : v ≤ hc S + 12 * hn s + 12) : Up v (hc T + 12 * D) 12 := by
    refine h.trans ?_; push_cast; exact add_le_add_left (add_le_add hS (mul_le _ _ _ _ le_rfl hs)) 12
  have o {S : 𝔐.N} (h : hc S ≤ hc T) : Up (hc S) (hc T + 12 * D) 0 := up_of (h.trans le_self_add)
  have a1 := hc_t1' T; have a2 := hc_t2' T; have a3 := hc_hd' T; have a4 := hc_tl' T
  have z : Up (hc (0 : 𝔐.N)) (hc T + 12 * D) 0 := by rw [hc_zero]; exact up_zero
  have Q1 (S : 𝔐.N) (h : hc S ≤ hc T) := low h1 h (ih _ (t1_lt t0) S).2.2
  have Q2 (S : 𝔐.N) (h : hc S ≤ hc T) := low h2 h (ih _ (t2_lt t0) S).2.2
  have P1 : Up (hc (qs q1 q2 (t1 t) T)) (hc T + 12 * D) 14 := (c_cons (low h1 le_rfl (ih _ (t1_lt t0) T).1) (c_cons (low h1 le_rfl (ih _ (t1_lt t0) T).2.1) z)).mono (by decide)
  have P2 : Up (hc (qs q1 q2 (t2 t) T)) (hc T + 12 * D) 14 := (c_cons (low h2 le_rfl (ih _ (t2_lt t0) T).1) (c_cons (low h2 le_rfl (ih _ (t2_lt t0) T).2.1) z)).mono (by decide)
  refine ⟨fin ?_, fin ?_, fin ?_⟩
  · rw [e1]; unfold Gup.Rk.s1; split_ifs
    · exact z.mono (by decide)
    · exact (c_nd 2 (Q1 _ a1) (o a2)).mono (by decide)
    · exact (c_nd 3 (Q1 _ a1) z).mono (by decide)
    · exact (c_nd 4 (o a1) (Q1 _ a2)).mono (by decide)
    · exact (c_nd 4 (Q1 _ a1) (c_cons (c_nd 2 (o a1) P2) (o a2))).mono (by decide)
    · exact (c_nd 2 (c_cons (c_nd 3 (c_cons (c_bx (o a1)) (c_cons (c_bx P1) (c_cons (c_bx P2) z))) z) z) (o a2)).mono (by decide)
    · exact (c_nd 4 (c_cons (c_bx P1) (c_cons (c_bx P2) z)) c_oL).mono (by decide)
  · rw [e2]; unfold Gup.Rk.s2; split_ifs
    · exact (c_nd 2 (o a1) (Q2 _ a2)).mono (by decide)
    · exact (c_nd 2 (c_cons (c_nd 3 (Q1 _ a1) z) z) (c_cons (c_nd 2 (o a1) P2) z)).mono (by decide)
    · exact z.mono (by decide)
  · rw [e3]; unfold Gup.Rk.s3; split_ifs
    · exact z.mono (by decide)
    · exact (c_cons (low h1 a3 (ih _ (t1_lt t0) _).1) (c_cons (low h1 a3 (ih _ (t1_lt t0) _).2.1) (o a4))).mono (by decide)
    · exact (c_cons (o a3) (Q1 _ a4)).mono (by decide)
theorem hc_quo (t X : 𝔐.N) : hc (Qt t X) ≤ hc X + 12 * hn t + 12 := (hc_all t X).2.2

/-! ### The codes -/

section
variable {i j : ℕ}
/-- The earlier values, for a part of t. -/
theorem sub_up (hu : hn u ≤ d) (hb : hn b ≤ g) (h : v ≤ hn b + 8 * hn u + 8) : Up v (g + 8 * d) 8 := by
  refine h.trans ?_; push_cast; exact add_le_add_left (add_le_add hb (mul_le _ _ _ _ le_rfl hu)) 8
/-- The earlier values, for t itself and a part of x. -/
theorem self_up (hb : hn b ≤ g) (h : v ≤ hn b + 8 * hn (nd i u w) + 8) : Up v (g + 8 * Max.max (hn u) (hn w)) 16 := by
  refine h.trans ((add_le_add_left (add_le_add_left hb _) 8).trans (le_of_eq ?_)); rw [hn_nd]; push_cast; ring
theorem fin_up (h : Up v (Max.max (hn a) (hn b) + 8 * Max.max (hn u) (hn w)) 17) : v ≤ hn (nd j a b) + 8 * hn (nd i u w) + 8 := by
  refine h.trans (le_of_eq ?_); rw [hn_nd, hn_nd]; push_cast; ring
theorem nil_up (h : Up v (8 * hn t) 8) : v ≤ hn (0 : 𝔐.N) + 8 * hn t + 8 := by rw [hn_zero, _root_.zero_add]; refine h.trans (le_of_eq ?_); push_cast; rfl
theorem cw_up {i j : ℕ} (h : Up (hn a) B i) (k : Up (hn r) B (j + 3)) : Up (hn (cw a r)) B (Max.max (Max.max i j + 4) (j + 3)) :=
  (n_nd 0 (n_nd 0 (n_nd 0 (n_nd 2 h (n_t1 (n_t1 (n_t1 k)))) n_0) (n_t2 (n_t1 k))) n_0).mono (by omega)
end

/-- The statement of `hn_all`. -/
def Rh (t x T : 𝔐.N) : Prop := (Ip t T → Ip x T → ¬ Le t x → hn (fp t T x) ≤ hn x + 8 * hn t + 8) ∧ (Il t T → Il x T → ¬ Le t x → hn (Ft t T x) ≤ hn x + 8 * hn t + 8)
theorem sig_Rh {k : ℕ} {f g h : (Fin k → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) (hh : Fn h) : Sig0 𝔐 fun v => Rh (f v) (g v) (h v) := by
  have b0 : Fn fun v => hn (g v) + 8 * hn (f v) + 8 := .add (.add (fn_hn.app1 hg) (.mul (.const _) (fn_hn.app1 hf))) (.const _)
  have n : Sig0 𝔐 fun v => ¬ Le (f v) (g v) := (sig_le.ap2 hf hg).not
  exact .and (.imp (sig_ip.ap2 hf hh) (.imp (sig_ip.ap2 hg hh) (.imp n (Fn.leF (fn_hn.app1 (fn_fp.app3 hf hh hg)) b0))))
    (.imp (sig_il.ap2 hf hh) (.imp (sig_il.ap2 hg hh) (.imp n (Fn.leF (fn_hn.app1 (fn_Ft.app3 hf hh hg)) b0))))
/-- **The code of x in the quotient by t is at most 8·hn t + 8 higher than x**, for t, x in the set with not t ≤ x. The cases are those of `map_all`. -/
theorem hn_all (t x T : 𝔐.N) : Rh t x T := by
  refine strong3 (R := Rh) (sig_Rh (.var 0) (.var 1) (.var 2)) (fun t iht x T => ?_) t x T
  refine strong2 (R := Rh t) (sig_Rh (.const _) (.var 0) (.var 1)) (fun x ihx T => ⟨fun ht hx n => ?_, fun ht hx n => ?_⟩) x T
  · have ml1 {p q : 𝔐.N} : hn p ≤ Max.max (hn p) (hn q) := le_max_left _ _
    have ml2 {p q : 𝔐.N} : hn q ≤ Max.max (hn p) (hn q) := le_max_right _ _
    have o {v g d : 𝔐.N} (h : v ≤ g) : Up v (g + 8 * d) 0 := up_of (h.trans le_self_add)
    rcases ip_form ht with ⟨rfl, rfl⟩ | ⟨X, Y, rfl⟩ | ⟨X, rfl⟩ | ⟨A, C, rfl⟩ | rfl
    · rw [ip_U.mp hx] at n; exact absurd (le_nil.mpr rfl) n
    · obtain ⟨u, w, rfl, a1, a2⟩ := ip_P.mp ht
      obtain ⟨x, y, rfl, b1, b2⟩ := ip_P.mp hx
      rw [le_00] at n
      rw [fp_P]; refine fin_up ?_
      split_ifs with c
      · exact (n_nd 1 (n_nd 0 (n_nd 0 (o ml1) (sub_up ml2 ml2 ((iht w (lt_nd2 _ _ _) y Y).2 a2 b2 fun h => n ⟨rfl, c, h⟩))) n_0) n_0).mono (by decide)
      · exact (n_nd 0 (n_nd 0 (sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) x X).2 a1 b1 c)) (o ml2)) n_0).mono (by decide)
    · rcases ip_W.mp ht with rfl | ⟨u, w, rfl, a1, a2⟩
      · exact absurd (zero_W hx) n
      rcases ip_W.mp hx with rfl | ⟨b, y, rfl, b1, b2⟩
      · rw [fp_W0]; exact nil_up (n_o0.mono (by decide))
      rw [le_n2] at n
      by_cases c : Le u b
      · rw [fp_Wl c]; refine fin_up ?_
        exact (n_nd 1 (n_nd 0 (n_nd 0 n_o0 (n_nd 0 (n_nd 0 (o ml1) (sub_up ml2 ml2 ((iht w (lt_nd2 _ _ _) y (pW X)).1 a2 b2 fun h => n (.inr ⟨rfl, c, h⟩)))) n_0)) n_0) n_0).mono (by decide)
      · have i := sub_up (d := Max.max (hn u) (hn w)) (g := Max.max (hn b) (hn y)) ml1 ml1 ((iht u (lt_nd1 _ _ _) b X).2 a1 b1 c)
        have n' : ¬ Le (nd 2 u w) y := fun h => n (.inl h)
        have k := self_up (g := Max.max (hn b) (hn y)) ml2 ((ihx y (lt_nd2 _ _ _) (pW X)).1 ht b2 n')
        rcases il_ww ((map_all _ _ _).1 ht b2 n') with ⟨a, e, -⟩ | ⟨a, e, h, -, -⟩
        · rw [fp_Wa c w X y e]; refine fin_up ?_
          rw [e] at k
          have k1 := n_t1 (i := 15) k; rw [t1_nd] at k1
          exact (n_nd 0 (n_nd 2 i k1) n_0).mono (by decide)
        · rw [fp_Wb c w X y h]; refine fin_up ?_
          rw [h] at k
          have k1 := n_t1 (i := 14) (n_t1 (i := 15) k); rw [t1_nd, t1_nd] at k1
          have k2 := n_t2 (i := 13) k1; have k3 := n_t1 (i := 12) (n_t1 (i := 13) k1)
          rw [t2_nd] at k2; rw [t1_nd, t1_nd] at k3
          exact (n_nd 1 (n_nd 0 (n_nd 0 (n_nd 0 (n_nd 2 i k3) n_0) k2) n_0) n_0).mono (by decide)
    · rcases ip_T.mp ht with ⟨u, rfl, a1⟩ | ⟨u, w, rfl, a1, a2⟩ | ⟨u, w, rfl, a1, a2⟩
      · have J {y g : 𝔐.N} (l : y < x) (lg : hn y ≤ g) (h : Ip y (pT A C)) (m : ¬ Le (nd 0 u 0) y) := n_t1 (i := 15) (self_up lg ((ihx y l (pT A C)).1 ht h m))
        rcases ip_T.mp hx with ⟨c, rfl, b1⟩ | ⟨b, y, rfl, b1, b2⟩ | ⟨y, z, rfl, b1, b2⟩
        · rw [le_00] at n
          rw [fp_T00]; refine fin_up ?_
          exact (n_nd 0 (n_nd 0 (sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) c C).2 a1 b1 fun h => n ⟨rfl, h, le_nil.mpr rfl⟩)) n_0) n_0).mono (by decide)
        · rw [le_n2] at n
          rw [fp_T02]; refine fin_up ?_
          exact (n_nd 0 (n_nd 2 (o ml1) (J (lt_nd2 _ _ _) ml2 b2 fun h => n (.inl h))) n_0).mono (by decide)
        · rw [le_n3] at n
          rw [fp_T03]; refine fin_up ?_
          exact (n_nd 0 (n_nd 3 (J (lt_nd1 _ _ _) ml1 b1 fun h => n (.inl h)) (J (lt_nd2 _ _ _) ml2 b2 fun h => n (.inr (.inl h)))) n_0).mono (by decide)
      · have J {y g : 𝔐.N} (l : y < x) (lg : hn y ≤ g) (h : Ip y (pT A C)) (m : ¬ Le (nd 2 u w) y) := n_t1 (i := 15) (self_up lg ((ihx y l (pT A C)).1 ht h m))
        rcases ip_T.mp hx with ⟨c, rfl, b1⟩ | ⟨b, y, rfl, b1, b2⟩ | ⟨y, z, rfl, b1, b2⟩
        · rw [fp_T20]; refine fin_up ?_
          exact (n_nd 0 (n_nd 0 (n_nd 1 (o ml1) n_0) n_0) n_0).mono (by decide)
        · rw [le_n2] at n
          rw [fp_T22]; refine fin_up ?_
          split_ifs with c
          · exact (n_nd 0 (n_nd 2 (sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) b A).2 a1 b1 fun h => n (.inr ⟨rfl, h, c⟩))) (J (lt_nd2 _ _ _) ml2 b2 fun h => n (.inl h))) n_0).mono (by decide)
          · exact (n_nd 0 (n_nd 0 (n_nd 0 (n_nd 0 (o ml1) (sub_up ml2 ml2 ((iht w (lt_nd2 _ _ _) y (pT A C)).1 a2 b2 c))) n_0) n_0) n_0).mono (by decide)
        · rw [le_n3] at n
          rw [fp_T23]; refine fin_up ?_
          exact (n_nd 0 (n_nd 3 (J (lt_nd1 _ _ _) ml1 b1 fun h => n (.inl h)) (J (lt_nd2 _ _ _) ml2 b2 fun h => n (.inr (.inl h)))) n_0).mono (by decide)
      · have J {y g : 𝔐.N} (l : y < x) (lg : hn y ≤ g) (h : Ip y (pT A C)) (m : ¬ Le (nd 3 u w) y) := self_up lg ((ihx y l (pT A C)).1 ht h m)
        rcases ip_T.mp hx with ⟨c, rfl, b1⟩ | ⟨b, y, rfl, b1, b2⟩ | ⟨y, z, rfl, b1, b2⟩
        · rw [fp_T30]; refine fin_up ?_
          exact (n_nd 0 (n_nd 0 n_o0 (o ml1)) n_0).mono (by decide)
        · rw [le_n2] at n
          rw [fp_T32]; refine fin_up ?_
          exact (cw_up (j := 13) (n_nd 0 (n_nd 0 (o ml1) n_o0) n_0) (J (lt_nd2 _ _ _) ml2 b2 fun h => n (.inl h))).mono (by decide)
        · rw [le_n3] at n
          rw [fp_T33]; refine fin_up ?_
          split_ifs with c
          · exact (cw_up (j := 13) (n_nd 1 (n_nd 1 (n_nd 0 (n_nd 0 (sub_up ml2 ml2 ((iht w (lt_nd2 _ _ _) z (pT A C)).1 a2 b2 fun h => n (.inr (.inr ⟨rfl, c, h⟩)))) n_o0) n_0) n_0) n_0) (J (lt_nd1 _ _ _) ml1 b1 fun h => n (.inl h))).mono (by decide)
          · exact (cw_up (j := 13) (n_nd 1 (n_nd 0 (n_nd 0 (sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) y (pT A C)).1 a1 b1 c)) n_o0) n_0) n_0) (J (lt_nd2 _ _ _) ml2 b2 fun h => n (.inr (.inl h)))).mono (by decide)
    · have key {i : ℕ} (hi : i = 3 ∨ i = 4) {u w : 𝔐.N} (et : t = nd i u w) (a1 : Ip u pL) (a2 : Ip w pL) : hn (fp t pL x) ≤ hn x + 8 * hn t + 8 := by
        subst et
        have J {y g : 𝔐.N} (l : y < x) (lg : hn y ≤ g) (h : Ip y pL) (m : ¬ Le (nd i u w) y) := n_t1 (i := 15) (self_up lg ((ihx y l pL).1 ht h m))
        have N {j : ℕ} {y z : 𝔐.N} (hj : j = 3 ∨ j = 4) (ex : x = nd j y z) (b1 : Ip y pL) (b2 : Ip z pL) : hn (fp (nd i u w) pL x) ≤ hn x + 8 * hn (nd i u w) + 8 := by
          subst ex
          have n1 : ¬ Le (nd i u w) y := fun h => n (by rcases hj with rfl | rfl <;> simp [h])
          have n2 : ¬ Le (nd i u w) z := fun h => n (by rcases hj with rfl | rfl <;> simp [h])
          refine fin_up ?_
          by_cases ij : j = i
          · subst ij
            have n3 : ¬ (Le u y ∧ Le w z) := fun h => n (by rcases hj with rfl | rfl <;> simp [h])
            rw [fp_Le]; split_ifs with c
            · exact (n_nd 0 (n_nd 2 (n_nd 1 (n_nd 0 (n_nd 0 (sub_up ml2 ml2 ((iht w (lt_nd2 _ _ _) z pL).1 a2 b2 fun h => n3 ⟨c, h⟩)) n_o0) n_0) n_0) (J (lt_nd1 _ _ _) ml1 b1 n1)) n_0).mono (by decide)
            · exact (n_nd 0 (n_nd 2 (n_nd 0 (n_nd 0 (sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) y pL).1 a1 b1 c)) n_o0) n_0) (J (lt_nd2 _ _ _) ml2 b2 n2)) n_0).mono (by decide)
          · rw [fp_Ln ij]; exact (n_nd 0 (n_nd 3 (J (lt_nd1 _ _ _) ml1 b1 n1) (J (lt_nd2 _ _ _) ml2 b2 n2)) n_0).mono (by decide)
        rcases ip_L.mp hx with x0 | ⟨y, z, e, b1, b2⟩ | ⟨y, z, e, b1, b2⟩
        · rw [x0, fp_L0]; exact nil_up ((n_nd 0 (n_nd 0 n_o0 n_0) n_0).mono (by decide))
        · exact N (.inl rfl) e b1 b2
        · exact N (.inr rfl) e b1 b2
      rcases ip_L.mp ht with t0 | ⟨u, w, e, a, b⟩ | ⟨u, w, e, a, b⟩
      · rw [t0] at n; exact absurd (zero_L hx) n
      · exact key (.inl rfl) e a b
      · exact key (.inr rfl) e a b
  · have ml1 {p q : 𝔐.N} : hn p ≤ Max.max (hn p) (hn q) := le_max_left _ _
    have o {v g d : 𝔐.N} (h : v ≤ g) : Up v (g + 8 * d) 0 := up_of (h.trans le_self_add)
    obtain ⟨b, Y, rfl, ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩⟩ := il_cases ht
    · obtain ⟨b', Y', e, ⟨y, rfl, a'⟩ | ⟨y, rfl, a'⟩⟩ := il_cases hx <;> obtain ⟨rfl, rfl⟩ := cons_inj.mp e
      · rw [le_00] at n
        rw [Ft_00]; exact fin_up ((sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) y b).1 a a' fun h => n ⟨rfl, h, le_nil.mpr rfl⟩)).mono (by decide))
      · rw [Ft_01]; exact fin_up ((n_nd 1 (n_nd 1 (o ml1) n_0) n_0).mono (by decide))
    · obtain ⟨b', Y', e, ⟨y, rfl, a'⟩ | ⟨y, rfl, a'⟩⟩ := il_cases hx <;> obtain ⟨rfl, rfl⟩ := cons_inj.mp e
      · rw [Ft_10]; exact fin_up ((n_nd 0 (o ml1) n_0).mono (by decide))
      · rw [le_11] at n
        rw [Ft_11]; exact fin_up ((n_nd 1 (sub_up ml1 ml1 ((iht u (lt_nd1 _ _ _) y Y).2 a a' fun h => n ⟨rfl, h, le_nil.mpr rfl⟩)) n_0).mono (by decide))
theorem hn_map (ht : Il t X) (hx : Il x X) (n : ¬ Le t x) : hn (Ft t X x) ≤ hn x + 8 * hn t + 8 := (hn_all t x X).2 ht hx n

/-! ### Labels, and the lists L -/

/-- A label, as an element, is at most as high as it has nodes. -/
theorem hn_kap (h : Lab b) : hn (kap b) ≤ wt b := by
  refine strong1 (R := fun b => Lab b → hn (kap b) ≤ wt b) (.imp (sig_lab.ap1 (.var 0)) (Fn.leF (fn_hn.app1 fn_kap) fn_wt)) (fun b ih h => ?_) b h
  have two {x y : 𝔐.N} (h : hn (kap x) ≤ wt x) (k : hn (kap y) ≤ wt y) : Max.max (hn (kap x)) (hn (kap y)) + 1 ≤ wt x + wt y + 2 :=
    add_le_add (max_le (h.trans le_self_add) (k.trans le_add_self)) (by rw [← one_add_one_eq_two]; exact le_self_add)
  rcases lab_cases h with rfl | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, rfl, hx, hy⟩
  · rw [kap_cc, hn_zero]; exact _root_.zero_le
  · rw [kap_hh, hn_nd, wt_hh]; exact two (ih _ (lt_node _ _ _ _).1 hx) (ih _ (lt_node _ _ _ _).2.1 hy)
  · rw [kap_kk, hn_nd, wt_kk]; exact two (ih _ (lt_node _ _ _ _).1 hx) (ih _ (lt_node _ _ _ _).2.1 hy)
/-- **The height of the code of a label in the set of L.** -/
theorem hn_cd (hb : Lab b) (o : Okl L) (m : mm (theMp 𝔐) b L) : hn (cd (theMp 𝔐) b L) ≤ wt b + 1 + 8 * er L := by
  refine strong1 (R := fun L => Okl L → mm (theMp 𝔐) b L → hn (cd (theMp 𝔐) b L) ≤ wt b + 1 + 8 * er L) (.imp sig_okl (.imp ((sig_mm _).ap2 (.const _) (.var 0))
    (Fn.leF (fn_hn.app1 ((fn_cd _).app2 (.const _) (.var 0))) (.add (.const _) (.mul (.const _) fn_er))))) (fun L ih o m => ?_) L o m
  by_cases L0 : L = 0
  · rw [L0, cd_nil, hn_nd, hn_zero, max_eq_left _root_.zero_le]; exact (add_le_add_left (hn_kap hb) 1).trans le_self_add
  obtain ⟨e, eL, o', ie⟩ := okl_ne L0 o
  have i := ih _ (tl_lt L0) o'
  revert i o' ie m; rw [eL]; generalize tl L = K
  rw [tl_cons, mm_cons, cd_cons, er_cons]
  intro m o' ie i
  refine (hn_map ie (cd_in _ hb o' m.1) m.2).trans ((add_le_add_left (add_le_add_left (i m.1) _) 8).trans (le_of_eq ?_))
  ring
/-- **The measure of a set of labels after one more removal.** -/
theorem ml_quo (hb : Lab b) (o : Okl L) (m : mm (theMp 𝔐) b L) : ml (cons (pair (cd (theMp 𝔐) b L) (Ty L)) L) ≤ 128 * (ml L + wt b + 1) := by
  have h := hn_cd hb o m
  have q := hc_quo (cd (theMp 𝔐) b L) (Ty L)
  generalize cd (theMp 𝔐) b L = e at h q
  rw [ml, ml, Ty_cons, er_cons]
  calc hc (Qt e (Ty L)) + (er L + hn e + 1) ≤ hc (Ty L) + 12 * hn e + 12 + (er L + hn e + 1) := add_le_add_left q _
    _ = hc (Ty L) + er L + 13 + 13 * hn e := by ring
    _ ≤ hc (Ty L) + er L + 13 + 13 * (wt b + 1 + 8 * er L) := add_le_add_right (mul_le _ _ _ _ le_rfl h) _
    _ ≤ _ := (le_iff _ _).mpr ⟨127 * hc (Ty L) + 23 * er L + 115 * wt b + 102, by ring⟩

end LogicUnity.CrossRepo.WeakBase.FinTap.Hts
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.hc_quo
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.hn_map
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.ml_quo
