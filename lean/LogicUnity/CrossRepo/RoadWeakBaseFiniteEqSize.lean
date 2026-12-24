import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqRows

/-!
# WEAK BASE, the finite forms for terms and for canonical codes, part 3: rows of an expression against symbols of its term

In every model of RCA₀, with G n = 2^(4n²). `QQ i u` is the term of the expression u, seen from the stage i (`RoadWeakBaseWoKruskalMap`), `sy` the number of symbols of a term, `ro u` the number of rows of u.
* **`sy_le`**: sy(QQ i u) ≤ G(ro u). **`ro_le`**: ro u ≤ G(i + sy(QQ i u)). Both for printable sorted expressions.
* **`si_adds`**: the number of symbols of `QQ 0 u` is a size for which `slow` works. `G_hh`: G(k + i) ≤ 2^(k'^(i+1)) for some k'.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase RCA0 Wob WoK Ftm Ktc Kcn
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_mul pw_le pw_base one_le_pw lt_pw pw_succ pw_zero pw_one lw fn_lw)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b c d e i j k m n p q r s t u w x y z M : 𝔐.N}

set_option autoImplicit false

/-! ### The bound -/

theorem nu2 : (nu 2 : 𝔐.N) = 2 := by simp only [nu]; ring
theorem nu3 : (nu 3 : 𝔐.N) = 3 := by simp only [nu]; ring
theorem nu4 : (nu 4 : 𝔐.N) = 4 := by simp only [nu]; ring
theorem nu5 : (nu 5 : 𝔐.N) = 5 := by simp only [nu]; ring
theorem nu6 : (nu 6 : 𝔐.N) = 6 := by simp only [nu]; ring
theorem lb_eq (n P Q : 𝔐.N) : lb n P Q = n * 6 + 2 + (4 + (P + Q)) := by rw [lb, Urd.tbl, nu2, nu4, nu6]
/-- a ≤ b, if b = a + c. -/
theorem le_wit (c : 𝔐.N) (h : b = a + c) : a ≤ b := (le_iff _ _).mpr ⟨c, h⟩

/-- 2^(4n²). -/
noncomputable def G (n : 𝔐.N) : 𝔐.N := pw (1 + 1) (4 * (n * n))
theorem fn_G : Fn fun v : Fin 1 → 𝔐.N => G (v 0) := by unfold G; rdd [fn_pw.app2, Fn.mul]
theorem two_le : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
theorem G_mono (h : m ≤ n) : G m ≤ G n := pw_le two_le (mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ h h))
theorem one_le_G (n : 𝔐.N) : 1 ≤ G n := one_le_pw two_le _
/-- One more in the argument gives a factor 16(M+1)². -/
theorem G_step (M : 𝔐.N) : 16 * (M + 1) * (M + 1) * G M ≤ G (M + 1) := by
  have a := lt_pw (M := (1 + 1 : 𝔐.N)) le_rfl M
  have b : (16 : 𝔐.N) = pw (1 + 1) (1 + 1 + 1 + 1) := by rw [pw_succ, pw_succ, pw_succ, pw_one]; ring
  have e : 4 * ((M + 1) * (M + 1)) = (1 + 1 + 1 + 1) + M + M + 4 * (M * M) + 6 * M := by ring
  calc _ ≤ pw (1 + 1) (1 + 1 + 1 + 1) * pw (1 + 1) M * pw (1 + 1) M * G M := mul_le _ _ _ _ (mul_le _ _ _ _ (mul_le _ _ _ _ b.le a) a) le_rfl
    _ = pw (1 + 1) ((1 + 1 + 1 + 1) + M + M + 4 * (M * M)) := by rw [G, ← pw_add, ← pw_add, ← pw_add]
    _ ≤ _ := by rw [G, e]; exact pw_le two_le le_self_add
theorem pw_two_G (n : 𝔐.N) : pw (1 + 1) n ≤ G n := by
  refine pw_le two_le ?_
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · exact _root_.zero_le
  · exact le_wit (4 * (n * n) + 7 * n + 3) (by ring)

/-! ### Symbols -/

theorem sy_gi (p k : 𝔐.N) : sy (gi p k) = k + sy p := by
  refine strong1 (R := fun k => sy (gi p k) = k + sy p) (by rdd [fn_sy.app1, fn_gi.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [gi_zero, _root_.zero_add]
  · rw [gi_succ, sy_gg, ih k (lt_succ_self k)]; ring
theorem sy_QQ0 (i : 𝔐.N) : sy (QQ i 0) = 2 := by rw [QQ_seed, sy_gg, sy_cc]; ring
theorem sy_QQ (h : u ≠ 0) (i : 𝔐.N) : sy (QQ i u) = mns (hd u) i + (1 + sy (QQ (hd u) (t1 u)) + sy (QQ (hd u) (t2 u)) + sy (QS (hd u) (t3 u))) := by rw [QQ_ne h, sy_gi, WoK.X, sy_ff]
theorem sy_QSn (i : 𝔐.N) : sy (QS i 0) = 1 := by rw [QS_nil, sy_cc]
theorem sy_QSc (h : s ≠ 0) (i : 𝔐.N) : sy (QS i s) = 1 + sy (QQ i (ato s)) + sy (EE (xp s)) + sy (QS i (tl s)) := by rw [QS_ne h, sy_ff]

/-- **At most G(rows) symbols**, for expressions and for sums. -/
theorem sy_all (u : 𝔐.N) : ∀ i : 𝔐.N, (HP i u → sy (QQ i u) ≤ G (ro u)) ∧ (HS i u → Go u → sy (QS i u) ≤ 1 + (G (leng u + ta u) + 5) * (leng u + ta u)) := by
  refine strong2 (R := fun u i => (HP i u → sy (QQ i u) ≤ G (ro u)) ∧ (HS i u → Go u → sy (QS i u) ≤ 1 + (G (leng u + ta u) + 5) * (leng u + ta u)))
    (by rdd [sig_hp.ap2, sig_hs.ap2, sig_go.ap1, fn_sy.app1, fn_QQ.app2, fn_QS.app2, fn_G.app1, fn_ro.app1, fn_ta.app1, fn_leng.app1, Fn.mul]) (fun u ih i => ⟨fun h => ?_, fun h g => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, sy_QQ0, ro_zero, nu5]
      exact (le_wit 4 (by ring) : (2 : 𝔐.N) ≤ 5 + 1).trans ((lt_pw (M := (1 + 1 : 𝔐.N)) le_rfl _).trans (pw_two_G _))
    obtain ⟨-, h0, h1, h2, h3, g⟩ := (hp_iff.mp h).resolve_left u0
    have i1 := (ih _ (t1_lt u0) (hd u)).1 h1
    have i2 := (ih _ (t2_lt u0) (hd u)).1 h2
    have i3 := (ih _ (t3_lt u0) (hd u)).2 h3 g
    rw [sy_QQ u0, ro_ne u0, lb_eq]
    have m := mns_le (hd u) i
    generalize mns (hd u) i = m0 at *
    generalize sy (QQ (hd u) (t1 u)) = A at *
    generalize sy (QQ (hd u) (t2 u)) = B at *
    generalize sy (QS (hd u) (t3 u)) = S at *
    generalize ro (t1 u) = p at *
    generalize ro (t2 u) = q at *
    generalize ta (t3 u) = t at *
    generalize leng (t3 u) = r at *
    generalize hd u = h' at *
    have l1 : p ≤ p + h' + q + (r + t) := le_wit (h' + q + (r + t)) (by ring)
    have l2 : q ≤ p + h' + q + (r + t) := le_wit (p + h' + (r + t)) (by ring)
    have l3 : r + t ≤ p + h' + q + (r + t) := le_add_self
    have l4 : h' ≤ p + h' + q + (r + t) := le_wit (p + q + (r + t)) (by ring)
    have b1 := i1.trans (G_mono l1); have b2 := i2.trans (G_mono l2)
    have b3 := i3.trans (add_le_add_right (mul_le _ _ _ _ (add_le_add_left (G_mono l3) 5) l3) 1)
    refine LE.le.trans ?_ ((G_step (p + h' + q + (r + t))).trans (G_mono (le_wit (6*h'*r + 5*h' + p*r + p + q*r + 5*r + 5) (by ring))))
    have m' := m.trans l4
    obtain ⟨g', eg⟩ := (le_iff _ _).mp (one_le_G (p + h' + q + (r + t)))
    refine (add_le_add m' (add_le_add (add_le_add (add_le_add_right b1 1) b2) b3)).trans ?_
    rw [eg]
    generalize p + h' + q + (r + t) = M
    exact le_wit (16*M*M*g' + 16*M*M + 31*M*g' + 25*M + 14*g' + 12) (by ring)
  · by_cases u0 : u = 0
    · rw [u0, sy_QSn]; exact le_self_add
    obtain ⟨-, h1, h2⟩ := (hs_iff.mp h).resolve_left u0
    obtain ⟨-, nf, -, g'⟩ := (go_iff.mp g).resolve_left u0
    have i1 := (ih _ (ato_lt u0) i).1 h1
    have i2 := (ih _ (tl_lt u0) i).2 h2 g'
    have i3 := sy_EE _ nf
    rw [sy_QSc u0, leng_ne u0, ta_ne u0]
    generalize sy (QQ i (ato u)) = A at *
    generalize sy (EE (xp u)) = B at *
    generalize sy (QS i (tl u)) = S at *
    generalize ro (ato u) = o at *
    generalize lw (xp u) = w at *
    generalize ta (tl u) = t at *
    generalize leng (tl u) = r at *
    have b1 := i1.trans (G_mono (le_wit (r + 1 + w + t) (by ring) : o ≤ r + 1 + (o + w + t)))
    have b2 := i2.trans (add_le_add_right (mul_le _ _ _ _ (add_le_add_left (G_mono (le_wit (1 + o + w) (by ring) : r + t ≤ r + 1 + (o + w + t))) 5) le_rfl) 1)
    obtain ⟨g', eg⟩ := (le_iff _ _).mp (one_le_G (r + 1 + (o + w + t)))
    refine (add_le_add (add_le_add (add_le_add_right b1 1) i3) b2).trans ?_
    rw [eg]
    exact le_wit (g'*o + g'*w + 6*o + 3*w + 3) (by ring)
/-- **The term of an expression with r rows has at most 2^(4r²) symbols.** -/
theorem sy_le (h : HP i u) : sy (QQ i u) ≤ G (ro u) := (sy_all u i).1 h

/-! ### Rows -/

/-- The word of a notation is at most exponential in the number of symbols. -/
theorem lw_le (x : 𝔐.N) (h : NF x) : lw x ≤ pw (1 + 1) (sy (EE x)) := by
  revert h
  refine strong1 (R := fun x => NF x → lw x ≤ pw (1 + 1) (sy (EE x))) (by rdd [sig_nf.ap1, fn_leng.app1, fn_pwW.app1, fn_pw.app2, fn_sy.app1, fn_EE.app1]) (fun x ih h => ?_) x
  rcases nf_iff.mp h with rfl | ⟨p, h1, h2, -⟩
  · rw [Fnf.lw_zero]; exact _root_.zero_le
  have x0 : x ≠ 0 := by rw [p]; exact om_ne _ _ _
  have i1 := ih _ (ex_lt x0) h1
  have i2 := ih _ (re_lt x0) h2
  have L : lw x = (co x + 1) * (1 + lw (ex x)) + lw (re x) := (congrArg lw p).trans (Fnf.lw_om h1 h2 _)
  have k := lt_pw (M := (1 + 1 : 𝔐.N)) le_rfl (co x)
  rw [L, EE_ne x0, sy_ff, sy_NU, show 1 + ((1 + 1 + 1) * co x + 1) + sy (EE (ex x)) + sy (EE (re x)) = (1 + 1) + co x + co x + co x + sy (EE (ex x)) + sy (EE (re x)) by ring, pw_add, pw_add, pw_add, pw_add, pw_add, pw_succ, pw_one]
  refine (add_le_add (mul_le _ _ _ _ k (add_le_add_right i1 1)) i2).trans ?_
  obtain ⟨a, ea⟩ := (le_iff _ _).mp (one_le_pw (two_le (𝔐 := 𝔐)) (co x))
  obtain ⟨b, eb⟩ := (le_iff _ _).mp (one_le_pw (two_le (𝔐 := 𝔐)) (sy (EE (ex x))))
  obtain ⟨c, ec⟩ := (le_iff _ _).mp (one_le_pw (two_le (𝔐 := 𝔐)) (sy (EE (re x))))
  rw [ea, eb, ec]
  exact le_wit (4*a*a*a*b*c + 4*a*a*a*b + 4*a*a*a*c + 4*a*a*a + 12*a*a*b*c + 12*a*a*b + 12*a*a*c + 12*a*a + 12*a*b*c + 11*a*b + 12*a*c + 10*a + 4*b*c + 3*b + 3*c + 1) (by ring)
/-- **At most G(symbols) rows**, for expressions and for sums. -/
theorem ro_all (u : 𝔐.N) : ∀ i : 𝔐.N, (HP i u → ro u ≤ G (i + sy (QQ i u))) ∧ (HS i u → Go u → leng u ≤ sy (QS i u) ∧ ta u ≤ 2 * G (i + sy (QS i u)) * sy (QS i u)) := by
  refine strong2 (R := fun u i => (HP i u → ro u ≤ G (i + sy (QQ i u))) ∧ (HS i u → Go u → leng u ≤ sy (QS i u) ∧ ta u ≤ 2 * G (i + sy (QS i u)) * sy (QS i u)))
    (by rdd [sig_hp.ap2, sig_hs.ap2, sig_go.ap1, fn_sy.app1, fn_QQ.app2, fn_QS.app2, fn_G.app1, fn_ro.app1, fn_ta.app1, fn_leng.app1, Fn.mul]) (fun u ih i => ⟨fun h => ?_, fun h g => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, sy_QQ0, ro_zero, nu5]
      have : (5 : 𝔐.N) ≤ 16 * (0 + 1) * (0 + 1) * G 0 := (le_wit 11 (by ring) : (5 : 𝔐.N) ≤ 16 * (0 + 1) * (0 + 1) * 1).trans (mul_le _ _ _ _ le_rfl (one_le_G 0))
      exact (this.trans (G_step 0)).trans (G_mono (le_wit (i + 1) (by ring)))
    obtain ⟨-, h0, h1, h2, h3, g⟩ := (hp_iff.mp h).resolve_left u0
    have i1 := (ih _ (t1_lt u0) (hd u)).1 h1
    have i2 := (ih _ (t2_lt u0) (hd u)).1 h2
    obtain ⟨i3, i4⟩ := (ih _ (t3_lt u0) (hd u)).2 h3 g
    rw [sy_QQ u0, ro_ne u0, lb_eq, ← _root_.add_assoc i, mns_add h0]
    generalize sy (QQ (hd u) (t1 u)) = A at *
    generalize sy (QQ (hd u) (t2 u)) = B at *
    generalize sy (QS (hd u) (t3 u)) = S at *
    generalize ro (t1 u) = p at *
    generalize ro (t2 u) = q at *
    generalize ta (t3 u) = t at *
    generalize leng (t3 u) = r at *
    generalize hd u = h' at *
    have b1 := i1.trans (G_mono (le_wit (B + S) (by ring) : h' + A ≤ h' + A + B + S))
    have b2 := i2.trans (G_mono (le_wit (A + S) (by ring) : h' + B ≤ h' + A + B + S))
    have l3 : S ≤ h' + A + B + S := le_add_self
    have l4 : h' ≤ h' + A + B + S := le_wit (A + B + S) (by ring)
    have b3 := i4.trans (mul_le _ _ _ _ (mul_le _ _ _ _ le_rfl (G_mono (le_wit (A + B) (by ring) : h' + S ≤ h' + A + B + S))) l3)
    have l5 := i3.trans l3
    rw [show h' + (1 + A + B + S) = h' + A + B + S + 1 by ring]
    refine LE.le.trans ?_ (G_step _)
    obtain ⟨g', eg⟩ := (le_iff _ _).mp (one_le_G (h' + A + B + S))
    rw [eg] at b1 b2 b3 ⊢
    generalize h' + A + B + S = M at *
    refine (add_le_add (add_le_add b1 (mul_le _ _ _ _ (add_le_add_left l5 1) (add_le_add (add_le_add_left (mul_le _ _ _ _ l4 le_rfl) 2) (add_le_add_right (add_le_add b1 b2) 4)))) b3).trans ?_
    exact le_wit (16*M*M*g' + 10*M*M + 28*M*g' + 16*M + 13*g' + 7) (by ring)
  · by_cases u0 : u = 0
    · rw [u0, leng_nil, ta_zero]; exact ⟨_root_.zero_le, _root_.zero_le⟩
    obtain ⟨-, h1, h2⟩ := (hs_iff.mp h).resolve_left u0
    obtain ⟨-, nf, -, g'⟩ := (go_iff.mp g).resolve_left u0
    have i1 := (ih _ (ato_lt u0) i).1 h1
    obtain ⟨i2, i4⟩ := (ih _ (tl_lt u0) i).2 h2 g'
    have i3 := (lw_le _ nf).trans (pw_two_G _)
    rw [sy_QSc u0, leng_ne u0, ta_ne u0]
    generalize sy (QQ i (ato u)) = A at *
    generalize sy (EE (xp u)) = B at *
    generalize sy (QS i (tl u)) = S at *
    refine ⟨(add_le_add_left i2 1).trans (le_wit (A + B) (by ring)), ?_⟩
    have b1 := i1.trans (G_mono (le_wit (1 + B + S) (by ring) : i + A ≤ i + (1 + A + B + S)))
    have b2 := i3.trans (G_mono (le_wit (i + 1 + A + S) (by ring) : B ≤ i + (1 + A + B + S)))
    have b3 := i4.trans (mul_le _ _ _ _ (mul_le _ _ _ _ le_rfl (G_mono (le_wit (1 + A + B) (by ring) : i + S ≤ i + (1 + A + B + S)))) le_rfl)
    refine (add_le_add (add_le_add b1 b2) b3).trans ?_
    generalize G (i + (1 + A + B + S)) = g
    exact le_wit (2*A*g + 2*B*g) (by ring)
/-- **An expression whose term has n symbols has at most 2^(4(i+n)²) rows.** -/
theorem ro_le (h : HP i u) : ro u ≤ G (i + sy (QQ i u)) := (ro_all u i).1 h

/-! ### The symbols of X -/

theorem sy_gE (s : 𝔐.N) : sy (QQ 0 (gE s)) = 5 + sy (QS 0 s) := by rw [gE, sy_QQ (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv, mns_self, sy_QQ0]; ring
theorem sy_at (i x s : 𝔐.N) : sy (QS i (cons (at' x) s)) = 2 + sy (QQ i x) + sy (QS i s) := by
  rw [sy_QSc (cons_ne _ _), tl_cons, show ato (cons (at' x) s) = x by simp [ato, op, at'], show xp (cons (at' x) s) = 0 by simp [xp, at'], EE_zero, sy_cc]; ring
theorem sy_up (a : 𝔐.N) : sy (QQ 0 (up a)) = 8 + sy (QQ 0 a) := by rw [up, sy_gE, sy_at, sy_QSn]; ring
theorem sy_cq (x s n : 𝔐.N) : sy (QS 0 (cq x n s)) = n * (2 + sy (QQ 0 x)) + sy (QS 0 s) := by
  refine strong1 (R := fun n => sy (QS 0 (cq x n s)) = n * (2 + sy (QQ 0 x)) + sy (QS 0 s)) (by rdd [fn_sy.app1, fn_QS.app2, fn_QQ.app2, fn_cq.app3, Fn.mul]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; ring
  · rw [cq_succ, sy_at, ih n (lt_succ_self n)]; ring
/-- The number of symbols of the term of u. -/
noncomputable def si (u : 𝔐.N) : 𝔐.N := sy (QQ 0 u)
theorem fn_si : Fn fun v : Fin 1 → 𝔐.N => si (v 0) := by unfold si; rdd [fn_sy.app1, fn_QQ.app2]
/-- **The symbols of X.** -/
theorem si_adds : Adds (𝔐 := 𝔐) si 16 := ⟨fn_si, fun a P Q _ => by
  rw [si, si, Feq.X, sy_gE, sy_at, zz, sy_cq, sy_cq, sy_QSn, sy_up, sy_up, sy_QQ0]
  exact le_wit (4 * P + 12 * Q) (by ring)⟩

/-! ### The bound against the clock -/

theorem pw_mulb (a b t : 𝔐.N) : pw (a * b) t = pw a t * pw b t := by
  refine strong1 (R := fun t => pw (a * b) t = pw a t * pw b t) (by rdd [fn_pw.app2, Fn.mul]) (fun t ih => ?_) t
  rcases zero_or_succ t with rfl | ⟨t, rfl⟩
  · rw [pw_zero, pw_zero, pw_zero]; ring
  · rw [pw_succ, pw_succ, pw_succ, ih t (lt_succ_self t)]; ring
/-- (k + 1)(i + 1) ≤ (2(k + 1))^(i+1). -/
theorem lin_pw (k i : 𝔐.N) : (k + 1) * (i + 1) ≤ pw ((k + 1) * (1 + 1)) (i + 1) := by
  rw [pw_mulb]
  refine mul_le _ _ _ _ ?_ (le_self_add.trans (lt_pw le_rfl (i + 1)))
  conv_lhs => rw [← pw_one (k + 1)]
  exact pw_le le_add_self le_add_self
/-- **G(k + i) ≤ 2^(k'^(i+1)).** -/
theorem G_hh (k : 𝔐.N) : ∃ k' : 𝔐.N, ∀ i, G (k + i) ≤ Fnl.hh k' i := by
  refine ⟨4 * ((k + 1) * (1 + 1) * ((k + 1) * (1 + 1))), fun i => ?_⟩
  refine pw_le two_le ?_
  have a : k + i ≤ pw ((k + 1) * (1 + 1)) (i + 1) := (le_wit (k * i + 1) (by ring) : k + i ≤ (k + 1) * (i + 1)).trans (lin_pw k i)
  rw [pw_mulb, pw_mulb _ _ (i + 1)]
  refine mul_le _ _ _ _ ?_ (mul_le _ _ _ _ a a)
  conv_lhs => rw [← pw_one (4 : 𝔐.N)]
  exact pw_le (le_wit 3 (by ring)) le_add_self
end LogicUnity.CrossRepo.WeakBase.Feq
