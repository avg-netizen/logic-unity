import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSize

/-!
# WEAK BASE, the finite forms for terms and for canonical codes, part 4: the size of the values of names, and the equivalence in every model of RCA₀

* `nw W`: the weight of a name. **`nw_quo`**: nw(W/t) ≤ 2^(4·sy t) · nw W. **`si_V`**: the term of the value V(W) has at most nw W symbols.
* `Fnd`: for each k there is n such that no sequence of n canonical codes descends in which the code number i has at most k + i rows.
* **`fnd_of_ftm`**, **`ftm_of_fnd`**: `Fnd` ⟺ `Fin3 Tgf`, the finite form for the terms over c, g, f with at most k + i symbols. **`fnd_of_flm`**: the finite form of covering with at most k + i rows implies `Fnd`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase RCA0 Wob WoK Ftm Ktc Kcn
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_mul pw_le pw_base one_le_pw lt_pw pw_succ pw_zero pw_one lw fn_lw)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b c d e i j k m n p q r s t u w x y z M W R : 𝔐.N}

set_option autoImplicit false

/-! ### The weight of a name -/

open Classical in
theorem nw_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 then 18 else
    14 + (if t1 (hd W) = 0 then 0 else F (pd (t1 (hd W)))) + (if t2 (hd W) = 0 then 0 else F (pd (t2 (hd W)))) + (if t3 (hd W) = 0 then 0 else F (pd (t3 (hd W)))) + F (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 18 else
    14 + (if t1 (hd W) = 0 then 0 else ent s (pd (t1 (hd W)))) + (if t2 (hd W) = 0 then 0 else ent s (pd (t2 (hd W)))) + (if t3 (hd W) = 0 then 0 else ent s (pd (t3 (hd W)))) + ent s (tl W)) (by tdd)
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  by_cases W0 : W = 0
  · rw [if_pos W0, if_pos W0]
  rw [if_neg W0, if_neg W0]
  have c {a : 𝔐.N} (l : a ≤ hd W) : (if a = 0 then 0 else ent s (pd a)) = if a = 0 then 0 else F (pd a) := by
    split_ifs with a0
    · rfl
    · rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  rw [c (t1_le _), c (t2_le _), c (t3_le _), val _ (tl_lt W0)]
/-- **The weight of a name.** -/
noncomputable def nw (W : 𝔐.N) : 𝔐.N := nw_ex.choose W
theorem fn_nw : Fn fun v : Fin 1 → 𝔐.N => nw (v 0) := nw_ex.choose_spec.1
open Classical in
/-- The weight of a place. -/
noncomputable def wp (a : 𝔐.N) : 𝔐.N := if a = 0 then 0 else nw (pd a)
@[simp] theorem wp_zero : wp (0 : 𝔐.N) = 0 := if_pos rfl
@[simp] theorem wp_succ (p : 𝔐.N) : wp (p + 1) = nw p := by rw [wp, if_neg (succ_ne_zero _), pd_succ]
theorem nw_zero : nw (0 : 𝔐.N) = 18 := by rw [nw, nw_ex.choose_spec.2, if_pos rfl]
theorem nw_ne (h : W ≠ 0) : nw W = 14 + wp (t1 (hd W)) + wp (t2 (hd W)) + wp (t3 (hd W)) + nw (tl W) := by rw [nw, nw_ex.choose_spec.2, if_neg h]; rfl
theorem nw_cons (b r : 𝔐.N) : nw (cons b r) = 14 + wp (t1 b) + wp (t2 b) + wp (t3 b) + nw r := by rw [nw_ne (cons_ne _ _), hd_cons, tl_cons]
theorem nw_put (v b r : 𝔐.N) : nw (put v b r) ≤ (if v = 1 then 0 else 14 + wp (t1 b) + wp (t2 b) + wp (t3 b)) + nw r := by
  unfold put; split_ifs
  · rw [_root_.zero_add]
  · rw [nw_cons]
theorem nw_pl (h : wp a ≤ nw W) : nw (pl W a) ≤ nw W := by
  by_cases a0 : a = 0
  · rw [a0, pl_zero]
  · rw [pl_ne a0]; rwa [wp, if_neg a0] at h

/-! ### The weight of a quotient -/

/-- 2^(4·sy t). -/
noncomputable def Ex (t : 𝔐.N) : 𝔐.N := pw (1 + 1) (4 * sy t)
theorem fn_Ex : Fn fun v : Fin 1 → 𝔐.N => Ex (v 0) := by unfold Ex; rdd [fn_pw.app2, Fn.mul, fn_sy.app1]
open Classical in
/-- The part of t in the factor: 0 for c. -/
noncomputable def ex' (t : 𝔐.N) : 𝔐.N := if t = cc then 0 else Ex t
theorem ex_sum (h : Tgf t) (tc : t ≠ cc) : 4 + ex' (t1 t) + ex' (t2 t) + ex' (t3 t) ≤ Ex t := by
  have s4 : pw (1 + 1 : 𝔐.N) 4 = 16 := by rw [show (4 : 𝔐.N) = 1 + 1 + 1 + 1 by ring, pw_succ, pw_succ, pw_succ, pw_one]; ring
  have le (x : 𝔐.N) : ex' x ≤ Ex x := by unfold ex'; split_ifs; exacts [_root_.zero_le, le_rfl]
  have one (x : 𝔐.N) : 1 ≤ Ex x := one_le_pw two_le _
  rcases tgf_iff.mp h with rfl | ⟨x, rfl, -⟩ | ⟨x, y, z, rfl, -⟩
  · exact absurd rfl tc
  · have e : Ex (gg x) = 16 * Ex x := by rw [Ex, sy_gg, show 4 * (1 + sy x) = 4 + 4 * sy x by ring, pw_add, s4]; rfl
    rw [e, gg, t1_node, t2_node, t3_node, show ex' (cc : 𝔐.N) = 0 from if_pos rfl]
    refine (add_le_add_right (le x) _).trans ?_
    obtain ⟨g, eg⟩ := (le_iff _ _).mp (one x)
    rw [eg]; exact le_wit (15*g + 11) (by ring)
  · have e : Ex (ff x y z) = 16 * Ex x * Ex y * Ex z := by rw [Ex, sy_ff, show 4 * (1 + sy x + sy y + sy z) = 4 + 4 * sy x + 4 * sy y + 4 * sy z by ring, pw_add, pw_add, pw_add, s4]; rfl
    rw [e, ff, t1_node, t2_node, t3_node]
    refine (add_le_add (add_le_add (add_le_add_right (le x) _) (le y)) (le z)).trans ?_
    obtain ⟨a, ea⟩ := (le_iff _ _).mp (one x); obtain ⟨b, eb⟩ := (le_iff _ _).mp (one y); obtain ⟨c, ec⟩ := (le_iff _ _).mp (one z)
    rw [ea, eb, ec]; exact le_wit (16*a*b*c + 16*a*b + 16*a*c + 15*a + 16*b*c + 15*b + 15*c + 9) (by ring)

/-- The weight along the tails of W. -/
theorem Tail.nw_le {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (t0 : t1 t ≠ 0 ∧ t2 t ≠ 0 ∧ t3 t ≠ 0)
    (H : ∀ x, x = t1 t ∨ x = t2 t ∨ x = t3 t → x ≠ cc → ∀ W', Q x W' ≠ 0 → nw (qq x W') ≤ Ex x * nw W')
    (l : R ≤ W) (h : F R ≠ 0) (n : nw R ≤ nw W) : nw (pd (F R)) ≤ nw R + (3 + ex' (t1 t) + ex' (t2 t) + ex' (t3 t)) * nw W := by
  revert l h n
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → nw R ≤ nw W → nw (pd (F R)) ≤ nw R + (3 + ex' (t1 t) + ex' (t2 t) + ex' (t3 t)) * nw W)
    (by simp only [ne_eq]; tdd [T.fn.app1, fn_nw.app1, Fn.mul]) (fun R ih l h n => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  have eR := nw_ne R0
  by_cases g : ht Q t W (hd R)
  · obtain ⟨-, g1, g2, g3⟩ := id g
    have l1 : wp (t1 (hd R)) ≤ nw W := le_trans (by rw [eR]; exact le_wit (14 + wp (t2 (hd R)) + wp (t3 (hd R)) + nw (tl R)) (by ring)) n
    have l2 : wp (t2 (hd R)) ≤ nw W := le_trans (by rw [eR]; exact le_wit (14 + wp (t1 (hd R)) + wp (t3 (hd R)) + nw (tl R)) (by ring)) n
    have l3 : wp (t3 (hd R)) ≤ nw W := le_trans (by rw [eR]; exact le_wit (14 + wp (t1 (hd R)) + wp (t2 (hd R)) + nw (tl R)) (by ring)) n
    -- one new place
    have P {x a : 𝔐.N} (hx : x = t1 t ∨ x = t2 t ∨ x = t3 t) (x0 : x ≠ 0) (m : Q x (pl W a) ≠ 0) (la : wp a ≤ nw W) (v : Q x (pl W a) ≠ 1) : wp (pd (Q x (pl W a))) ≤ ex' x * nw W := by
      have xc := (Q_one x0).not.mp v
      rw [pd_Q x0 xc m, wp_succ, ex', if_neg xc]
      exact (H x hx xc _ m).trans (mul_le _ _ _ _ le_rfl (nw_pl la))
    have B1 : (if Q (t1 t) (pl W (t1 (hd R))) = 1 then 0 else 14 + wp (t1 (u1 Q t W (hd R))) + wp (t2 (u1 Q t W (hd R))) + wp (t3 (u1 Q t W (hd R)))) ≤ nw W + ex' (t1 t) * nw W := by
      split_ifs with v
      · exact _root_.zero_le
      · simp only [u1, t1_node, t2_node, t3_node]
        refine (add_le_add_left (add_le_add_left (add_le_add_right (P (.inl rfl) t0.1 g1 l1 v) 14) _) _).trans ?_
        exact (le_wit (wp (t1 (hd R)) + nw (tl R)) (by rw [eR]; ring) : _ ≤ nw R + ex' (t1 t) * nw W).trans (add_le_add_left n _)
    have B2 : (if Q (t2 t) (pl W (t2 (hd R))) = 1 then 0 else 14 + wp (t1 (u2 Q t W (hd R))) + wp (t2 (u2 Q t W (hd R))) + wp (t3 (u2 Q t W (hd R)))) ≤ nw W + ex' (t2 t) * nw W := by
      split_ifs with v
      · exact _root_.zero_le
      · simp only [u2, t1_node, t2_node, t3_node]
        refine (add_le_add_left (add_le_add_right (P (.inr (.inl rfl)) t0.2.1 g2 l2 v) _) _).trans ?_
        exact (le_wit (wp (t2 (hd R)) + nw (tl R)) (by rw [eR]; ring) : _ ≤ nw R + ex' (t2 t) * nw W).trans (add_le_add_left n _)
    have B3 : (if Q (t3 t) (pl W (t3 (hd R))) = 1 then 0 else 14 + wp (t1 (u3 Q t W (hd R))) + wp (t2 (u3 Q t W (hd R))) + wp (t3 (u3 Q t W (hd R)))) ≤ nw W + ex' (t3 t) * nw W := by
      split_ifs with v
      · exact _root_.zero_le
      · simp only [u3, t1_node, t2_node, t3_node]
        refine (add_le_add_right (P (.inr (.inr rfl)) t0.2.2 g3 l3 v) _).trans ?_
        exact (le_wit (wp (t3 (hd R)) + nw (tl R)) (by rw [eR]; ring) : _ ≤ nw R + ex' (t3 t) * nw W).trans (add_le_add_left n _)
    rw [T.hit R l R0 g, pd_succ, nx]
    refine (nw_put _ _ _).trans ((add_le_add B1 ((nw_put _ _ _).trans (add_le_add B2 ((nw_put _ _ _).trans (add_le_add_left B3 _))))).trans ?_)
    rw [eR]
    exact le_wit (14 + wp (t1 (hd R)) + wp (t2 (hd R)) + wp (t3 (hd R))) (by ring)
  · obtain ⟨a, e⟩ := T.miss R l R0 g h
    have i := ih _ (tl_lt R0) ((tl_le R).trans l) a (le_trans (by rw [eR]; exact le_add_self) n)
    rw [e, pd_succ, nw_cons, eR]
    exact (add_le_add_right i _).trans (le_of_eq (by ring))
/-- **The weight of a quotient**: at most 2^(4·sy t) times the weight. -/
theorem nw_quo (h : Tgf t) (tc : t ≠ cc) (m : Q t W ≠ 0) : nw (qq t W) ≤ Ex t * nw W := by
  revert h tc m
  refine strong2 (R := fun t W => Tgf t → t ≠ cc → Q t W ≠ 0 → nw (qq t W) ≤ Ex t * nw W) (by unfold cc; tdd [sig_tgf.ap1, fn_Q.app2, fn_nw.app1, fn_qq.app2, fn_Ex.app1, Fn.mul]) (fun t ih W h tc m => ?_) t W
  obtain ⟨F, T⟩ := tail_ex (tgf_ne h) tc W
  have h' := h
  rcases tgf_cases h' with rfl | ⟨j, x, y, z, rfl, hx, hy, hz⟩
  · exact absurd rfl tc
  obtain ⟨m1, m2, m3⟩ := lt_node j x y z
  have b := Tail.nw_le T (by rw [t1_node, t2_node, t3_node]; exact ⟨tgf_ne hx, tgf_ne hy, tgf_ne hz⟩) (fun x' hx' => by
    rw [t1_node, t2_node, t3_node] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact fun c W' q => ih _ m1 W' hx c q
    · exact fun c W' q => ih _ m2 W' hy c q
    · exact fun c W' q => ih _ m3 W' hz c q) le_rfl (T.mem.mp m) le_rfl
  rw [T.quo]
  refine b.trans (le_trans (le_of_eq (by ring)) (mul_le _ _ _ _ (ex_sum h tc) (le_refl (nw W))))

/-! ### The value of a name -/

theorem si_lfe (h : x ≠ 0) (hx : HP 0 x) : sy (QQ 0 (lfe x)) = 1 + sy (QQ 0 x) := by
  have key : ∀ x i : 𝔐.N, (HP i x → sy (QQ (i + 1) (lfe x)) = sy (QQ i x)) ∧ (HS i x → sy (QS (i + 1) (lfs x)) = sy (QS i x)) := by
    refine strong2 (R := fun x i => (HP i x → sy (QQ (i + 1) (lfe x)) = sy (QQ i x)) ∧ (HS i x → sy (QS (i + 1) (lfs x)) = sy (QS i x)))
      (by rdd [sig_hp.ap2, sig_hs.ap2, fn_sy.app1, fn_QQ.app2, fn_QS.app2, fn_lfe.app1, fn_lfs.app1]) fun x ih i => ?_
    by_cases x0 : x = 0
    · subst x0; rw [lfe_zero, lfs_zero, sy_QQ0, sy_QQ0, sy_QSn, sy_QSn]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨-, h0, h1, h2, h3, -⟩ := (hp_iff.mp hx).resolve_left x0
      have e : mns (hd x + 1) (i + 1) = mns (hd x) i := RCA0.cancel (i + 1) _ _ (by rw [mns_add (add_le_add_left h0 1), _root_.add_right_comm, mns_add h0])
      rw [lfe_ne x0, sy_QQ (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv, (ih _ (t1_lt x0) _).1 h1, (ih _ (t2_lt x0) _).1 h2, (ih _ (t3_lt x0) _).2 h3, e, ← sy_QQ x0]
    · obtain ⟨o, h1, h2⟩ := (hs_iff.mp hx).resolve_left x0
      obtain ⟨-, o2, o3, o4⟩ := lfs_op x0
      rw [sy_QSc (lfs_eq.not.mpr x0), o2 o, o3, o4, (ih _ (ato_lt x0) _).1 h1, (ih _ (tl_lt x0) _).2 h2, ← sy_QSc x0]
  have a := (key x 0).1 hx
  rw [_root_.zero_add] at a
  obtain ⟨-, h0, h1, h2, h3, -⟩ := (hp_iff.mp hx).resolve_left h
  rw [← a, lfe_ne h, sy_QQ (mv_ne _ _ _ _), sy_QQ (mv_ne _ _ _ _) 1, hd_mv]
  have e : mns (hd x + 1) 0 = mns (hd x + 1) 1 + 1 := by
    refine RCA0.cancel 0 _ _ ?_
    rw [mns_add _root_.zero_le, _root_.zero_add, add_comm (mns _ _) 1, mns_add le_add_self]
  rw [e]; ring
theorem sy_ins (x s : 𝔐.N) : sy (QS 0 (Wob.ins (at' x) s)) = 2 + sy (QQ 0 x) + sy (QS 0 s) := by
  refine strong1 (R := fun s => sy (QS 0 (Wob.ins (at' x) s)) = 2 + sy (QQ 0 x) + sy (QS 0 s)) (by rdd [fn_sy.app1, fn_QQ.app2, fn_QS.app2, Wob.fn_ins.app2]) (fun s ih => ?_) s
  by_cases s0 : s = 0
  · rw [s0, ins_nil, sy_at]
  by_cases k : cT (at' x) (hd s) = .gt
  · rw [ins_gt s0 k, sy_at]
  · rw [ins_le s0 k, sy_QSc (cons_ne _ _), sy_QSc s0, tl_cons, ih _ (tl_lt s0), show ato (cons (hd s) (Wob.ins (at' x) (tl s))) = ato s by simp [ato, op], show xp (cons (hd s) (Wob.ins (at' x) (tl s))) = xp s by simp [xp]]
    ring
/-- **The term of the value of W has at most nw W symbols.** -/
theorem si_V (W : 𝔐.N) : si (V W) ≤ nw W := by
  have key : ∀ W : 𝔐.N, 10 + sy (QS 0 (A 0 W)) + sy (QS 0 (A 1 W)) + sy (QS 0 (A 2 W)) + sy (QS 0 (A 3 W)) ≤ nw W ∧ sy (QQ 0 (V W)) ≤ nw W := by
    refine strong1 (R := fun W => 10 + sy (QS 0 (A 0 W)) + sy (QS 0 (A 1 W)) + sy (QS 0 (A 2 W)) + sy (QS 0 (A 3 W)) ≤ nw W ∧ sy (QQ 0 (V W)) ≤ nw W)
      (by rdd [fn_sy.app1, fn_QQ.app2, fn_QS.app2, (fn_A _).app1, fn_V.app1, fn_nw.app1]) fun W ih => ?_
    have a : 10 + sy (QS 0 (A 0 W)) + sy (QS 0 (A 1 W)) + sy (QS 0 (A 2 W)) + sy (QS 0 (A 3 W)) ≤ nw W := by
      by_cases W0 : W = 0
      · subst W0
        obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
        rw [a0, a1, a2, a3, sy_at, sy_QSn, sy_QQ0, nw_zero]; exact le_of_eq (by ring)
      have i := (ih _ (tl_lt W0)).1
      -- the sum of a box
      have ads {a s : 𝔐.N} (l : a ≤ hd W) : sy (QS 0 (Wob.ad V a s)) ≤ 2 + wp a + sy (QS 0 s) := by
        by_cases a0 : a = 0
        · rw [a0, Wob.ad_zero]; exact le_add_self
        · rw [Wob.ad_ne a0, sy_ins, wp, if_neg a0]
          exact add_le_add_left (add_le_add_right (ih _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))).2 2) _
      have mb : sy (QQ 0 (mE (hd W))) ≤ 12 + wp (t1 (hd W)) + wp (t2 (hd W)) + wp (t3 (hd W)) := by
        rw [mE, sy_gE, mu]
        refine (add_le_add_right ((ads (t1_le _)).trans (add_le_add_right ((ads (t2_le _)).trans (add_le_add_right (ads (t3_le _)) _)) _)) 5).trans (le_of_eq ?_)
        rw [sy_QSn]; ring
      rw [nw_ne W0, A_ne W0 (by omega : 0 < 4), A_ne W0 (by omega : 1 < 4), A_ne W0 (by omega : 2 < 4), A_ne W0 (by omega : 3 < 4)]
      have f := fr_le (hd W)
      have E : 2 + sy (QQ 0 (mE (hd W))) + (10 + sy (QS 0 (A 0 (tl W))) + sy (QS 0 (A 1 (tl W))) + sy (QS 0 (A 2 (tl W))) + sy (QS 0 (A 3 (tl W)))) ≤ 14 + wp (t1 (hd W)) + wp (t2 (hd W)) + wp (t3 (hd W)) + nw (tl W) :=
        (add_le_add (add_le_add_right mb 2) i).trans (le_of_eq (by ring))
      have c : fr (hd W) = 0 ∨ fr (hd W) = 1 ∨ fr (hd W) = 2 ∨ fr (hd W) = 3 := by omega
      refine le_trans (le_of_eq ?_) E
      rcases c with c | c | c | c <;> simp only [c, reduceIte, sy_ins, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, _root_.one_ne_zero, _root_.zero_ne_one, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat] <;> ring
    refine ⟨a, le_trans ?_ a⟩
    have o (s : 𝔐.N) : 1 ≤ sy (QS 0 s) := by
      by_cases s0 : s = 0
      · rw [s0, sy_QSn]
      · rw [sy_QSc s0]; exact le_self_add.trans (le_self_add.trans le_self_add)
    have p := hp_V W
    rw [V_def]; split_ifs with c
    · rw [sy_QQ (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv, mns_self, sy_gE, sy_gE]
      refine le_trans (le_of_eq ?_) (add_le_add_right (o (A 3 W)) _); ring
    · rw [si_lfe (gE_ne _) (hp_gE rfl (p.1 0 (by omega))), sy_gE]
      exact le_wit (4 + sy (QS 0 (A 1 W)) + sy (QS 0 (A 2 W)) + sy (QS 0 (A 3 W))) (by ring)
  exact (key W).2
end LogicUnity.CrossRepo.WeakBase.Feq
