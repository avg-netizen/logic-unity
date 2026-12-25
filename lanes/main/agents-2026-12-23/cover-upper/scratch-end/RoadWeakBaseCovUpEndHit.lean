-- Checked once with Lean (exit 0, standard axioms, 2026-12-24 21:10); not in the library: no official build yet.
import RoadWeakBaseCovUpEndCn
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxKeep

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: the replaced box, and the name N

For Lemma 6 of `cover-order/PROOF.md`, section 4, in kind 2, for the names of `RoadWeakBaseCovUpBoxDef`. In every model of RCA₀.
* **`hit_ex`**: for t in S(W) there is a tail R₁ of W whose first box b contains t, so that W/t is W with R₁ replaced by N₁ (the new boxes, then the rest of R₁): sums, numbers of boxes, the free box k, and members are compared from R₁ and N₁ to W and W/t.
* **`nN_good`**: the name N is good, of the kind 1, and V(N) < V(W), if W/x and W/tail are good with values below V(W).
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b b' c d l p q r s t u w x y z j L R R₁ W W' : 𝔐.N} (S : LS 𝔐)
open RCA0 Ktc Kcn Ksw WoK
open Wob (Mb sig_mb mb_nil mb_ne mb_cons mb_le at' cT_at cT_lt Bd bd_nil bd_ins sig_bd ins_ne ins_nil ins_cmp ins_lt lt_ins sig_exO sig_allO sig_out)
open Cue (mem_lt less)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The replaced box -/

/-- How W' comes from W, if the tail R₁ of W is replaced by N₁. -/
def Rp (u B R R' R₁ N₁ : 𝔐.N) : Prop :=
  (∀ k, k < 4 → (A k N₁ = A k R₁ → A k R' = A k R) ∧ (cC (A k N₁) (A k R₁) = .lt → cC (A k R') (A k R) = .lt) ∧ (Bd (A k R) u → Bd (A k N₁) u → Bd (A k R') u) ∧ (Bd (A k R) u → Bd (A k R₁) u)) ∧
  ((He S N₁ → He S R → He S R') ∧ (He S R → He S R₁)) ∧ (nk N₁ + nk R = nk R₁ + nk R' ∧ ng N₁ + ng R = ng R₁ + ng R' ∧ nh N₁ + nh R = nh R₁ + nh R') ∧
  ((Fk (hd R₁) → nk R = 1 → kL R' = kL N₁) ∧ (¬ Fk (hd R₁) → kL N₁ = kL (tl R₁) → kL R' = kL R)) ∧ ∀ x, x < B → (Mb x R → ¬ x = hd R₁ → Mb x R') ∧ (Mb x N₁ → Mb x R')
theorem sig_rp {n : ℕ} {u B f g h i : (Fin n → 𝔐.N) → 𝔐.N} (hu : Fn u) (hB : Fn B) (hf : Fn f) (hg : Fn g) (hh : Fn h) (hi : Fn i) : Sig0 𝔐 fun v => Rp S (u v) (B v) (f v) (g v) (h v) (i v) := by
  have a (k : ℕ) {f : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => A k (f v) := (fn_A k).app1 hf
  have e {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) : Sig0 𝔐 fun v => F (i v) + F (f v) = F (h v) + F (g v) := Fn.eqF (.add (hF.app1 hi) (hF.app1 hf)) (.add (hF.app1 hh) (hF.app1 hg))
  have k1 : Sig0 𝔐 fun v => Fk (hd (h v)) := sig_fk.ap1 (Fn.hd hh)
  unfold Rp
  refine .and (sig_allO (fun k => (.and (.imp (Fn.eqF (a k hi) (a k hh)) (Fn.eqF (a k hg) (a k hf))) (.and (.imp ((ofn_cC.app2 (a k hi) (a k hh)).sig .lt) ((ofn_cC.app2 (a k hg) (a k hf)).sig .lt))
    (.and (.imp (sig_bd.ap2 (a k hf) hu) (.imp (sig_bd.ap2 (a k hi) hu) (sig_bd.ap2 (a k hg) hu))) (.imp (sig_bd.ap2 (a k hf) hu) (sig_bd.ap2 (a k hh) hu)))))) 4) (.and (.and (.imp ((sig_he S).ap1 hi) (.imp ((sig_he S).ap1 hf) ((sig_he S).ap1 hg))) (.imp ((sig_he S).ap1 hf) ((sig_he S).ap1 hh))) (.and (.and (e fn_nk) (.and (e fn_ng) (e fn_nh)))
      (.and (.and (.imp k1 (.imp (Fn.eqF (fn_nk.app1 hf) (.const _)) (Fn.eqF (fn_kL.app1 hg) (fn_kL.app1 hi)))) (.imp k1.not (.imp (Fn.eqF (fn_kL.app1 hi) (fn_kL.app1 (Fn.tl hh))) (Fn.eqF (fn_kL.app1 hg) (fn_kL.app1 hf))))) ?_)))
  have s {f : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun w : Fin (n+1) → 𝔐.N => f (fun i => w i.succ) := hf.comp fun i => .var i.succ
  exact Fn.allF hB (.and (.imp (sig_mb.ap2 (.var 0) (s hf)) (.imp (Fn.eqF (.var 0) (Fn.hd (s hh))).not (sig_mb.ap2 (.var 0) (s hg)))) (.imp (sig_mb.ap2 (.var 0) (s hi)) (sig_mb.ap2 (.var 0) (s hg))))
theorem kL_ne (h : R ≠ 0) : (Fk (hd R) → kL R = t2 (hd R) + 1) ∧ (¬ Fk (hd R) → kL R = kL (tl R)) := by
  classical
  have e : kL R = _ := kL_ex.choose_spec.2 R
  rw [if_neg h] at e
  exact ⟨fun k => e.trans (if_pos k), fun k => e.trans (if_neg k)⟩
theorem cnt_step {P : 𝔐.N → Prop} {F : 𝔐.N → 𝔐.N} (e : ∀ R, R ≠ 0 → (P (hd R) → F R = F (tl R) + 1) ∧ (¬ P (hd R) → F R = F (tl R))) (R0 : R ≠ 0) {n m Z : 𝔐.N} (h : n + F (tl R) = m + F Z) : n + F R = m + F (cons (hd R) Z) := by
  have c := e (cons (hd R) Z) (cons_ne _ _)
  rw [hd_cons, tl_cons] at c
  by_cases p : P (hd R)
  · rw [(e R R0).1 p, c.1 p, ← add_assoc, ← add_assoc, h]
  · rw [(e R R0).2 p, c.2 p, h]
/-- **The replaced box.** -/
theorem hit_ex {F : 𝔐.N → 𝔐.N} (T : Tail S F t W) (u B : 𝔐.N) (h : F W ≠ 0) : ∃ R₁, R₁ < W + 1 ∧ R₁ ≠ 0 ∧ ht S (Q S) t W (hd R₁) ∧ Mb (hd R₁) W ∧ Rp S u B W (pd (F W)) R₁ (nx S (Q S) t W (hd R₁) (tl R₁)) := by
  have key : ∀ R, R ≤ W → F R ≠ 0 → ∃ R₁, R₁ < R + 1 ∧ (R₁ ≤ W ∧ R₁ ≠ 0 ∧ ht S (Q S) t W (hd R₁) ∧ Mb (hd R₁) R ∧ Rp S u B R (pd (F R)) R₁ (pd (F R₁))) := by
    intro R
    have fv {n : ℕ} (i : Fin n) : Fn fun v : Fin n → 𝔐.N => pd (F (v i)) := Fn.pd (T.fn.app1 (.var i))
    refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ R₁, R₁ < R + 1 ∧ (R₁ ≤ W ∧ R₁ ≠ 0 ∧ ht S (Q S) t W (hd R₁) ∧ Mb (hd R₁) R ∧ Rp S u B R (pd (F R)) R₁ (pd (F R₁))))
      (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (Fn.exF (.add (.var 0) (.const _)) (R := fun v R₁ => R₁ ≤ W ∧ R₁ ≠ 0 ∧ ht S (Q S) t W (hd R₁) ∧ Mb (hd R₁) (v 0) ∧ Rp S u B (v 0) (pd (F (v 0))) R₁ (pd (F R₁)))
        (.and (Fn.leF (.var 0) (.const _)) (.and (Fn.eqF (.var 0) (.const _)).not (.and ((sig_ht T).ap3 (.const _) (.const _) (Fn.hd (.var 0))) (.and (sig_mb.ap2 (Fn.hd (.var 0)) (.var 1)) (sig_rp S (.const _) (.const _) (.var 1) (fv 1) (.var 0) (fv 0))))))))) (fun R ih l h => ?_) R
    by_cases R0 : R = 0
    · rw [R0, T.nil] at h; exact absurd rfl h
    by_cases g : ht S (Q S) t W (hd R)
    · refine ⟨R, lt_succ_self R, l, R0, g, (mb_ne R0).mpr (.inl rfl), fun k k4 => ⟨id, id, fun _ => id, id⟩, ⟨fun a _ => a, id⟩, ⟨add_comm _ _, add_comm _ _, add_comm _ _⟩, ⟨fun _ _ => rfl, fun f e => e.trans ((kL_ne R0).2 f).symm⟩, fun x _ => ⟨fun m e => ?_, id⟩⟩
      rw [T.hit R l R0 g, pd_succ]
      exact (mb_nx S t W _ _ x).mpr (.inr (((mb_ne R0).mp m).resolve_left e))
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      obtain ⟨R₁, l1, l1', h0, h1, h2, i1, ⟨i2, i2'⟩, ⟨i3, i4, i5⟩, ⟨i6, i7⟩, i8⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) a
      refine ⟨R₁, l1.trans_le (add_le_add_left (tl_le R) 1), l1', h0, h1, (mb_ne R0).mpr (.inr h2), ?_⟩
      rw [e, pd_succ]
      have kc := kL_ne (R := cons (hd R) (pd (F (tl R)))) (cons_ne _ _)
      rw [hd_cons, tl_cons] at kc
      refine ⟨fun k k4 => ?_, ⟨fun p q => (he_cons S).mpr ⟨((he_ne S R0).mp q).1, i2 p ((he_ne S R0).mp q).2⟩, fun q => i2' ((he_ne S R0).mp q).2⟩, ⟨cnt_step nk_ne R0 i3, cnt_step ng_ne R0 i4, cnt_step (P := fun b : 𝔐.N => fb b = 2) nh_ne R0 i5⟩, ⟨fun f o => ?_, fun f o => ?_⟩, fun x lx => ⟨fun m k => ?_, fun m => mb_cons.mpr (.inr ((i8 x lx).2 m))⟩⟩
      · obtain ⟨j1, j2, j3, j4⟩ := i1 k k4
        rw [A_cons k4, A_ne R0 k4]; split_ifs
        · exact ⟨fun p => by rw [j1 p], fun p => by rw [ins_cmp]; exact j2 p, fun p q => bd_ins.mpr ⟨(bd_ins.mp p).1, j3 (bd_ins.mp p).2 q⟩, fun p => j4 (bd_ins.mp p).2⟩
        · exact ⟨j1, j2, j3, j4⟩
      · by_cases p : Fk (hd R)
        · rw [(nk_ne R R0).1 p] at o
          have h0 : nk (tl R) = 0 := by have := congrArg pd o; rwa [pd_succ, pd_one] at this
          exact absurd h2 ((cnt_one fn_nk nk_ne f f (tl R)).1 h0)
        · rw [(nk_ne R R0).2 p] at o
          rw [kc.2 p]; exact i6 f o
      · by_cases p : Fk (hd R)
        · rw [kc.1 p, (kL_ne R0).1 p]
        · rw [kc.2 p, (kL_ne R0).2 p]; exact i7 f o
      · rcases (mb_ne R0).mp m with q | q
        · exact mb_cons.mpr (.inl q)
        · exact mb_cons.mpr (.inr ((i8 x lx).1 q k))
  obtain ⟨R₁, l, l', r0, g, m, p⟩ := key W le_rfl h
  refine ⟨R₁, l, r0, g, m, ?_⟩
  rwa [T.hit R₁ l' r0 g, pd_succ] at p
/-- New boxes that are not counted do not change a number. -/
theorem cnt_new {P : 𝔐.N → Prop} {F : 𝔐.N → 𝔐.N} (e : ∀ R, R ≠ 0 → (P (hd R) → F R = F (tl R) + 1) ∧ (¬ P (hd R) → F R = F (tl R))) {B : List 𝔐.N} (h : ∀ x ∈ B, ¬ P x) (r : 𝔐.N) : F (B.foldr cons r) = F r := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have := (e (cons b (B.foldr cons r)) (cons_ne _ _)).2 (by rw [hd_cons]; exact h b (by simp))
    rw [tl_cons] at this
    rw [List.foldr_cons, this]; exact ih fun x hx => h x (by simp [hx])
theorem kL_new {B : List 𝔐.N} (h : ∀ x ∈ B, ¬ Fk x) (r : 𝔐.N) : kL (B.foldr cons r) = kL r := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have := (kL_ne (R := cons b (B.foldr cons r)) (cons_ne _ _)).2 (by rw [hd_cons]; exact h b (by simp))
    rw [tl_cons] at this
    rw [List.foldr_cons, this]; exact ih fun x hx => h x (by simp [hx])
/-- Without a box with two free places, A₂ is empty. -/
theorem A2_none (W : 𝔐.N) : nh W = 0 → A 2 W = 0 := by
  refine strong1 (R := fun W => nh W = 0 → A 2 W = 0) (.imp (Fn.eqF fn_nh (.const _)) (Fn.eqF (fn_A 2) (.const _))) (fun W ih h => ?_) W
  by_cases W0 : W = 0
  · rw [W0]; exact A_nil.2.2.1
  by_cases p : fb (hd W) = 2
  · rw [(nh_ne W W0).1 p] at h; exact absurd h (succ_ne_zero _)
  · rw [(nh_ne W W0).2 p] at h; rw [A_ne W0 (by omega), if_neg p]; exact ih _ (tl_lt W0) h

/-- The sums of R₁ with new boxes in the place of its first box. -/
theorem nx_sum {B : List 𝔐.N} (r0 : R ≠ 0) (h : ∀ x ∈ B, New S (V W) (hd R) x) : (∀ k, k < 4 → fb (hd R) < k → A k (B.foldr cons (tl R)) = A k R) ∧
    cC (A (fb (hd R)) (B.foldr cons (tl R))) (A (fb (hd R)) R) = .lt ∧ ∀ k, k < 4 → Bd (A k (tl R)) (V W) → Bd (A k (B.foldr cons (tl R))) (V W) := by
  refine ⟨fun k k4 kl => ?_, ?_, fun k k4 b0 => ?_⟩
  · obtain ⟨X, e, hX⟩ := A_new B (tl R) k4
    have : X = [] := by
      rcases X with _ | ⟨x, X⟩
      · rfl
      · obtain ⟨b', m, f, -⟩ := hX x (by simp); have := (h b' m).1; omega
    rw [e, this, A_ne r0 k4, if_neg (by omega)]; rfl
  · obtain ⟨X, e, hX⟩ := A_new B (tl R) (fb_lt (hd R))
    rw [e, A_ne r0 (fb_lt _), if_pos rfl]
    refine Wob.insL_lt X _ _ fun x hx => ?_
    obtain ⟨b', m, f, rfl⟩ := hX x hx
    exact cT_lt.mpr ((h b' m).1.resolve_right (by omega)).2
  · obtain ⟨X, e, hX⟩ := A_new B (tl R) k4
    rw [e]
    refine Wob.bd_insL X (fun x hx => ?_) b0
    obtain ⟨b', m, -, rfl⟩ := hX x hx
    exact cT_lt.mpr (bd_V.mpr (h b' m).2.1)

/-! ### The name N -/

theorem fb_node (h : j ≠ 1) (x y z : 𝔐.N) : fb (node j x y z) = (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) + (if z = 0 then 1 else 0) := by
  classical
  rw [fb_ne (by rwa [lb_node]), Wob.fr, t1_node, t2_node, t3_node]
open Classical in
theorem fb_kb (p L d : 𝔐.N) : fb (kb p L d) = if p = 0 then 1 else 0 := by rw [fb_k (lb_kb p L d), kb, t1_node]
theorem bd_kb (h : p ≠ 0 → cE (V (pd p)) u = .lt) (k : cE (v L) u = .lt) (m : cE (nu d) u = .lt) : Bd (mS V (kb p L d)) u := by
  rw [mS_k (lb_kb p L d), ad_bd, kb, t1_node, t2_node, t3_node]
  exact ⟨h, bd_ins.mpr ⟨cT_lt.mpr k, bd_ins.mpr ⟨cT_lt.mpr m, bd_nil _⟩⟩⟩
theorem bd_node (h : j ≠ 1) (h1 : x ≠ 0 → cE (V (pd x)) u = .lt) (h2 : y ≠ 0 → cE (V (pd y)) u = .lt) (h3 : z ≠ 0 → cE (V (pd z)) u = .lt) : Bd (mS V (node j x y z)) u := by
  rw [mS_ne (by rwa [lb_node]), t1_node, t2_node, t3_node, ad_bd, ad_bd, ad_bd]
  exact ⟨h1, h2, h3, bd_nil _⟩
/-- One more box with a member below V(W). -/
theorem bd_put {k : ℕ} (k4 : k < 4) (h : fb b = k → Bd (mS V b) (V W)) (g : Bd (A k r) (V W)) : Bd (A k (cons b r)) (V W) := by
  rw [A_cons k4]; split_ifs with f
  · exact bd_ins.mpr ⟨cT_lt.mpr (bd_V.mpr (h f)), g⟩
  · exact g
theorem pn_en : Pn S (en : 𝔐.N) := by rw [en]; exact (pn_succ S).mpr (nm_nn S)
theorem hb_kb (h : Pn S p) (k : S.ok L) (d : 𝔐.N) : Hb S (kb p L d) := by
  have := lb_kb p L d
  refine ⟨by rwa [kb, t1_node], fun h => absurd this h, fun h => absurd this h, fun _ => by rwa [kb, t2_node]⟩
theorem hb_node (h : j ≠ 1) (h1 : Pn S x) (h2 : Pn S y) (h3 : Pn S z) : Hb S (node j x y z) := by
  refine ⟨by rwa [t1_node], fun _ => by rwa [t2_node], fun _ => by rwa [t3_node], fun k => absurd ?_ h⟩
  rwa [lb_node] at k
set_option maxHeartbeats 1000000 in
/-- **N is good, and V(N) < V(W)**, for W of kind 2; c = (p + 1, p' + 1, d). -/
theorem nN_good {p p' d : 𝔐.N} (n : Nm S W) (a3 : A 3 W ≠ 0) (a2 : A 2 W ≠ 0) (hp : Nm S p ∧ cE (V p) (V W) = .lt) (hp' : Nm S p' ∧ cE (V p') (V W) = .lt) :
    Nm S (nN (pair (p + 1) (pair (p' + 1) d)) W) ∧ cE (V (nN (pair (p + 1) (pair (p' + 1) d)) W)) (V W) = .lt := by
  classical
  have pos := V_pos a3
  obtain ⟨⟨-, -, -, mh, -⟩, h2, -⟩ := (n.2 a3).2 a2
  have z1 : (0 : 𝔐.N) ≠ 1 := Ktc.zero_lt_one'.ne
  generalize hc : pair (p + 1) (pair (p' + 1) d) = c
  have f1 : fst c = p + 1 := by rw [← hc, fst_pair]
  have f2 : fst (snd c) = p' + 1 := by rw [← hc, snd_pair, fst_pair]
  have nf : Fn fun v : Fin 1 → 𝔐.N => nN c (v 0) := fn_nN.app2 (.const _) (.var 0)
  have nA (k : ℕ) : Fn fun v : Fin 1 → 𝔐.N => A k (nN c (v 0)) := (fn_A k).app1 nf
  have hn : (en : 𝔐.N) ≠ 0 → cE (V (pd en)) (V W) = .lt := fun _ => by rw [en, pd_succ]; exact Vn_low pos (V_ne W)
  -- the two boxes in the place of h[∗,∗], and the two in the place of k[∗; L, ∞]
  have b1 : fb (node 0 (p + 1) 0 en) = 1 := by rw [fb_node z1]; simp [en_ne, one_ne]
  have b2 : fb (node 0 0 (p' + 1) en) = 1 := by rw [fb_node z1]; simp [en_ne, one_ne]
  have b3 (L e : 𝔐.N) : fb (kb 0 L e) = 1 := by rw [fb_kb, if_pos rfl]
  have b4 (L e : 𝔐.N) : fb (kb (p + 1) L e) = 0 := by rw [fb_kb, if_neg (succ_ne_zero _)]
  have m1 : Bd (mS V (node 0 (p + 1) 0 en)) (V W) := bd_node z1 (fun _ => by rw [pd_succ]; exact hp.2) (fun h => absurd rfl h) hn
  have m2 : Bd (mS V (node 0 0 (p' + 1) en)) (V W) := bd_node z1 (fun h => absurd rfl h) (fun _ => by rw [pd_succ]; exact hp'.2) hn
  have m3 {L : 𝔐.N} (h : S.ok L) (e : 𝔐.N) : Bd (mS V (kb 0 L e)) (V W) := bd_kb (fun h => absurd rfl h) (v_low2 S pos h) (nu_low pos (V_ne W) _)
  have m4 (e : 𝔐.N) : Bd (mS V (kb (p + 1) 0 e)) (V W) := bd_kb (fun _ => by rw [pd_succ]; exact hp.2) (v_low2 S pos S.ok_zero) (nu_low pos (V_ne W) _)
  have key : ∀ R, (∀ x, x < R + 1 → Mb x R → fb x = 2 → x = bh) → He S R → Bd (A 0 R) (V W) → Bd (A 1 R) (V W) →
      A 3 (nN c R) = A 3 R ∧ A 2 (nN c R) = 0 ∧ He S (nN c R) ∧ Bd (A 0 (nN c R)) (V W) ∧ Bd (A 1 (nN c R)) (V W) := by
    intro R
    refine strong1 (R := fun R => (∀ x, x < R + 1 → Mb x R → fb x = 2 → x = bh) → He S R → Bd (A 0 R) (V W) → Bd (A 1 R) (V W) →
      A 3 (nN c R) = A 3 R ∧ A 2 (nN c R) = 0 ∧ He S (nN c R) ∧ Bd (A 0 (nN c R)) (V W) ∧ Bd (A 1 (nN c R)) (V W))
      (.imp (Fn.allF (.add (.var 0) (.const _)) (R := fun v x => Mb x (v 0) → fb x = 2 → x = bh) (.imp (sig_mb.ap2 (.var 0) (.var 1)) (.imp (sig_fb' (.var 0)) (Fn.eqF (.var 0) (.const _)))))
        (.imp (sig_he S) (.imp (sig_bd.ap2 (fn_A 0) (.const _)) (.imp (sig_bd.ap2 (fn_A 1) (.const _)) (.and (Fn.eqF (nA 3) (fn_A 3)) (.and (Fn.eqF (nA 2) (.const _)) (.and ((sig_he S).ap1 nf) (.and (sig_bd.ap2 (nA 0) (.const _)) (sig_bd.ap2 (nA 1) (.const _)))))))))) (fun R ih g he bd0 bd1 => ?_) R
    by_cases R0 : R = 0
    · rw [R0, nN_nil]; exact ⟨rfl, A_nil.2.2.1, he_nil S, by rw [R0] at bd0; exact bd0, by rw [R0] at bd1; exact bd1⟩
    have e : nN c R = nS1 c (hd R) (nN c (tl R)) := ((nN_ex.choose_spec.2 c R).resolve_left fun h => R0 h.1).2
    obtain ⟨hb, he'⟩ := (he_ne S R0).mp he
    have dn {k : ℕ} (k4 : k < 4) (h : Bd (A k R) (V W)) : Bd (A k (tl R)) (V W) ∧ (fb (hd R) = k → Bd (mS V (hd R)) (V W)) := by
      rw [A_ne R0 k4] at h; split_ifs at h with f
      · exact ⟨(bd_ins.mp h).2, fun _ => bd_V.mp (cT_lt.mp (bd_ins.mp h).1)⟩
      · exact ⟨h, fun k => absurd k f⟩
    obtain ⟨i3, i2, ih', i0, i1⟩ := ih _ (tl_lt R0) (fun x _ m => g x ((lt_succ_le _ _).mpr ((mb_le m).trans (tl_le R))) ((mb_ne R0).mpr (.inr m))) he' (dn (by omega) bd0).1 (dn (by omega) bd1).1
    rw [e, nS1, f1, f2]
    split_ifs with c1 c2
    · rw [A_ne R0 (by omega), c1, fb_bh, if_neg (by omega)]
      refine ⟨by rw [A_cons (by omega), b1, if_neg (by omega), A_cons (by omega), b2, if_neg (by omega), i3], by rw [A_cons (by omega), b1, if_neg (by omega), A_cons (by omega), b2, if_neg (by omega), i2],
        (he_cons S).mpr ⟨hb_node S z1 ((pn_succ S).mpr hp.1) (pn_zero S) (pn_en S), (he_cons S).mpr ⟨hb_node S z1 (pn_zero S) ((pn_succ S).mpr hp'.1) (pn_en S), ih'⟩⟩,
        bd_put (by omega) (fun _ => m1) (bd_put (by omega) (fun _ => m2) i0), bd_put (by omega) (fun _ => m1) (bd_put (by omega) (fun _ => m2) i1)⟩
    · have f : fb (hd R) = 1 := by rw [fb_k c2.1, if_pos c2.2]
      have ok := hb.2.2.2 c2.1
      rw [A_ne R0 (by omega), f, if_neg (by omega)]
      refine ⟨by rw [A_cons (by omega), b3, if_neg (by omega), A_cons (by omega), b4, if_neg (by omega), i3], by rw [A_cons (by omega), b3, if_neg (by omega), A_cons (by omega), b4, if_neg (by omega), i2],
        (he_cons S).mpr ⟨hb_kb S (pn_zero S) ok _, (he_cons S).mpr ⟨hb_kb S ((pn_succ S).mpr hp.1) S.ok_zero _, ih'⟩⟩,
        bd_put (by omega) (fun _ => m3 ok _) (bd_put (by omega) (fun _ => m4 _) i0), bd_put (by omega) (fun _ => m3 ok _) (bd_put (by omega) (fun _ => m4 _) i1)⟩
    · refine ⟨by rw [A_cons (by omega), A_ne R0 (by omega), i3], ?_, (he_cons S).mpr ⟨hb, ih'⟩, bd_put (by omega) (dn (by omega) bd0).2 i0, bd_put (by omega) (dn (by omega) bd1).2 i1⟩
      rw [A_cons (by omega), if_neg fun f => c1 (g _ ((lt_succ_le _ _).mpr (hd_le R)) ((mb_ne R0).mpr (.inl rfl)) f), i2]
  obtain ⟨i3, i2, ih, i0, i1⟩ := key W (fun x _ m f => (cnt_one (P := fun b : 𝔐.N => fb b = 2) fn_nh nh_ne (a := x) (b := bh) f fb_bh W).2 h2 m mh) n.1 (bd_A S n (by omega)) (bd_A S n (by omega))
  refine ⟨⟨ih, fun _ => ⟨i3.trans (n.2 a3).1, fun h => absurd i2 h⟩⟩, ?_⟩
  rw [VF1 (by rw [i3]; exact a3) i2]
  exact less (V_ne W) (by rw [VF2 a3 a2, hd_mv]; exact lt_succ_self _) (cE_seed (V_ne W)) (bd_V.mpr i1) i0

end LogicUnity.CrossRepo.WeakBase.Cup.Box
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.hit_ex
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.nN_good
