import LogicUnity.CrossRepo.RoadWeakBaseGamUpDn
import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxTop

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the quotient by c, and the replaced box

For Lemma 5 of `nt-order/PROOF.md`, section 4, for the names of `RoadWeakBaseGamUpBoxDef`. In every model of RCA₀. The second part is made from `RoadWeakBaseCovUpEndHit`.
* **`down_c`**: V(W/c) < V(W), and W/c, the empty name, is good.
* **`hit_ex`**: for t in S(W) there is a tail R₁ of W whose first box b contains t, so that W/t is W with R₁ replaced by N₁ (the new boxes, then the rest of R₁): sums, numbers of boxes, the free box k, and members are compared from R₁ and N₁ to W and W/t.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b b' c d l p q r s t u w x y z j L R R₁ W W' : 𝔐.N} [LS 𝔐]
open RCA0 Ktc Kcn Ksw WoK
open Wob (Mb sig_mb mb_nil mb_ne mb_cons mb_le at' cT_at cT_lt Bd bd_nil bd_ins sig_bd ins_ne ins_nil ins_cmp ins_lt lt_ins sig_exO sig_allO sig_out)
open Cue (mem_lt less)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The quotient by c -/

/-- A₀ is at least the seed, and larger if the box c is in W. -/
theorem A0_low (W : 𝔐.N) : cC (cons (at' 0) 0) (A 0 W) ≠ .gt ∧ (Mb nc W → cC (cons (at' 0) 0) (A 0 W) = .lt) := by
  have o (r : Ordering) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => cC (cons (at' 0) 0) (A 0 (v 0)) = r := (ofn_cC.app2 (.const _) (fn_A 0)).sig r
  refine strong1 (R := fun W => cC (cons (at' 0) 0) (A 0 W) ≠ .gt ∧ (Mb nc W → cC (cons (at' 0) 0) (A 0 W) = .lt)) (.and (o _).not (.imp (sig_mb.ap2 (.const _) (.var 0)) (o _))) (fun W ih => ?_) W
  by_cases W0 : W = 0
  · rw [W0, A_nil.1, cC_refl]; exact ⟨by simp, fun h => (mb_nil h).elim⟩
  obtain ⟨i1, i2⟩ := ih _ (tl_lt W0)
  by_cases f : fb (hd W) = 0
  · have : cC (cons (at' 0) 0) (A 0 W) = .lt := by
      rw [A_ne W0 (by omega), if_pos f]; exact (cC_T3 _ (A 0 (tl W)) _).2.2.1 i1 (lt_ins _ _)
    exact ⟨by rw [this]; simp, fun _ => this⟩
  · rw [A_ne W0 (by omega), if_neg f]
    exact ⟨i1, fun m => i2 (((mb_ne W0).mp m).resolve_left fun e => f (e ▸ fb_nc))⟩
/-- **Lemma 5 for the term c.** -/
theorem down_c (m : Mb nc W) : cE (V 0) (V W) = .lt ∧ Nm (0 : 𝔐.N) := by
  obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
  refine ⟨?_, nm_nil⟩
  have z {s : 𝔐.N} (h : s ≠ 0) : cC 0 s = .lt := cC_zero h
  by_cases b3 : A 3 W = 0
  · have e : V W = Cue.V0 (A 2 W) (A 1 W) (A 0 W) := VF0 b3
    have s0 : Bd (cons (at' 0) 0) (V W) := by rw [← ins_nil]; exact bd_ins.mpr ⟨cT_lt.mpr (cE_seed (V_ne W)), bd_nil _⟩
    rw [show V (0 : 𝔐.N) = Cue.V0 (A 2 0) (A 1 0) (A 0 0) from VF0 a3, a0, a1, a2]
    rw [e] at s0 ⊢
    by_cases b2 : A 2 W = 0
    · by_cases b1 : A 1 W = 0
      · exact Cue.V0_lt (.inr ⟨by rw [b2, cC_refl], .inr ⟨by rw [b1, cC_refl], (A0_low W).2 m⟩⟩)
      · exact Cue.V0_lt (.inr ⟨by rw [b2, cC_refl], .inl ⟨z b1, s0⟩⟩)
    · exact Cue.V0_lt (.inl ⟨z b2, bd_nil _, s0⟩)
  · exact V0_low (V_pos b3) (V_ne W)

/-! ### The replaced box -/

/-- How W' comes from W, if the tail R₁ of W is replaced by N₁. -/
def Rp (u B R R' R₁ N₁ : 𝔐.N) : Prop :=
  (∀ k, k < 4 → (A k N₁ = A k R₁ → A k R' = A k R) ∧ (cC (A k N₁) (A k R₁) = .lt → cC (A k R') (A k R) = .lt) ∧ (Bd (A k R) u → Bd (A k N₁) u → Bd (A k R') u) ∧ (Bd (A k R) u → Bd (A k R₁) u)) ∧
  ((He N₁ → He R → He R') ∧ (He R → He R₁)) ∧ (nk N₁ + nk R = nk R₁ + nk R' ∧ ng N₁ + ng R = ng R₁ + ng R' ∧ nh N₁ + nh R = nh R₁ + nh R') ∧
  ((Fk (hd R₁) → nk R = 1 → kL R' = kL N₁) ∧ (¬ Fk (hd R₁) → kL N₁ = kL (tl R₁) → kL R' = kL R)) ∧ ∀ x, x < B → (Mb x R → ¬ x = hd R₁ → Mb x R') ∧ (Mb x N₁ → Mb x R')
theorem sig_rp {n : ℕ} {u B f g h i : (Fin n → 𝔐.N) → 𝔐.N} (hu : Fn u) (hB : Fn B) (hf : Fn f) (hg : Fn g) (hh : Fn h) (hi : Fn i) : Sig0 𝔐 fun v => Rp (u v) (B v) (f v) (g v) (h v) (i v) := by
  have a (k : ℕ) {f : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => A k (f v) := (fn_A k).app1 hf
  have e {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) : Sig0 𝔐 fun v => F (i v) + F (f v) = F (h v) + F (g v) := Fn.eqF (.add (hF.app1 hi) (hF.app1 hf)) (.add (hF.app1 hh) (hF.app1 hg))
  have k1 : Sig0 𝔐 fun v => Fk (hd (h v)) := sig_fk.ap1 (Fn.hd hh)
  unfold Rp
  refine .and (sig_allO (fun k => (.and (.imp (Fn.eqF (a k hi) (a k hh)) (Fn.eqF (a k hg) (a k hf))) (.and (.imp ((ofn_cC.app2 (a k hi) (a k hh)).sig .lt) ((ofn_cC.app2 (a k hg) (a k hf)).sig .lt))
    (.and (.imp (sig_bd.ap2 (a k hf) hu) (.imp (sig_bd.ap2 (a k hi) hu) (sig_bd.ap2 (a k hg) hu))) (.imp (sig_bd.ap2 (a k hf) hu) (sig_bd.ap2 (a k hh) hu)))))) 4) (.and (.and (.imp (sig_he.ap1 hi) (.imp (sig_he.ap1 hf) (sig_he.ap1 hg))) (.imp (sig_he.ap1 hf) (sig_he.ap1 hh))) (.and (.and (e fn_nk) (.and (e fn_ng) (e fn_nh)))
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
theorem hit_ex {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (u B : 𝔐.N) (h : F W ≠ 0) : ∃ R₁, R₁ < W + 1 ∧ R₁ ≠ 0 ∧ ht Q t W (hd R₁) ∧ Mb (hd R₁) W ∧ Rp u B W (pd (F W)) R₁ (nx Q t W (hd R₁) (tl R₁)) := by
  have key : ∀ R, R ≤ W → F R ≠ 0 → ∃ R₁, R₁ < R + 1 ∧ (R₁ ≤ W ∧ R₁ ≠ 0 ∧ ht Q t W (hd R₁) ∧ Mb (hd R₁) R ∧ Rp u B R (pd (F R)) R₁ (pd (F R₁))) := by
    intro R
    have fv {n : ℕ} (i : Fin n) : Fn fun v : Fin n → 𝔐.N => pd (F (v i)) := Fn.pd (T.fn.app1 (.var i))
    refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → ∃ R₁, R₁ < R + 1 ∧ (R₁ ≤ W ∧ R₁ ≠ 0 ∧ ht Q t W (hd R₁) ∧ Mb (hd R₁) R ∧ Rp u B R (pd (F R)) R₁ (pd (F R₁))))
      (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (Fn.exF (.add (.var 0) (.const _)) (R := fun v R₁ => R₁ ≤ W ∧ R₁ ≠ 0 ∧ ht Q t W (hd R₁) ∧ Mb (hd R₁) (v 0) ∧ Rp u B (v 0) (pd (F (v 0))) R₁ (pd (F R₁)))
        (.and (Fn.leF (.var 0) (.const _)) (.and (Fn.eqF (.var 0) (.const _)).not (.and (sig_ht.ap3 (.const _) (.const _) (Fn.hd (.var 0))) (.and (sig_mb.ap2 (Fn.hd (.var 0)) (.var 1)) (sig_rp (.const _) (.const _) (.var 1) (fv 1) (.var 0) (fv 0))))))))) (fun R ih l h => ?_) R
    by_cases R0 : R = 0
    · rw [R0, T.nil] at h; exact absurd rfl h
    by_cases g : ht Q t W (hd R)
    · refine ⟨R, lt_succ_self R, l, R0, g, (mb_ne R0).mpr (.inl rfl), fun k k4 => ⟨id, id, fun _ => id, id⟩, ⟨fun a _ => a, id⟩, ⟨add_comm _ _, add_comm _ _, add_comm _ _⟩, ⟨fun _ _ => rfl, fun f e => e.trans ((kL_ne R0).2 f).symm⟩, fun x _ => ⟨fun m e => ?_, id⟩⟩
      rw [T.hit R l R0 g, pd_succ]
      exact (mb_nx t W _ _ x).mpr (.inr (((mb_ne R0).mp m).resolve_left e))
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      obtain ⟨R₁, l1, l1', h0, h1, h2, i1, ⟨i2, i2'⟩, ⟨i3, i4, i5⟩, ⟨i6, i7⟩, i8⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) a
      refine ⟨R₁, l1.trans_le (add_le_add_left (tl_le R) 1), l1', h0, h1, (mb_ne R0).mpr (.inr h2), ?_⟩
      rw [e, pd_succ]
      have kc := kL_ne (R := cons (hd R) (pd (F (tl R)))) (cons_ne _ _)
      rw [hd_cons, tl_cons] at kc
      refine ⟨fun k k4 => ?_, ⟨fun p q => he_cons.mpr ⟨((he_ne R0).mp q).1, i2 p ((he_ne R0).mp q).2⟩, fun q => i2' ((he_ne R0).mp q).2⟩, ⟨cnt_step nk_ne R0 i3, cnt_step ng_ne R0 i4, cnt_step (P := fun b : 𝔐.N => fb b = 2) nh_ne R0 i5⟩, ⟨fun f o => ?_, fun f o => ?_⟩, fun x lx => ⟨fun m k => ?_, fun m => mb_cons.mpr (.inr ((i8 x lx).2 m))⟩⟩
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
theorem nx_sum {B : List 𝔐.N} (r0 : R ≠ 0) (h : ∀ x ∈ B, New (V W) (hd R) x) : (∀ k, k < 4 → fb (hd R) < k → A k (B.foldr cons (tl R)) = A k R) ∧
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
/-- The parts of k[p; L]. -/
theorem bd_kb (h : p ≠ 0 → cE (V (pd p)) u = .lt) (k : cE (LS.v L) u = .lt) : Bd (mS V (kb p L)) u := by
  rw [mS_k (lb_kb p L), ad_bd, kb, t1_node, t2_node]
  exact ⟨h, bd_ins.mpr ⟨cT_lt.mpr k, bd_nil _⟩⟩
/-- One more box with a member below V(W). -/
theorem bd_put {k : ℕ} (k4 : k < 4) (h : fb b = k → Bd (mS V b) (V W)) (g : Bd (A k r) (V W)) : Bd (A k (cons b r)) (V W) := by
  rw [A_cons k4]; split_ifs with f
  · exact bd_ins.mpr ⟨cT_lt.mpr (bd_V.mpr (h f)), g⟩
  · exact g

end LogicUnity.CrossRepo.WeakBase.Gup.Box
