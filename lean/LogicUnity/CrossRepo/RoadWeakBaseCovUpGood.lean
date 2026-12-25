import LogicUnity.CrossRepo.RoadWeakBaseCovUpRel

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 9: the quotient of a good name is good

In every model of RCA₀. `gd_E`: E is good. **`gd_quo`**: T good, t in T ⟹ T/t good. The clauses for the segments: `seg_lo`, `seg_hi`, `qM_cons`; `bb_C`, `bb_M`: the bounds stay above m.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k m n p q r s t u w x y z a b c d X Y Z M T S R Q F : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Lists of parts -/

/-- The condition on the parts of the lists of the kind i. -/
def hh (i : ℕ) (b : 𝔐.N) : Prop := match i with | 1 => h1 Gd b | 2 => h2 Gd b | 3 => h3 Gd b | 4 => h4 Gd b | 5 => h5 Gd b | _ => False
theorem gl_iff {i : ℕ} (l : 1 ≤ i ∧ i ≤ 5) : Gd i X ↔ gl Gd (hh i) i X := by
  obtain ⟨l1, l2⟩ := l
  interval_cases i
  exacts [gd1, gd2, gd3, gd4, gd5]
theorem gd_nil {i : ℕ} (l : 1 ≤ i ∧ i ≤ 5) : Gd i (0 : 𝔐.N) := (gl_iff l).mpr (.inl rfl)
theorem gd_cons {i : ℕ} (l : 1 ≤ i ∧ i ≤ 5) : Gd i (cons b X) ↔ hh i b ∧ Gd i X := by
  rw [gl_iff l, gl, hd_cons, tl_cons]; exact ⟨fun h => (h.resolve_left (cons_ne _ _)).2, fun h => .inr ⟨rfl, h⟩⟩
theorem gd_cases {i : ℕ} (l : 1 ≤ i ∧ i ≤ 5) (h : Gd i X) : X = 0 ∨ ∃ b R, X = cons b R ∧ hh i b ∧ Gd i R := ((gl_iff l).mp h).imp id fun h => ⟨_, _, h⟩
section
variable (𝔐 X Y T n)
theorem c1C : t1 (nC X Y) = X := t1_node _ _ _ _
theorem c2C : t2 (nC X Y) = Y := t2_node _ _ _ _
theorem c1L : t1 (nL T) = T := t1_node _ _ _ _
theorem c1B : t1 (nB T n) = T := t1_node _ _ _ _
theorem c2B : t2 (nB T n) = n := t2_node _ _ _ _
theorem c1W : t1 (nW X) = X := t1_node _ _ _ _
end
theorem i1B (h : Gd 0 T) : hh 1 (nB T n) := ⟨by rw [c1B, c2B], by rwa [c1B]⟩
theorem i2E : hh 2 (nE : 𝔐.N) := .inl rfl
theorem i2L (h : Gd 0 T) : hh 2 (nL T) := .inr (.inl ⟨by rw [c1L], by rwa [c1L]⟩)
theorem i2C (h : Gd 2 X) (k : Gd 2 Y) : hh 2 (nC X Y) := .inr (.inr (.inl ⟨by rw [c1C, c2C], by rwa [c1C], by rwa [c2C]⟩))
theorem i2W (h : Gd 2 X) : hh 2 (nW X) := .inr (.inr (.inr ⟨by rw [c1W], by rwa [c1W]⟩))
theorem i3B (h : Gd 0 T) : hh 3 (nB T n) := .inl ⟨by rw [c1B, c2B], by rwa [c1B]⟩
theorem i3C (h : Gd 2 X) (k : Gd 3 Y) : hh 3 (nC X Y) := .inr ⟨by rw [c1C, c2C], by rwa [c1C], by rwa [c2C]⟩
theorem i43 (h : hh 3 b) : hh 4 b := .inl h
theorem i4C (h : Gd 4 X) (k : Gd 4 Y) : hh 4 (nC X Y) := .inr (.inl ⟨by rw [c1C, c2C], by rwa [c1C], by rwa [c2C]⟩)
theorem i4W (h : Gd 3 X) : hh 4 (nW X) := .inr (.inr ⟨by rw [c1W], by rwa [c1W]⟩)
theorem i5C (h : Gd 4 X) (k : Gd 2 Y) : hh 5 (nC X Y) := ⟨by rw [c1C, c2C], by rwa [c1C], by rwa [c2C]⟩
theorem e1 (h : hh 1 b) : ∃ T n, b = nB T n ∧ Gd 0 T := ⟨_, _, h⟩
theorem e2 (h : hh 2 b) : b = nE ∨ (∃ T, b = nL T ∧ Gd 0 T) ∨ (∃ X Y, b = nC X Y ∧ Gd 2 X ∧ Gd 2 Y) ∨ ∃ X, b = nW X ∧ Gd 2 X :=
  h.imp id fun h => h.imp (fun h => ⟨_, h⟩) fun h => h.imp (fun h => ⟨_, _, h⟩) fun h => ⟨_, h⟩
theorem e3 (h : hh 3 b) : (∃ T n, b = nB T n ∧ Gd 0 T) ∨ ∃ X Y, b = nC X Y ∧ Gd 2 X ∧ Gd 3 Y := h.imp (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, h⟩
theorem e4 (h : hh 4 b) : hh 3 b ∨ (∃ X Y, b = nC X Y ∧ Gd 4 X ∧ Gd 4 Y) ∨ ∃ X, b = nW X ∧ Gd 3 X := h.imp id fun h => h.imp (fun h => ⟨_, _, h⟩) fun h => ⟨_, h⟩
theorem e5 (h : hh 5 b) : ∃ X Y, b = nC X Y ∧ Gd 4 X ∧ Gd 2 Y := ⟨_, _, h⟩
theorem gd_34 (h : Gd 3 X) : Gd 4 X := by
  revert h
  refine strong1 (R := fun X => Gd 3 X → Gd 4 X) ((sig_gd 3).imp (sig_gd 4)) (fun X ih h => ?_) X
  rcases gd_cases (by decide) h with rfl | ⟨b, R, rfl, h, g⟩
  · exact gd_nil (by decide)
  · exact (gd_cons (by decide)).mpr ⟨i43 h, ih _ (by have := tl_lt (cons_ne b R); rwa [tl_cons] at this) g⟩

/-! ### Sets of trees -/

theorem gd_E : Gd 0 (0 : 𝔐.N) := gd0.mpr (.inl rfl)
theorem gd_D : Gd 0 (nD X) ↔ Gd 5 X := by
  have c : t1 (nD X) = X := t1_node _ _ _ _
  rw [gd0, g0, c]
  refine ⟨fun h => ?_, fun h => .inr (.inl ⟨rfl, h⟩)⟩
  rcases h with h | h | h
  · exact absurd h (kdD X).1
  · exact h.2
  · exact absurd (h.1 ▸ kdS _ _) ((kdD X).no (by decide))
theorem gd_S : Gd 0 (nS m M) ↔ Gd 1 M ∧ Bb m (tl M) := by
  have c : t1 (nS m M) = m := t1_node _ _ _ _
  have c' : t2 (nS m M) = M := t2_node _ _ _ _
  rw [gd0, g0, c, c']
  refine ⟨fun h => ?_, fun h => .inr (.inr ⟨rfl, h⟩)⟩
  rcases h with h | h | h
  · exact absurd h (kdS m M).1
  · exact absurd (h.1 ▸ kdD _) ((kdS m M).no (by decide))
  · exact h.2
theorem gd0_cases (h : Gd 0 X) : X = 0 ∨ (∃ Y, X = nD Y ∧ Gd 5 Y) ∨ ∃ m M, X = nS m M ∧ Gd 1 M ∧ Bb m (tl M) :=
  (gd0.mp h).imp id fun h => h.imp (fun h => ⟨_, h⟩) fun h => ⟨_, _, h⟩
theorem gd_nq {B C : 𝔐.N} (h : Gd 0 B) (k : Gd 0 C) : Gd 0 (nq B C) := by
  have l2 : 1 ≤ 2 ∧ 2 ≤ 5 := by decide
  have l3 : 1 ≤ 3 ∧ 3 ≤ 5 := by decide
  have l4 : 1 ≤ 4 ∧ 4 ≤ 5 := by decide
  have o {i : ℕ} (l : 1 ≤ i ∧ i ≤ 5) {b : 𝔐.N} (h : hh i b) : Gd i (cons b 0) := (gd_cons l).mpr ⟨h, gd_nil l⟩
  have q := o l2 (i2W (o l2 (i2L k)))
  exact gd_D.mpr (o (by decide) (i5C (o l4 (i4W (o l3 (i3C q (o l3 (i3B h)))))) q))

/-! ### The segments -/

section
variable (t F n R : 𝔐.N)
theorem c_lt : R < cons b R := by have := tl_lt (cons_ne b R); rwa [tl_cons] at this
/-- r is in a lower segment. -/
def Lo (t R : 𝔐.N) : Prop := R ≠ 0 ∧ rd (kr t) + 1 < t2 (hd R)
theorem seg_lo (h : Lo t R) : (Fm t (cons (nB F n) R) ↔ Fm t R) ∧ (Fm t R → pd (qC t (cons (nB F n) R)) = cons (nB (sb qT (kl t) F) n) (pd (qC t R))) := by
  obtain ⟨s1, s2, s3, _, _, _, e, _⟩ := prog t (cons (nB F n) R)
  rw [pC, hd_cons, tl_cons, c1B, c2B, if_neg (not_or.mpr ⟨cons_ne _ _, not_not.mpr (kdB F n)⟩), if_pos (show ¬ R = 0 ∧ rd (kr t) + 1 < t2 (hd R) from h)] at e
  by_cases c : qC t R = 0
  · rw [if_pos c] at e; exact ⟨iff_of_false (fun h => h e) fun h => h c, fun h => absurd c h⟩
  · rw [if_neg c] at e; exact ⟨iff_of_true (by rw [Fm, e]; exact succ_ne_zero _) c, fun _ => by rw [e, pd_succ]⟩
theorem seg_hi (h : ¬ Lo t R) : (Fm t (cons (nB F n) R) ↔ Bl (rd (kr t)) n ∧ Mem (kl t) F) ∧
    (Fm t (cons (nB F n) R) → pd (qC t (cons (nB F n) R)) = cons (nB (quo (kl t) F) n) (cons (nB F (rd (kr t) + 1)) R)) := by
  obtain ⟨s1, s2, s3, _, _, _, e, _⟩ := prog t (cons (nB F n) R)
  rw [pC, hd_cons, tl_cons, c1B, c2B, if_neg (not_or.mpr ⟨cons_ne _ _, not_not.mpr (kdB F n)⟩), if_neg (show ¬ (¬ R = 0 ∧ rd (kr t) + 1 < t2 (hd R)) from h)] at e
  by_cases c : Bl (rd (kr t)) n ∧ ¬ qT (kl t) F = 0
  · rw [if_pos c] at e; exact ⟨iff_of_true (by rw [Fm, e]; exact succ_ne_zero _) c, fun _ => by rw [e, pd_succ]; rfl⟩
  · rw [if_neg c] at e; exact ⟨iff_of_false (fun h => h e) c, fun h => absurd e h⟩
theorem qM_cons : qM t (cons (nB F n) R) = cons (nB (sb qT (kl t) F) n) (qM t R) := by
  obtain ⟨s1, s2, s3, _, _, _, _, e⟩ := prog t (cons (nB F n) R)
  rw [pM, hd_cons, tl_cons, c1B, c2B, if_neg (cons_ne _ _), if_pos (kdB F n)] at e; exact e
end
theorem qM_nil (t : 𝔐.N) : qM t 0 = 0 := by
  obtain ⟨s1, s2, s3, _, _, _, _, e⟩ := prog t (0 : 𝔐.N)
  rw [e, pM, if_pos rfl]
theorem fm_nil (t : 𝔐.N) : ¬ Fm t 0 := by
  obtain ⟨s1, s2, s3, _, _, _, e, _⟩ := prog t (0 : 𝔐.N)
  rw [pC, if_pos (.inl rfl)] at e; exact fun h => h e
theorem gd1_cases (h : Gd 1 M) : M = 0 ∨ ∃ F n R, M = cons (nB F n) R ∧ Gd 0 F ∧ Gd 1 R := by
  rcases gd_cases (by decide) h with h | ⟨b, R, h, k, g⟩
  · exact .inl h
  · obtain ⟨F, n, rfl, f⟩ := e1 k; exact .inr ⟨F, n, R, h, f, g⟩
theorem bb_cons : Bb m (cons b R) ↔ m < t2 b ∧ Bb m R := by rw [bb_iff, hd_cons, tl_cons]; exact or_iff_right (cons_ne _ _)
theorem bb_nil : Bb m 0 := bb_iff.mpr (.inl rfl)
/-- After the cut, for r ≥ m: the first bound is the same, and the others stay above m. -/
theorem bb_C (l : m ≤ rd (kr t)) (g : Gd 1 M) (f : Fm t M) : M ≠ 0 ∧ pd (qC t M) ≠ 0 ∧ t2 (hd (pd (qC t M))) = t2 (hd M) ∧ (Bb m (tl M) → Bb m (tl (pd (qC t M)))) := by
  revert g f
  have s : Fn fun v : Fin 1 → 𝔐.N => pd (qC t (v 0)) := by have := fn_qC.app2 (.const t) (.var (𝔐 := 𝔐) (n := 1) 0); tdd [this]
  refine strong1 (R := fun M => Gd 1 M → Fm t M → M ≠ 0 ∧ pd (qC t M) ≠ 0 ∧ t2 (hd (pd (qC t M))) = t2 (hd M) ∧ (Bb m (tl M) → Bb m (tl (pd (qC t M))))) ?_ (fun M ih g f => ?_) M
  · refine (sig_gd 1).imp ((Fn.eqF (fn_qC.app2 (.const _) (.var 0)) (.const _)).not.imp ((Fn.eqF (.var 0) (.const _)).not.and ((Fn.eqF s (.const _)).not.and ((Fn.eqF ?_ ?_).and ((sig_bb.ap2 (.const _) ?_).imp (sig_bb.ap2 (.const _) ?_))))))
    all_goals tdd [s]
  rcases gd1_cases g with rfl | ⟨F, n, R, rfl, -, g⟩
  · exact absurd f (fm_nil t)
  refine ⟨cons_ne _ _, ?_⟩
  by_cases lo : Lo t R
  · obtain ⟨a, b⟩ := seg_lo t F n R lo
    obtain ⟨R0, i1, i2, i3⟩ := ih R (c_lt R) g (a.mp f)
    rw [b (a.mp f)]; simp only [hd_cons, tl_cons, c2B]
    refine ⟨cons_ne _ _, trivial, fun h => ?_⟩
    rw [bb_iff, or_iff_right R0] at h
    rw [bb_iff]; exact .inr ⟨i2 ▸ h.1, i3 h.2⟩
  · obtain ⟨a, b⟩ := seg_hi t F n R lo
    rw [b f]; simp only [hd_cons, tl_cons, c2B]
    exact ⟨cons_ne _ _, trivial, fun h => bb_cons.mpr ⟨by rw [c2B]; exact l.trans_lt (lt_succ_self _), h⟩⟩
theorem bb_M (l : r ≤ m) (g : Gd 1 M) (h : Bb m M) (k : r < t2 b) : Bb r (ap (qM t M) (cons b 0)) := by
  revert g h
  have s : Fn fun v : Fin 1 → 𝔐.N => ap (qM t (v 0)) (cons b 0) := fn_ap.app2 (fn_qM.app2 (.const _) (.var 0)) (.const _)
  refine strong1 (R := fun M => Gd 1 M → Bb m M → Bb r (ap (qM t M) (cons b 0))) ((sig_gd 1).imp ((sig_bb.ap2 (.const _) (.var 0)).imp (sig_bb.ap2 (.const _) s))) (fun M ih g h => ?_) M
  rcases gd1_cases g with rfl | ⟨F, n, R, rfl, -, g⟩
  · rw [qM_nil, ap_nil]; exact bb_cons.mpr ⟨k, bb_nil⟩
  · rw [bb_cons, c2B] at h
    rw [qM_cons, ap_cons, bb_cons, c2B]; exact ⟨l.trans_lt h.1, ih R (c_lt R) g h.2⟩
theorem gd1_ap (h : Gd 1 M) (k : Gd 1 Y) : Gd 1 (ap M Y) := by
  revert h
  refine strong1 (R := fun M => Gd 1 M → Gd 1 (ap M Y)) ((sig_gd 1).imp ((sig_gd 1).ap1 (fn_ap.app2 (.var 0) (.const _)))) (fun M ih h => ?_) M
  rcases gd_cases (by decide) h with rfl | ⟨b, R, rfl, h, g⟩
  · rwa [ap_nil]
  · rw [ap_cons]; exact (gd_cons (by decide)).mpr ⟨h, ih R (c_lt R) g⟩

/-! ### The quotient is good -/

def Gq (t X : 𝔐.N) : Prop := (Gd 0 X → Mem t X → Gd 0 (quo t X)) ∧ ((Gd 2 X → mW t X → Gd 2 (wq t X)) ∧ (Gd 3 X → mW t X → Gd 3 (wq t X)) ∧ (Gd 4 X → mW t X → Gd 4 (wq t X)) ∧ (Gd 5 X → mW t X → Gd 5 (wq t X))) ∧
  (Gd 1 X → Fm t X → Gd 1 (pd (qC t X))) ∧ (Gd 1 X → Gd 1 (qM t X))
theorem sig_gq : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Gq (v 0) (v 1) := by
  have g (i : ℕ) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Gd i (v 1) := (sig_gd i).ap1 (.var 1)
  have w (i : ℕ) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Gd i (v 1) → mW (v 0) (v 1) → Gd i (wq (v 0) (v 1)) := (g i).imp (sig_mW.imp ((sig_gd i).ap1 fn_wq))
  exact ((g 0).imp (sig_mem.imp ((sig_gd 0).ap1 fn_quo))).and (((w 2).and ((w 3).and ((w 4).and (w 5)))).and
    (((g 1).imp ((Fn.eqF fn_qC (.const _)).not.imp ((sig_gd 1).ap1 (by have := fn_qC (𝔐 := 𝔐); tdd [this])))).and ((g 1).imp ((sig_gd 1).ap1 fn_qM))))
section
variable (ih : ∀ a b : 𝔐.N, a + b < t + X → Gq a b)
include ih
theorem gq_W {i : ℕ} (l : 2 ≤ i ∧ i ≤ 5) (g : Gd i X) (m : mW t X) : Gd i (wq t X) := by
  have l' : 1 ≤ i ∧ i ≤ 5 := ⟨by omega, l.2⟩
  have I {a b : 𝔐.N} (h : a + b < t + X) {j : ℕ} (l : 2 ≤ j ∧ j ≤ 5) (g : Gd j b) (m : mW a b) : Gd j (wq a b) := by
    obtain ⟨-, ⟨a2, a3, a4, a5⟩, -⟩ := ih a b h
    obtain ⟨l1, l2⟩ := l
    interval_cases j
    exacts [a2 g m, a3 g m, a4 g m, a5 g m]
  rcases gd_cases l' g with rfl | ⟨b, R, rfl, hb, gR⟩
  · exact absurd m (mW_nil t)
  have ms (h : Ms t b R) : Gd i (wq t (cons b R)) := by
    have m' := h.1.mp m
    rw [h.2 m']; exact (gd_cons l').mpr ⟨hb, I (add_lt_add_right (c_lt R) t) l gR m'⟩
  have le1 {a c : 𝔐.N} (h : a ≤ t) (k : c < b) : a + c < t + cons b R := add_lt_add_of_le_of_lt h (k.trans (lt_c1 _ _))
  have two {c d : 𝔐.N} (h : hh i c) (k : hh i d) : Gd i (cons c (cons d R)) := (gd_cons l').mpr ⟨h, (gd_cons l').mpr ⟨k, gR⟩⟩
  -- the case of a product
  have C {j k : ℕ} (l1 : 2 ≤ j ∧ j ≤ 5) (l2 : 2 ≤ k ∧ k ≤ 5) {X' Y : 𝔐.N} (e : b = nC X' Y) (g1 : Gd j X') (g2 : Gd k Y) (H : ∀ {x y : 𝔐.N}, Gd j x → Gd k y → hh i (nC x y)) : Gd i (wq t (cons b R)) := by
    subst e
    rcases cs_C t X' Y R with ⟨u, u', ⟨a1, a2, a3, a4⟩, -, b⟩ | ⟨-, b⟩
    · have a5 : u' ≤ t := a2 ▸ (ap_le u u').1
      rw [b]; exact two (H (I (le1 a1 (lt_node _ _ _ _).1) l1 g1 a3) g2) (H g1 (I (le1 a5 (lt_node _ _ _ _).2.1) l2 g2 a4))
    · exact ms b
  have B {T n : 𝔐.N} (e : b = nB T n) (g1 : Gd 0 T) (H : ∀ {x y : 𝔐.N}, Gd 0 x → hh i (nB x y)) : Gd i (wq t (cons b R)) := by
    subst e
    rcases cs_B t T n R with ⟨d, a1, a2, a3, -, b⟩ | ⟨-, b⟩
    · have a5 : d ≤ t := by rw [a1]; exact (snd_le_pair 0 d).trans (by have := hd_le (cons (pair 0 d) (0 : 𝔐.N)); rwa [hd_cons] at this)
      rw [b]; exact two (H ((ih _ _ (le1 a5 (lt_node _ _ _ _).1)).1 g1 a2)) (H g1)
    · exact ms b
  -- all words over a set
  have W {j k : ℕ} (l1 : 2 ≤ j ∧ j ≤ 5) {X' : 𝔐.N} (e : b = nW X') (g1 : Gd j X') (H : ∀ {x : 𝔐.N}, Gd j x → hh i (nW x)) (H' : ∀ {x y : 𝔐.N}, Gd i x → Gd i y → hh i (nC x y)) (J : Gd j X' → Gd i X') : Gd i (wq t (cons b R)) := by
    subst e
    rcases cs_W t X' R with ⟨-, -, b⟩ | ⟨-, u, u', u0, ⟨a1, a2, a3, a4⟩, -, b⟩ | ⟨-, b⟩
    · rw [b]; exact gR
    · have a5 : u' < t := a2 ▸ (ap_le u u').2 u0
      have q1 := H (I (le1 a1 (lt_node _ _ _ _).1) l1 g1 a3)
      have one {c : 𝔐.N} (h : hh i c) : Gd i (cons c 0) := (gd_cons l').mpr ⟨h, gd_nil l'⟩
      have q2 := I (add_lt_add_of_lt_of_le a5 (cons_mono (le_refl (nW X')) (_root_.zero_le (a := R)))) l (one (H g1)) a4
      rw [b]; exact two q1 (H' (one q1) (one (H' (J g1) q2)))
    · exact ms b
  obtain ⟨la, lb⟩ := l
  interval_cases i
  · rcases e2 hb with rfl | ⟨T, rfl, g1⟩ | ⟨X', Y, e, g1, g2⟩ | ⟨X', e, g1⟩
    · rcases cs_E t R with ⟨-, -, b⟩ | ⟨-, b⟩
      · rw [b]; exact gR
      · exact ms b
    · rcases cs_L t T R with ⟨d, a1, a2, -, b⟩ | ⟨-, b⟩
      · have a5 : d ≤ t := by rw [a1]; exact (snd_le_pair 1 d).trans (by have := hd_le (cons (pair 1 d) (0 : 𝔐.N)); rwa [hd_cons] at this)
        rw [b]; exact (gd_cons l').mpr ⟨i2L ((ih _ _ (le1 a5 (lt_node _ _ _ _).1)).1 g1 a2), gR⟩
      · exact ms b
    · exact C (by decide) (by decide) e g1 g2 i2C
    · exact W (k := 2) (by decide) e g1 i2W i2C id
  · rcases e3 hb with ⟨T, n, e, g1⟩ | ⟨X', Y, e, g1, g2⟩
    · exact B e g1 i3B
    · exact C (by decide) (by decide) e g1 g2 i3C
  · rcases e4 hb with hb | ⟨X', Y, e, g1, g2⟩ | ⟨X', e, g1⟩
    · rcases e3 hb with ⟨T, n, e, g1⟩ | ⟨X', Y, e, g1, g2⟩
      · exact B e g1 fun h => i43 (i3B h)
      · exact C (by decide) (by decide) e g1 g2 fun h k => i43 (i3C h k)
    · exact C (by decide) (by decide) e g1 g2 i4C
    · exact W (k := 2) (by decide) e g1 i4W i4C gd_34
  · obtain ⟨X', Y, e, g1, g2⟩ := e5 hb
    exact C (by decide) (by decide) e g1 g2 i5C
theorem gq_M (g : Gd 1 X) : Gd 1 (qM t X) := by
  rcases gd1_cases g with rfl | ⟨F, n, R, rfl, f, g⟩
  · rwa [qM_nil]
  · have l : kl t + F < t + cons (nB F n) R := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) ((lt_node _ _ _ _).1.trans (lt_c1 _ _))
    rw [qM_cons]; refine (gd_cons (by decide)).mpr ⟨i1B ?_, (ih _ _ (add_lt_add_right (c_lt R) t)).2.2.2 g⟩
    unfold sb; split_ifs with h
    · exact f
    · exact (ih _ _ l).1 f h
theorem gq_C (g : Gd 1 X) (m : Fm t X) : Gd 1 (pd (qC t X)) := by
  rcases gd1_cases g with rfl | ⟨F, n, R, rfl, f, g⟩
  · exact absurd m (fm_nil t)
  have l : kl t + F < t + cons (nB F n) R := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) ((lt_node _ _ _ _).1.trans (lt_c1 _ _))
  by_cases lo : Lo t R
  · obtain ⟨a, b⟩ := seg_lo t F n R lo
    rw [b (a.mp m)]; refine (gd_cons (by decide)).mpr ⟨i1B ?_, (ih _ _ (add_lt_add_right (c_lt R) t)).2.2.1 g (a.mp m)⟩
    unfold sb; split_ifs with h
    · exact f
    · exact (ih _ _ l).1 f h
  · obtain ⟨a, b⟩ := seg_hi t F n R lo
    rw [b m]; exact (gd_cons (by decide)).mpr ⟨i1B ((ih _ _ l).1 f (a.mp m).2), (gd_cons (by decide)).mpr ⟨i1B f, g⟩⟩
theorem gq_T (g : Gd 0 X) (m : Mem t X) : Gd 0 (quo t X) := by
  have seg {F n : 𝔐.N} (h : Gd 0 F) : Gd 1 (cons (nB F n) 0) := (gd_cons (by decide)).mpr ⟨i1B h, gd_nil (by decide)⟩
  rcases gd0_cases g with rfl | ⟨Y, rfl, g5⟩ | ⟨k, M, rfl, g, b⟩
  · by_cases t0 : t = 0
    · obtain ⟨s1, s2, s3, _, e, _⟩ := prog t (0 : 𝔐.N)
      rw [quo, e, pT, if_pos rfl, if_pos t0, pd_succ]; exact gd_D.mpr (gd_nil (by decide))
    · obtain ⟨-, m1, m2⟩ := (mem_E t0).mp m
      rw [quo_E0 t0 m]
      refine gd_nq ((ih _ _ (add_lt_add_left (kr_lt t0) 0)).1 gd_E m1) (gd_S.mpr ⟨seg ((ih _ _ (add_lt_add_left (kl_lt t0) 0)).1 gd_E m2), by rw [tl_cons]; exact bb_nil⟩)
  · rcases cs_D t Y with ⟨w, a1, a2, a3, -, e⟩ | ⟨-, h⟩
    · rw [e]; exact gd_D.mpr ((ih _ _ (add_lt_add_of_le_of_lt a1 (lt_node _ _ _ _).1)).2.1.2.2.2 g5 a3)
    · exact absurd m h
  · by_cases t0 : t = 0
    · obtain ⟨s1, s2, s3, _, e, _⟩ := prog t (nS k M)
      have kk := kdS k M
      rw [quo, e, pT, if_neg kk.1, if_neg (kk.no (by decide)), if_pos kk, if_pos t0, pd_succ]; exact gd_D.mpr (gd_nil (by decide))
    · obtain ⟨h1, h2⟩ := cs_S t k M t0
      obtain ⟨-, m1, m2, m3⟩ := h1.mp m
      have G0 := gd_S.mpr ⟨g, b⟩
      have lM : t + M < t + nS k M := add_lt_add_right (lt_node _ _ _ _).2.1 t
      rw [h2 m]
      refine gd_nq ((ih _ _ (add_lt_add_left (kr_lt t0) _)).1 G0 m1) ?_
      have q := (ih _ _ (add_lt_add_left (kl_lt t0) _)).1 G0 m2
      unfold cS; split_ifs with l
      · refine gd_S.mpr ⟨gd1_ap ((ih _ _ lM).2.2.2 g) (seg q), ?_⟩
        rcases gd1_cases g with rfl | ⟨F, n, R, rfl, f, g⟩
        · rw [qM_nil, ap_nil, tl_cons]; exact bb_nil
        · rw [tl_cons] at b
          rw [qM_cons, ap_cons, tl_cons]; exact bb_M l.le g b (by rw [c2B]; exact l.trans (lt_succ_self k))
      · have f := m3.resolve_left l
        exact gd_S.mpr ⟨(ih _ _ lM).2.2.1 g f, (bb_C (not_lt.mp l) g f).2.2.2 b⟩
end
theorem gq_all (t X : 𝔐.N) : Gq t X := by
  have key := strong2 (𝔐 := 𝔐) (R := fun n p => fst p + snd p = n → Gq (fst p) (snd p)) (by have := sig_gq (𝔐 := 𝔐); tdd [this.ap2]) (fun n ih p h => ?_) (t + X) (pair t X) (by rw [fst_pair, snd_pair])
  · rwa [fst_pair, snd_pair] at key
  · have ih' (a b : 𝔐.N) (l : a + b < fst p + snd p) : Gq a b := by
      have := ih _ (h ▸ l) (pair a b) (by rw [fst_pair, snd_pair]); rwa [fst_pair, snd_pair] at this
    exact ⟨gq_T ih', ⟨gq_W ih' (by decide), gq_W ih' (by decide), gq_W ih' (by decide), gq_W ih' (by decide)⟩, gq_C ih', gq_M ih'⟩
/-- **The quotient of a good name is good.** -/
theorem gd_quo (g : Gd 0 T) (m : Mem t T) : Gd 0 (quo t T) := (gq_all t T).1 g m

end LogicUnity.CrossRepo.WeakBase.Cup
