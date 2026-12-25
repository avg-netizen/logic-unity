import LogicUnity.CrossRepo.RoadWeakBaseCovUpDown

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 7: the clauses of membership and quotient

In every model of RCA₀, from the program of `RoadWeakBaseCovUpQuo`.
* `mW w X`: the word w is in the list X; `wq w X`: the quotient X/w. For a list `cons b R`: `mW_cons`, and for each kind of b what a member is (`Hs`), and what the quotient is: `hit_C`, `hit_L`, `hit_B`, `hit_W`, `miss`.
* For sets of trees: `mem_D`, `mem_S`, `quo_D`, `quo_E`, `quo_S`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d X Y Z M T S R : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Kinds of the names -/

theorem kdC (X Y : 𝔐.N) : Kd 0 (nC X Y) := ⟨node_ne _ _ _ _, by rw [nC, lb_node]⟩
theorem kdE : Kd 1 (nE : 𝔐.N) := ⟨node_ne _ _ _ _, by rw [nE, lb_node]⟩
theorem kdL (T : 𝔐.N) : Kd 2 (nL T) := ⟨node_ne _ _ _ _, by rw [nL, lb_node]⟩
theorem kdB (T n : 𝔐.N) : Kd 3 (nB T n) := ⟨node_ne _ _ _ _, by rw [nB, lb_node]⟩
theorem kdW (X : 𝔐.N) : Kd 4 (nW X) := ⟨node_ne _ _ _ _, by rw [nW, lb_node]⟩
theorem kdD (X : 𝔐.N) : Kd 5 (nD X) := ⟨node_ne _ _ _ _, by rw [nD, lb_node]⟩
theorem kdS (m M : 𝔐.N) : Kd 6 (nS m M) := ⟨node_ne _ _ _ _, by rw [nS, lb_node]⟩
theorem Kd.no {i j : ℕ} (h : Kd i b) (e : i ≠ j) : ¬ Kd j b := fun k => e (h.uniq k)

/-! ### Words -/

def mW (w X : 𝔐.N) : Prop := qW w X ≠ 0
theorem sig_mW : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => mW (v 0) (v 1) := by have := fn_qW (𝔐 := 𝔐); unfold mW; simp only [ne_eq]; tdd [this.app2]
noncomputable def wq (w X : 𝔐.N) : 𝔐.N := pd (qW w X)
theorem fn_wq : Fn fun v : Fin 2 → 𝔐.N => wq (v 0) (v 1) := by have := fn_qW (𝔐 := 𝔐); unfold wq; tdd [this.app2]
theorem mW_nil (w : 𝔐.N) : ¬ mW w 0 := by
  obtain ⟨s1, s2, s3, _, _, e, _⟩ := prog w (0 : 𝔐.N)
  rw [mW, e, pL, if_pos rfl]; exact fun h => h rfl

/-- w is a word of X·Y, by the cut into u and u′. -/
def Ct (w u u' X Y : 𝔐.N) : Prop := u ≤ w ∧ ap u u' = w ∧ mW u X ∧ mW u' Y
/-- From the program: hit or miss, for a list `cons b R`. -/
theorem list_ex (w b R : 𝔐.N) : ∃ s1 s2 s3, Sch qW s1 s2 s3 w (cons b R) ∧
    qW w (cons b R) = if pW qT qW s1 s2 w b R (cons b R) = 0 then (if qW w R = 0 then 0 else cons b (wq w R) + 1) else pW qT qW s1 s2 w b R (cons b R) := by
  classical
  obtain ⟨s1, s2, s3, h, _, e, _⟩ := prog w (cons b R)
  refine ⟨s1, s2, s3, h, ?_⟩
  rw [e, pL, if_neg (cons_ne _ _), hd_cons, tl_cons]; congr
/-- w is not in the part b: only the rest of the list changes. -/
def Ms (w b R : 𝔐.N) : Prop := (mW w (cons b R) ↔ mW w R) ∧ (mW w R → wq w (cons b R) = cons b (wq w R))
/-- w is in the part b: the quotient is Z. -/
def Ht (w b R Z : 𝔐.N) : Prop := mW w (cons b R) ∧ wq w (cons b R) = Z
open Classical in
theorem ms_of (e : qW w (cons b R) = if qW w R = 0 then 0 else cons b (wq w R) + 1) : Ms w b R := by
  by_cases h : qW w R = 0
  · rw [if_pos h] at e; exact ⟨by rw [mW, mW, e, h], fun k => absurd h k⟩
  · rw [if_neg h] at e; exact ⟨by rw [mW, mW, e]; exact iff_of_true (succ_ne_zero _) h, fun _ => by rw [wq, e, pd_succ]⟩
theorem ht_of {Z : 𝔐.N} (e : qW w (cons b R) = Z + 1) : Ht w b R Z := ⟨by rw [mW, e]; exact succ_ne_zero _, by rw [wq, e, pd_succ]⟩
theorem lt_c1 (b R : 𝔐.N) : b < cons b R := by have := hd_lt (cons_ne b R); rwa [hd_cons] at this

theorem cs_C (w X Y R : 𝔐.N) : (∃ u u', Ct w u u' X Y ∧ Ht w (nC X Y) R (cons (nC (wq u X) Y) (cons (nC X (wq u' Y)) R))) ∨ (¬ ∃ u u', Ct w u u' X Y) ∧ Ms w (nC X Y) R := by
  obtain ⟨s1, s2, s3, sch, e⟩ := list_ex w (nC X Y) R
  have l1 : X < cons (nC X Y) R := (lt_node _ _ _ _).1.trans (lt_c1 _ _)
  have l2 : Y < cons (nC X Y) R := (lt_node _ _ _ _).2.1.trans (lt_c1 _ _)
  have c1 : t1 (nC X Y) = X := t1_node _ _ _ _
  have c2 : t2 (nC X Y) = Y := t2_node _ _ _ _
  obtain ⟨h1, h2⟩ := sch.1 X Y l1 l2
  rw [pW, if_pos (kdC X Y), c1, c2] at e
  by_cases σ : s1 w X Y = 0
  · right; rw [if_pos σ, if_pos rfl] at e
    exact ⟨fun ⟨u, u', a, b, c⟩ => h1 σ u u' b a c, ms_of e⟩
  · left; rw [if_neg σ, if_neg (succ_ne_zero _)] at e
    exact ⟨_, _, h2 σ, ht_of e⟩
theorem cs_E (w R : 𝔐.N) : w = 0 ∧ Ht w nE R R ∨ w ≠ 0 ∧ Ms w nE R := by
  obtain ⟨s1, s2, s3, sch, e⟩ := list_ex w nE R
  rw [pW, if_neg (kdE.no (by decide)), if_pos kdE] at e
  by_cases h : w = 0
  · rw [if_pos h, if_neg (succ_ne_zero _)] at e; exact .inl ⟨h, ht_of e⟩
  · rw [if_neg h, if_pos rfl] at e; exact .inr ⟨h, ms_of e⟩
theorem cs_L (w T R : 𝔐.N) : (∃ Q, w = cons (pair 1 Q) 0 ∧ Mem Q T ∧ Ht w (nL T) R (cons (nL (quo Q T)) R)) ∨ (¬ ∃ Q, w = cons (pair 1 Q) 0 ∧ Mem Q T) ∧ Ms w (nL T) R := by
  obtain ⟨s1, s2, s3, sch, e⟩ := list_ex w (nL T) R
  have c1 : t1 (nL T) = T := t1_node _ _ _ _
  rw [pW, if_neg ((kdL T).no (by decide)), if_neg ((kdL T).no (by decide)), if_pos (kdL T), c1] at e
  by_cases h : w = cons (pair 1 (snd (hd w))) 0 ∧ ¬ qT (snd (hd w)) T = 0
  · rw [if_pos h, if_neg (succ_ne_zero _)] at e; exact .inl ⟨_, h.1, h.2, ht_of e⟩
  · rw [if_neg h, if_pos rfl] at e
    refine .inr ⟨fun ⟨Q, a, b⟩ => h ?_, ms_of e⟩
    have : snd (hd w) = Q := by rw [a, hd_cons, snd_pair]
    rw [this]; exact ⟨a, b⟩
theorem cs_B (w T n R : 𝔐.N) : (∃ d, w = cons (pair 0 d) 0 ∧ Mem d T ∧ Bl (rd d) n ∧ Ht w (nB T n) R (cons (nB (quo d T) n) (cons (nB T (rd d + 1)) R))) ∨ (¬ ∃ d, w = cons (pair 0 d) 0 ∧ Mem d T ∧ Bl (rd d) n) ∧ Ms w (nB T n) R := by
  obtain ⟨s1, s2, s3, sch, e⟩ := list_ex w (nB T n) R
  have c1 : t1 (nB T n) = T := t1_node _ _ _ _
  have c2 : t2 (nB T n) = n := t2_node _ _ _ _
  rw [pW, if_neg ((kdB T n).no (by decide)), if_neg ((kdB T n).no (by decide)), if_neg ((kdB T n).no (by decide)), if_pos (kdB T n), c1, c2] at e
  by_cases h : w = cons (pair 0 (snd (hd w))) 0 ∧ ¬ qT (snd (hd w)) T = 0 ∧ Bl (rd (snd (hd w))) n
  · rw [if_pos h, if_neg (succ_ne_zero _)] at e; exact .inl ⟨_, h.1, h.2.1, h.2.2, ht_of e⟩
  · rw [if_neg h, if_pos rfl] at e
    refine .inr ⟨fun ⟨Q, a, b⟩ => h ?_, ms_of e⟩
    have : snd (hd w) = Q := by rw [a, hd_cons, snd_pair]
    rw [this]; exact ⟨a, b⟩
theorem cs_W (w X R : 𝔐.N) : w = 0 ∧ Ht w (nW X) R R ∨ w ≠ 0 ∧ (∃ u u', u ≠ 0 ∧ Ct w u u' X (cons (nW X) 0) ∧
      Ht w (nW X) R (cons (nW (wq u X)) (cons (nC (cons (nW (wq u X)) 0) (cons (nC X (wq u' (cons (nW X) 0))) 0)) R))) ∨
    (w ≠ 0 ∧ ¬ ∃ u u', u ≠ 0 ∧ Ct w u u' X (cons (nW X) 0)) ∧ Ms w (nW X) R := by
  obtain ⟨s1, s2, s3, sch, e⟩ := list_ex w (nW X) R
  have l1 : X < cons (nW X) R := (lt_node _ _ _ _).1.trans (lt_c1 _ _)
  have g : cons (nW X) 0 ≤ cons (nW X) R := cons_mono le_rfl _root_.zero_le
  have c1 : t1 (nW X) = X := t1_node _ _ _ _
  have k := kdW X
  have g' : Kd 4 (nW X) ∧ cons (nW (t1 (nW X))) 0 < cons (nW X) R + 1 := ⟨k, by rw [c1]; exact (lt_succ_le _ _).mpr g⟩
  obtain ⟨h1, h2⟩ := sch.2.1 X l1 g
  rw [pW, if_neg (k.no (by decide)), if_neg (k.no (by decide)), if_neg (k.no (by decide)), if_neg (k.no (by decide)), if_pos g', c1] at e
  by_cases h : w = 0
  · rw [if_pos h, if_neg (succ_ne_zero _)] at e; exact .inl ⟨h, ht_of e⟩
  right
  rw [if_neg h] at e
  by_cases σ : s2 w X 0 = 0
  · right; rw [if_pos σ, if_pos rfl] at e
    exact ⟨⟨h, fun ⟨u, u', u0, a, b, c⟩ => h1 σ u u' b a u0 c⟩, ms_of e⟩
  · left; rw [if_neg σ, if_neg (succ_ne_zero _)] at e
    obtain ⟨a, b, c, d⟩ := h2 σ
    exact ⟨h, _, _, c, ⟨a, b, d⟩, ht_of e⟩

/-! ### Members of lists -/

theorem mem_C : mW w (cons (nC X Y) R) ↔ (∃ u u', Ct w u u' X Y) ∨ mW w R := by
  rcases cs_C w X Y R with ⟨u, u', a, b⟩ | ⟨a, b⟩
  · exact iff_of_true b.1 (.inl ⟨u, u', a⟩)
  · rw [b.1, or_iff_right a]
theorem mem_E' : mW w (cons nE R) ↔ w = 0 ∨ mW w R := by
  rcases cs_E w R with ⟨a, b⟩ | ⟨a, b⟩
  · exact iff_of_true b.1 (.inl a)
  · rw [b.1, or_iff_right a]
theorem mem_L : mW w (cons (nL T) R) ↔ (∃ Q, w = cons (pair 1 Q) 0 ∧ Mem Q T) ∨ mW w R := by
  rcases cs_L w T R with ⟨Q, a, a', b⟩ | ⟨a, b⟩
  · exact iff_of_true b.1 (.inl ⟨Q, a, a'⟩)
  · rw [b.1, or_iff_right a]
theorem mem_B : mW w (cons (nB T n) R) ↔ (∃ d, w = cons (pair 0 d) 0 ∧ Mem d T ∧ Bl (rd d) n) ∨ mW w R := by
  rcases cs_B w T n R with ⟨Q, a, a', a'', b⟩ | ⟨a, b⟩
  · exact iff_of_true b.1 (.inl ⟨Q, a, a', a''⟩)
  · rw [b.1, or_iff_right a]
theorem mem_W : mW w (cons (nW X) R) ↔ (w = 0 ∨ ∃ u u', u ≠ 0 ∧ Ct w u u' X (cons (nW X) 0)) ∨ mW w R := by
  rcases cs_W w X R with ⟨a, b⟩ | ⟨a, u, u', c, d, b⟩ | ⟨⟨a, a'⟩, b⟩
  · exact iff_of_true b.1 (.inl (.inl a))
  · exact iff_of_true b.1 (.inl (.inr ⟨u, u', c, d⟩))
  · rw [b.1, or_iff_right (not_or.mpr ⟨a, a'⟩)]

/-! ### Sets of trees -/

theorem cs_D (t X : 𝔐.N) : (∃ w, w ≤ t ∧ dc w = t ∧ mW w X ∧ Mem t (nD X) ∧ quo t (nD X) = nD (wq w X)) ∨ (¬ ∃ w, w ≤ t ∧ dc w = t ∧ mW w X) ∧ ¬ Mem t (nD X) := by
  obtain ⟨s1, s2, s3, sch, e, _⟩ := prog t (nD X)
  have k := kdD X
  have c1 : t1 (nD X) = X := t1_node _ _ _ _
  obtain ⟨h1, h2⟩ := sch.2.2 X (lt_node _ _ _ _).1
  rw [pT, if_neg k.1, if_pos k, c1] at e
  by_cases σ : s3 t X 0 = 0
  · right; rw [if_pos σ] at e; exact ⟨fun ⟨w, a, b, c⟩ => c (h1 σ w a b), fun h => h e⟩
  · left; rw [if_neg σ] at e; obtain ⟨a, b, c⟩ := h2 σ
    exact ⟨_, a, b, c, by rw [Mem, e]; exact succ_ne_zero _, by rw [quo, e, pd_succ]; rfl⟩
theorem mem_D : Mem t (nD X) ↔ ∃ w, w ≤ t ∧ dc w = t ∧ mW w X := by
  rcases cs_D t X with ⟨w, a, b, c, d, -⟩ | ⟨a, b⟩
  · exact iff_of_true d ⟨w, a, b, c⟩
  · exact iff_of_false b a
/-- The cut of E by t. -/
noncomputable def cE' (t : 𝔐.N) : 𝔐.N := nS (rd (kr t)) (cons (nB (quo (kl t) 0) 0) 0)
theorem quo_E0 (h : t ≠ 0) (m : Mem t 0) : quo t 0 = nq (quo (kr t) 0) (cE' t) := by
  obtain ⟨s1, s2, s3, _, e, _⟩ := prog t (0 : 𝔐.N)
  obtain ⟨a, b, c⟩ := (mem_E h).mp m
  rw [quo, e, pT, if_pos rfl, if_neg h, if_neg (not_or.mpr ⟨not_not.mpr a, not_or.mpr ⟨b, c⟩⟩), pd_succ]; rfl
open Classical in
/-- The cut of S_F by t, for t in S_F. -/
noncomputable def cS (t m M : 𝔐.N) : 𝔐.N :=
  if rd (kr t) < m then nS (rd (kr t)) (ap (qM t M) (cons (nB (quo (kl t) (nS m M)) (m + 1)) 0)) else nS m (pd (qC t M))
/-- P is in F(r), for t = K(P,b), r = rd b. -/
def Fm (t M : 𝔐.N) : Prop := qC t M ≠ 0
theorem cs_S (t m M : 𝔐.N) (t0 : t ≠ 0) : (Mem t (nS m M) ↔ t = Kp (kl t) (kr t) ∧ Mem (kr t) (nS m M) ∧ Mem (kl t) (nS m M) ∧ (rd (kr t) < m ∨ Fm t M)) ∧ (Mem t (nS m M) → quo t (nS m M) = nq (quo (kr t) (nS m M)) (cS t m M)) := by
  obtain ⟨s1, s2, s3, _, e, _⟩ := prog t (nS m M)
  have k := kdS m M
  have c1 : t1 (nS m M) = m := t1_node _ _ _ _
  have c2 : t2 (nS m M) = M := t2_node _ _ _ _
  rw [pT, if_neg k.1, if_neg (k.no (by decide)), if_pos k, if_neg t0, c1, c2] at e
  by_cases a : ¬ t = Kp (kl t) (kr t) ∨ qT (kr t) (nS m M) = 0 ∨ qT (kl t) (nS m M) = 0
  · rw [if_pos a] at e
    refine ⟨iff_of_false (fun h => h e) fun h => a.elim (fun k => k h.1) fun k => k.elim h.2.1 h.2.2.1, fun h => absurd e h⟩
  obtain ⟨a0, a1⟩ := not_or.mp a; obtain ⟨a1, a2⟩ := not_or.mp a1; replace a0 := not_not.mp a0
  rw [if_neg a] at e
  by_cases l : rd (kr t) < m
  · rw [if_pos l] at e
    exact ⟨iff_of_true (by rw [Mem, e]; exact succ_ne_zero _) ⟨a0, a1, a2, .inl l⟩, fun _ => by rw [quo, e, pd_succ, cS, if_pos l]; rfl⟩
  rw [if_neg l] at e
  by_cases c : qC t M = 0
  · rw [if_pos c] at e; exact ⟨iff_of_false (fun h => h e) fun h => h.2.2.2.elim l fun h => h c, fun h => absurd e h⟩
  · rw [if_neg c] at e
    exact ⟨iff_of_true (by rw [Mem, e]; exact succ_ne_zero _) ⟨a0, a1, a2, .inr c⟩, fun _ => by rw [quo, e, pd_succ, cS, if_neg l]; rfl⟩
theorem mem_S0 (m M : 𝔐.N) : Mem 0 (nS m M) := by
  obtain ⟨s1, s2, s3, _, e, _⟩ := prog 0 (nS m M)
  have k := kdS m M
  rw [pT, if_neg k.1, if_neg (k.no (by decide)), if_pos k, if_pos rfl] at e
  rw [Mem, e]; exact succ_ne_zero _

end LogicUnity.CrossRepo.WeakBase.Cup
