import LogicUnity.CrossRepo.RoadCompensOneWorld

/-!
# The values keep the order

One step of the induction on the length `m` of chains. From the statements one level higher (`Pcov`, `Pfine`, `Pgd`, `Pgg`,
for `m`) this file proves for `m + 1`:

* `no_gap`: in a least set `U`, the point `x₀` is the first above `q` only if `q` has a smaller class. Otherwise `x₀` and its
  reach could be moved to `q`. So the supremum in the definition of a value is attained, by a point of `U`.
* `step`: the values are letters of level `j` and keep the order.
* `gg_step`, `mem_step`: parameters of the values, and that they lie in Wilken's hull `T`.
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical OriginalProblems.Patterns
open Wilken2021 (theta theta_principal Omega_le_theta theta_lt_theta theta_lt_of_lt theta_zero lt_theta T Hull)
open ConeWilkenCompare (Frame Param)
open RnWilken2007SkolemHull (lh1)

local notation "Prn" => DotBuchholzWilken.Principal

variable {F : Frame} {N m j i : ℕ} {R : Rows} {Λ : O} {c c' x x₀ y p q r d v : O} {g g' h h' : O → O} {U : Finset O}

/-- Letters of level `j`. -/
structure Fn (F : Frame) (N j : ℕ) (v : O) : Prop where
  lo : F.Ω j ≤ v
  hi : v < F.Ω (j + 1)
  one : 1 < v
  pr : Prn v
  self : G F N j v v

def Pfine (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop :=
  ∀ j c g, Wd F N R Λ m j c g → ∀ x, Prn x → Dm R Λ c x → Fn F N j (V F N R m j c g x)

def Pgd (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop :=
  ∀ j c g, Wd F N R Λ m j c g → Gd (Dm R Λ c) (V F N R m j c g)

def Pgg (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop :=
  ∀ j c g, Wd F N R Λ m j c g → ∀ U, Mn R U → (c = 0 ∨ c ∈ U) → ∀ i < j, ∀ Z : O → Prop, Z 0 →
    (∀ p ∈ U, Prn p → p < c → ∃ q, Z q ∧ G F N i q (g p)) → ∀ x ∈ U, Prn x → Dm R Λ c x →
    ∃ q, Z q ∧ G F N i q (V F N R m j c g x)

def Pmem (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop :=
  ∀ j c g, Wd F N R Λ m j c g → (∀ p < c, Prn p → T F.Ω N 0 (g p)) → ∀ x, Prn x → Dm R Λ c x →
    T F.Ω N 0 (V F N R m j c g x)

/-- Coverings from the order of the values. -/
def Pcov (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop :=
  ∀ j c g c' g', Wd F N R Λ m j c g → Wd F N R Λ m j c' g' → Prn c → Prn c' → ∀ U, Mn R U → c ∈ U → ∀ l : O → O,
    (∀ p ∈ U, Prn p → p < c → Prn (l p) ∧ l p < c' ∧ g p = g' (l p)) →
    hat (V F N R m j c g) (w R c) ≤ hat (V F N R m j c' g') (w R c') →
    ∃ φ : O → O, Gd (fun p => p ∈ U ∧ p ≤ lh1 R c) φ ∧ (∀ p ∈ U, Prn p → p < c → φ p = l p) ∧ φ c = c' ∧
      (∀ p ∈ U, Prn p → p ≤ lh1 R c → φ p ≤ lh1 R c') ∧
      (∀ p ∈ U, Prn p → p ≤ lh1 R c → V F N R m j c' g' (φ p) = V F N R m j c g p) ∧
      ∀ r ∈ U, Prn r → c ≤ r → r ≤ lh1 R c → hat φ (w R r) ≤ w R (φ r)

/-! ### Least sets -/

lemma cv_of_le (B : Bs R Λ) (hU : Mn R U) (gd : Gd (· ∈ U) g) (le : ∀ p ∈ U, Prn p → g p ≤ p)
    (mv : ∀ r ∈ U, Prn r → g r ≠ r → ∀ d, r + d ∈ U → R 1 r (r + d) → R 1 (g r) (g r + hat g d)) : Cv R U g := by
  refine ⟨gd, fun r rU pr d dU row => ?_⟩
  by_cases e : g r = r
  · rw [e]
    refine B.bet row le_self_add ((add_le_add_iff_left _).2 ?_)
    conv_rhs => rw [← hat_id d]
    exact hat_le_hat fun p hp => le p ((hU.tc _ dU).right p hp) (pt_heads d p hp)
  · exact mv r rU pr e d dU row

/-- The terms of the reach are points. -/
lemma ls_w (B : Bs R Λ) (hU : Mn R U) (rU : r ∈ U) (pr : Prn r) (rl : r < Λ) : Ls (fun p => p ∈ U ∧ p ≤ lh1 R r) (w R r) := by
  have h := hU.reach B.hR rU pr (B.bd r pr rl).1
  rw [← B.add_w pr rl] at h
  exact fun p hp => ⟨(hU.tc _ h).right p hp, (pt_le hp).trans (B.w_le pr rl)⟩

theorem no_gap (B : Bs R Λ) (hc : Pcov F N R Λ m) (hU : Mn R U) (xU : x₀ ∈ U) (px : Prn x₀) (xl : x₀ < Λ) (pq : Prn q)
    (qx : q < x₀) (gap : ∀ u ∈ U, q ≤ u → x₀ ≤ u) (W₁ : Wd F N R Λ m j x₀ h) (W₂ : Wd F N R Λ m j q h) :
    hat (V F N R m j q h) (w R q) < hat (V F N R m j x₀ h) (w R x₀) := by
  by_contra no
  rw [not_lt] at no
  have ql := qx.trans xl
  have low : ∀ p ∈ U, p < x₀ → p < q := fun p hp l => not_le.1 fun l' => (gap p hp l').not_gt l
  rcases lt_or_ge (lh1 R q) x₀ with e | e
  · obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := hc j x₀ h q h W₁ W₂ px pq U hU xU id (fun p hp pp l => ⟨pp, low p hp l, rfl⟩) no
    let f : O → O := fun p => if p ≤ lh1 R x₀ then φ p else p
    have f1 : ∀ p, p ≤ lh1 R x₀ → f p = φ p := fun p h => if_pos h
    have f2 : ∀ p, ¬ p ≤ lh1 R x₀ → f p = p := fun p h => if_neg h
    have xe := B.le_end px xl
    have f3 : ∀ p ∈ U, Prn p → p < x₀ → f p = p := fun p hp pp l => (f1 p (l.le.trans xe)).trans (h2 p hp pp l)
    have f4 : ∀ p ∈ U, Prn p → x₀ ≤ p → p ≤ lh1 R x₀ → f p < x₀ := fun p hp pp l l' => by
      rw [f1 p l']; exact (h4 p hp pp l').trans_lt e
    have fle : ∀ p ∈ U, Prn p → f p ≤ p := fun p hp pp => by
      rcases lt_or_ge p x₀ with l | l
      · exact (f3 p hp pp l).le
      by_cases l' : p ≤ lh1 R x₀
      · exact (f4 p hp pp l l').le.trans l
      · exact (f2 p l').le
    have gd : Gd (· ∈ U) f := by
      refine ⟨fun p pp hp => ?_, fun p p' pp pp' hp hp' l => ?_⟩
      · by_cases l' : p ≤ lh1 R x₀
        · rw [f1 p l']; exact h1.pr p pp ⟨hp, l'⟩
        · rwa [f2 p l']
      · by_cases l' : p' ≤ lh1 R x₀
        · rw [f1 p (l.le.trans l'), f1 p' l']; exact h1.lt p p' pp pp' ⟨hp, l.le.trans l'⟩ ⟨hp', l'⟩ l
        · rw [f2 p' l']; exact (fle p hp pp).trans_lt l
    have cv : Cv R U f := cv_of_le B hU gd fle fun r rU pr ne d dU row => by
      have rx : x₀ ≤ r := not_lt.1 fun l => ne (f3 r rU pr l)
      have re : r ≤ lh1 R x₀ := by by_contra l; exact ne (f2 r l)
      have rl := re.trans_lt (B.bd x₀ px xl).2
      have ee := B.end_le px xl pr rx re
      have ld := (B.row_add pr rl).1 row
      have hu : Ls (fun p => p ∈ U ∧ p ≤ lh1 R x₀) d := fun p hp =>
        ⟨(hU.tc _ dU).right p hp, ((pt_le hp).trans ld).trans ((B.w_le pr rl).trans ee)⟩
      rw [f1 r re, hat_congr (g := φ) fun p hp => f1 p (hu p hp).2]
      refine (B.row_add (h1.pr r pr ⟨rU, re⟩) ((f1 r re ▸ f4 r rU pr rx re).trans xl)).2 ?_
      exact (hat_mono h1 hu ((ls_w B hU rU pr rl).mono fun p _ _ h => ⟨h.1, h.2.trans ee⟩) ld).trans (h6 r rU pr rx re)
    exact (f4 x₀ xU px le_rfl xe).ne (hU.fix f cv fle x₀ xU px)
  · let f : O → O := fun p => if p = x₀ then q else p
    have f1 : f x₀ = q := if_pos rfl
    have f2 : ∀ p, p ≠ x₀ → f p = p := fun p h => if_neg h
    have fle : ∀ p ∈ U, Prn p → f p ≤ p := fun p _ _ => by
      by_cases l : p = x₀
      · rw [l, f1]; exact qx.le
      · exact (f2 p l).le
    have gd : Gd (· ∈ U) f := by
      refine ⟨fun p pp _ => ?_, fun p p' _ _ hp _ l => ?_⟩
      · by_cases l : p = x₀
        · rwa [l, f1]
        · rwa [f2 p l]
      · by_cases l' : p' = x₀
        · subst l'; rw [f1, f2 p l.ne]; exact low p hp l
        · rw [f2 p' l']; exact (fle p hp ‹_›).trans_lt l
    have cv : Cv R U f := cv_of_le B hU gd fle fun r rU pr ne d dU row => by
      obtain rfl : r = x₀ := by by_contra l; exact ne (f2 r l)
      rw [f1]
      have hd : hat f d ≤ d := by
        conv_rhs => rw [← hat_id d]
        exact hat_le_hat fun p hp => fle p ((hU.tc _ dU).right p hp) (pt_heads d p hp)
      have := B.tr ((B.row_iff pq ql).2 ⟨qx.le, e⟩) row
      exact B.bet this le_self_add (add_le_add qx.le hd)
    exact (f1 ▸ hU.fix f cv fle x₀ xU px).not_lt qx

/-! ### One step -/

/-- The class of `x` and the bound below it. -/
noncomputable def bb (F : Frame) (N : ℕ) (R : Rows) (m j : ℕ) (c : O) (g : O → O) (x : O) : O :=
  cls R (V F N R m (j + 1)) (V F N R (m + 1) j c g) x

noncomputable def ss (F : Frame) (N : ℕ) (R : Rows) (m j : ℕ) (c : O) (g : O → O) (x : O) : O :=
  sp R (V F N R m (j + 1)) c (V F N R (m + 1) j c g) x

lemma V_nn (h : c < x) : V F N R (m + 1) j c g x = nn F N j (bb F N R m j c g x) (ss F N R m j c g x) := V_high h

/-- What is known of the value of `x > c`. -/
structure Inf (F : Frame) (N : ℕ) (R : Rows) (m j : ℕ) (c : O) (g : O → O) (x : O) (U : Finset O) : Prop where
  cl : Cl F N j (bb F N R m j c g x)
  hs : ss F N R m j c g x < F.Ω (j + 1)
  ch : Ch F N j (bb F N R m j c g x) (ss F N R m j c g x)
  ub : ∀ q, c < q → q < x → Prn q → bb F N R m j c g x ≤ bb F N R m j c g q → V F N R (m + 1) j c g q ≤ ss F N R m j c g x
  att : ss F N R m j c g x = 0 ∨ ∃ u ∈ U, Prn u ∧ c < u ∧ u < x ∧ bb F N R m j c g x ≤ bb F N R m j c g u ∧
    ss F N R m j c g x = V F N R (m + 1) j c g u
  par : P F N j (bb F N R m j c g x) = 0 ∨ ∃ p ∈ U, Prn p ∧ p < x ∧ P F N j (bb F N R m j c g x) = V F N R (m + 1) j c g p

lemma Wd.child (W : Wd F N R Λ (m + 1) j c g) (px : Prn x) (cx : c < x) (dx : Dm R Λ c x)
    (fn : ∀ p < x, Prn p → Fn F N j (V F N R (m + 1) j c g p)) (gd : Gd (· < x) (V F N R (m + 1) j c g)) :
    Wd F N R Λ m (j + 1) x (V F N R (m + 1) j c g) :=
  ⟨by have := W.lev; omega, .inr ⟨px, dx.1, by omega⟩, gd, fun p pp l => (fn p l pp).hi, W.cap x px dx.1 cx dx.2⟩

lemma theta_small (hj : j < N) (h1 : 1 ≤ j) {a : O} (ha : a ≤ F.Ω j) :
    1 < theta F.Ω N j a ∧ theta F.Ω N j a < F.Ω (j + 1) := by
  refine ⟨?_, theta_lt_of_lt hj F.ladder (ha.trans_lt (F.ladder.lt_succ j))⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (one_lt_Ω F k).trans_le (Omega_le_theta hj F.ladder)

lemma fn_theta (hj : j < N) {a : O} (h : 1 < theta F.Ω N j a ∧ theta F.Ω N j a < F.Ω (j + 1)) : Fn F N j (theta F.Ω N j a) :=
  ⟨Omega_le_theta hj F.ladder, h.2, h.1, ⟨zero_lt_one.trans h.1, theta_principal hj F.ladder⟩, G_self hj h.1 h.2⟩

lemma theta_low (hj : j < N) (h1 : 1 ≤ j) {a b : O} (ha : a < F.Ω j) (hb : b ≤ F.Ω j) (l : a < b) :
    theta F.Ω N j a < theta F.Ω N j b :=
  theta_lt_theta hj l (theta_small hj h1 hb).2 (.lowΩ ha) (theta_small hj h1 ha.le).2

/-- The anchor lies below all `nn`. -/
lemma theta_mid (h1 : 1 ≤ j) {b s : O} (hb : Cl F N j b) (hs : s < F.Ω (j + 1)) : theta F.Ω N j (F.Ω j) < nn F N j b s := by
  have hj : j < N := by have := hb.lev; omega
  have l : F.Ω j < ag F N j b s := (F.ladder.lt_succ j).trans_le (by rw [ag, add_assoc]; exact le_self_add)
  refine theta_lt_theta hj l (hb.nn_lt hs) ?_ (theta_small hj h1 le_rfl).2
  have := Hull.self (Ω := F.Ω) (n := N) (m := j) (H := theta F.Ω N) (g := theta F.Ω N j) (β := nn F N j b s)
    ((F.ladder.pos j).trans l) (.lowΩ (F.ladder.pos j))
  rwa [theta_zero hj F.ladder] at this

theorem step (B : Bs R Λ) (hf : Pfine F N R Λ m) (hd : Pgd F N R Λ m) (hg : Pgg F N R Λ m) (hc : Pcov F N R Λ m)
    (W : Wd F N R Λ (m + 1) j c g) : ∀ x, Prn x → Dm R Λ c x → Fn F N j (V F N R (m + 1) j c g x) ∧
      (∀ p < x, Prn p → V F N R (m + 1) j c g p < V F N R (m + 1) j c g x) ∧
      (c < x → ∀ U, Mn R U → (c = 0 ∨ c ∈ U) → x ∈ U → Inf F N R m j c g x U) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro px dx
    have hj : j < N := by have := W.lev; omega
    have j1 : x ≤ c → 1 ≤ j := fun l => by
      rcases W.cc with h | h
      · rw [h] at l; exact absurd px.1 l.not_gt
      · exact h.2.2
    rcases lt_trichotomy x c with xc | rfl | cx
    · have gx := W.lt x px xc
      refine ⟨?_, fun p l pp => ?_, fun h => absurd h xc.not_gt⟩
      · rw [V_low xc]; exact fn_theta hj (theta_small hj (j1 xc.le) gx.le)
      · rw [V_low xc, V_low (l.trans xc)]
        exact theta_low hj (j1 xc.le) (W.lt p pp (l.trans xc)) gx.le (W.gd.lt p x pp px (l.trans xc) xc l)
    · refine ⟨?_, fun p l pp => ?_, fun h => absurd h (lt_irrefl _)⟩
      · rw [V_mid]; exact fn_theta hj (theta_small hj (j1 le_rfl) le_rfl)
      · rw [V_mid, V_low l]; exact theta_low hj (j1 le_rfl) (W.lt p pp l) le_rfl (W.lt p pp l)
    have dd : ∀ {p}, p ≤ x → Dm R Λ c p := fun l => Wd.dm_down dx l
    have fn : ∀ p < x, Prn p → Fn F N j (V F N R (m + 1) j c g p) := fun p l pp => (ih p l pp (dd l.le)).1
    have mo : ∀ p q, Prn p → Prn q → p < q → q < x → V F N R (m + 1) j c g p < V F N R (m + 1) j c g q :=
      fun p q pp pq l l' => (ih q l' pq (dd l'.le)).2.1 p l pp
    have gd : ∀ y ≤ x, Gd (· < y) (V F N R (m + 1) j c g) := fun y hy =>
      ⟨fun p pp l => (fn p (l.trans_le hy) pp).pr, fun p q pp pq _ l' l => mo p q pp pq l (l'.trans_le hy)⟩
    have ch : ∀ y, c < y → y ≤ x → Prn y → Wd F N R Λ m (j + 1) y (V F N R (m + 1) j c g) := fun y cy yx py =>
      W.child py cy (dd yx) (fun p l pp => fn p (l.trans_le yx) pp) (gd y yx)
    have Wx := ch x cx le_rfl px
    have info : ∀ U, Mn R U → (c = 0 ∨ c ∈ U) → x ∈ U → Inf F N R m j c g x U := by
      intro U hU cU xU
      have lw := ls_w B hU xU px dx.1
      have dw : ∀ p ∈ pt (w R x), Dm R Λ x p := fun p hp =>
        ⟨(lw p hp).2.trans_lt (B.bd x px dx.1).2, .inr (lw p hp).2⟩
      have Gx := hd (j + 1) x _ Wx
      have fx : ∀ p ∈ pt (w R x), Fn F N (j + 1) (V F N R m (j + 1) x (V F N R (m + 1) j c g) p) := fun p hp =>
        hf (j + 1) x _ Wx p (pt_heads _ p hp) (dw p hp)
      obtain ⟨q, hq, gq⟩ := G_hat (F := F) (N := N) (i := j) (Z := fun q => q = 0 ∨ ∃ p ∈ U, Prn p ∧ p < x ∧ q = V F N R (m + 1) j c g p)
        Gx dw (.inl rfl) fun p hp => hg (j + 1) x _ Wx U hU (.inr xU) j (by omega) _ (.inl rfl)
          (fun p hp pp l => ⟨_, .inr ⟨p, hp, pp, l, rfl⟩, (fn p l pp).self⟩) p (lw p hp).1 (pt_heads _ p hp) (dw p hp)
      have eq := P_eq gq
      have cl : Cl F N j (bb F N R m j c g x) := by
        refine ⟨?_, hat_lt_of (prin_Ω F _) fun p hp => (fx p hp).hi, by have := W.lev; omega, ?_⟩
        · exact ls_hat Gx dw fun p hp => (fx p hp).lo
        · change G F N j (P F N j (hat _ _)) _
          rw [eq]; exact gq
      -- the points with a class at least as great
      have sat : ∀ q, c < q → q < x → Prn q → bb F N R m j c g x ≤ bb F N R m j c g q →
          ∃ u ∈ U, Prn u ∧ c < u ∧ q ≤ u ∧ u < x ∧ bb F N R m j c g x ≤ bb F N R m j c g u := by
        intro q cq qx pq hb
        obtain ⟨x₀, h₀, hmin⟩ := Finset.exists_min_image (U.filter (q ≤ ·)) id ⟨x, Finset.mem_filter.2 ⟨xU, qx.le⟩⟩
        obtain ⟨xU₀, qx₀⟩ := Finset.mem_filter.1 h₀
        have gap : ∀ u ∈ U, q ≤ u → x₀ ≤ u := fun u hu l => hmin u (Finset.mem_filter.2 ⟨hu, l⟩)
        have xx : x₀ ≤ x := gap x xU qx.le
        have px₀ : Prn x₀ := by
          have hq : ∃ p ∈ pt x₀, q ≤ p := by
            by_contra no
            push Not at no
            have : hat id x₀ < q := hat_lt_of pq no
            rw [hat_id] at this; exact this.not_ge qx₀
          obtain ⟨p, hp, l⟩ := hq
          rw [le_antisymm (gap p (hU.tc x₀ xU₀ p hp) l) (pt_le hp)]; exact pt_heads _ p hp
        rcases qx₀.eq_or_lt with rfl | l
        · exact ⟨q, xU₀, pq, cq, le_rfl, qx, hb⟩
        have := no_gap B hc hU xU₀ px₀ (xx.trans_lt dx.1) pq l gap (ch x₀ (cq.trans l) xx px₀) (ch q cq qx.le pq)
        have lt : bb F N R m j c g q < bb F N R m j c g x₀ := this
        rcases xx.eq_or_lt with rfl | xx
        · exact absurd lt hb.not_gt
        · exact ⟨x₀, xU₀, px₀, cq.trans l, l.le, xx, hb.trans lt.le⟩
      have par : P F N j (bb F N R m j c g x) = 0 ∨ ∃ p ∈ U, Prn p ∧ p < x ∧
          P F N j (bb F N R m j c g x) = V F N R (m + 1) j c g p := by
        change P F N j (hat _ _) = 0 ∨ ∃ p ∈ U, Prn p ∧ p < x ∧ P F N j (hat _ _) = _
        rw [eq]; exact hq
      by_cases ne : (U.filter fun u => Prn u ∧ c < u ∧ u < x ∧ bb F N R m j c g x ≤ bb F N R m j c g u).Nonempty
      · obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ id ne
        obtain ⟨uU, pu, cu, ux, bu⟩ := Finset.mem_filter.1 hu
        have gr : IsGreatest {v | ∃ q, c < q ∧ q < x ∧ Prn q ∧ bb F N R m j c g x ≤ bb F N R m j c g q ∧ v = V F N R (m + 1) j c g q}
            (V F N R (m + 1) j c g u) := by
          refine ⟨⟨u, cu, ux, pu, bu, rfl⟩, ?_⟩
          rintro _ ⟨q, cq, qx, pq, hb, rfl⟩
          obtain ⟨u', h1, h2, h3, h4, h5, h6⟩ := sat q cq qx pq hb
          have := h4.trans (hmax u' (Finset.mem_filter.2 ⟨h1, h2, h3, h5, h6⟩))
          rcases this.eq_or_lt with rfl | l
          · exact le_rfl
          · exact (mo q u pq pu l ux).le
        have es : ss F N R m j c g x = V F N R (m + 1) j c g u := gr.csSup_eq
        have iu := (ih u ux pu (dd ux.le)).2.2 cu
        obtain ⟨U', hU', uU', cU'⟩ : ∃ U', Mn R U' ∧ u ∈ U' ∧ (c = 0 ∨ c ∈ U') := ⟨U, hU, uU, cU⟩
        have iu := iu U' hU' cU' uU'
        refine ⟨cl, by rw [es]; exact (fn u ux pu).hi, ?_, fun q cq qx pq hb => ?_, .inr ⟨u, uU, pu, cu, ux, bu, es⟩, par⟩
        · rw [es, V_nn cu]; exact .nn bu iu.cl iu.hs iu.ch
        · rw [es]; exact gr.2 ⟨q, cq, qx, pq, hb, rfl⟩
      · have em : ∀ q, c < q → q < x → Prn q → ¬ bb F N R m j c g x ≤ bb F N R m j c g q := fun q cq qx pq hb => by
          obtain ⟨u', h1, h2, h3, h4, h5, h6⟩ := sat q cq qx pq hb
          exact ne ⟨u', Finset.mem_filter.2 ⟨h1, h2, h3, h5, h6⟩⟩
        have es : ss F N R m j c g x = 0 := by
          have : {v | ∃ q, c < q ∧ q < x ∧ Prn q ∧ bb F N R m j c g x ≤ bb F N R m j c g q ∧ v = V F N R (m + 1) j c g q} = ∅ :=
            Set.eq_empty_of_forall_notMem fun v ⟨q, h1, h2, h3, h4, _⟩ => em q h1 h2 h3 h4
          change sSup {v | ∃ q, c < q ∧ q < x ∧ Prn q ∧ bb F N R m j c g x ≤ bb F N R m j c g q ∧ v = V F N R (m + 1) j c g q} = 0
          rw [this, csSup_empty]; rfl
        refine ⟨cl, by rw [es]; exact F.ladder.pos _, by rw [es]; exact .zero _, fun q cq qx pq hb => absurd hb (em q cq qx pq),
          .inl es, par⟩
    obtain ⟨U₁, u1, u2⟩ := B.core x dx.1
    obtain ⟨U, hU, cU, xU⟩ : ∃ U, Mn R U ∧ (c = 0 ∨ c ∈ U) ∧ x ∈ U := by
      rcases W.cc with h | h
      · exact ⟨U₁, u1, .inl h, u2⟩
      · obtain ⟨U₂, v1, v2⟩ := B.core c h.2.1
        exact ⟨U₁ ∪ U₂, u1.union v1, .inr (Finset.mem_union_right _ v2), Finset.mem_union_left _ u2⟩
    have I := info U hU cU xU
    refine ⟨?_, ?_, fun _ => info⟩
    · rw [V_nn cx]; exact fn_theta hj ⟨I.cl.one_lt_nn I.hs, I.cl.nn_lt I.hs⟩
    · intro p
      induction p using WellFoundedLT.induction with
      | ind p ihp =>
        intro l pp
        rcases lt_trichotomy p c with pc | rfl | cp
        · have j1 : 1 ≤ j := by
            rcases W.cc with h | h
            · rw [h] at pc; exact absurd pc not_lt_zero
            · exact h.2.2
          rw [V_low pc, V_nn cx]
          exact (theta_low hj j1 (W.lt p pp pc) le_rfl (W.lt p pp pc)).trans (theta_mid j1 I.cl I.hs)
        · have j1 : 1 ≤ j := by
            rcases W.cc with h | h
            · exact absurd pp.1 (by rw [h]; exact lt_irrefl _)
            · exact h.2.2
          rw [V_mid, V_nn cx]; exact theta_mid j1 I.cl I.hs
        · rcases lt_or_ge (bb F N R m j c g p) (bb F N R m j c g x) with lb | lb
          · obtain ⟨U₂, v1, v2⟩ := B.core p (l.trans dx.1)
            have J := (ih p l pp (dd l.le)).2.2 cp (U ∪ U₂) (hU.union v1) (cU.imp_right fun h => Finset.mem_union_left _ h)
              (Finset.mem_union_right _ v2)
            have pos : 0 < V F N R (m + 1) j c g x := by rw [V_nn cx]; exact (I.cl.nn_prin _).1
            rw [V_nn cp]
            have a1 : ss F N R m j c g p < V F N R (m + 1) j c g x := by
              rcases J.att with h | ⟨u, _, pu, _, up, _, h⟩
              · rw [h]; exact pos
              · rw [h]; exact ihp u up (up.trans l) pu
            have a2 : P F N j (bb F N R m j c g p) < V F N R (m + 1) j c g x := by
              rcases J.par with h | ⟨u, _, pu, up, h⟩
              · rw [h]; exact pos
              · rw [h]; exact ihp u up (up.trans l) pu
            rw [V_nn cx] at a1 a2 ⊢
            exact nn_lt_of_lt J.cl I.cl J.hs I.hs lb a1 a2
          · have := I.ub p cp l pp lb
            rw [V_nn cx]; exact this.trans_lt (I.cl.s_lt_nn I.hs)

end LogicUnity.CrossRepo.RoadCompensOne
