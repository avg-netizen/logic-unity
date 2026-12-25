import LogicUnity.CrossRepo.RoadCompensOneMin
import LogicUnity.CrossRepo.RoadCompensOneTheta

/-!
# The value of an ordinal by the value of its reach

`V F N R m j c g` gives letters of level `j` to the principal ordinals `x`:

* `x < c`: `ϑ_j(g x)`; `x = c`: `ϑ_j(Ω_j)`;
* `x > c`: `nn j b s`. Here `b = cls … x` is the value of the reach `w x` of `x`, computed one level higher with `x` in
  the place of `c` and the values at this level for the ordinals below `x`; `s` is the supremum of the values of all `q`
  between `c` and `x` whose `b` is not smaller.

`m` bounds the length of chains of `<₁` above `c` (`Cap`). This file has the definition and its equations.
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical OriginalProblems.Patterns
open Wilken2021 (theta theta_principal Omega_le_theta theta_lt_theta theta_lt_of_lt theta_zero lt_theta T Hull)
open ConeWilkenCompare (Frame Param)
open RnWilken2007SkolemHull (lh1 rowOne_iff_le_lh1 rowOne_lh1 le_lh1)
open RnKappaIndex (BoundedReach)
open RnAdditiveComponents (addR1_laws)
open DotBuchholzWilken (sumL Desc Heads head_le_sumL sumL_lt_of)

local notation "Prn" => DotBuchholzWilken.Principal

variable {F : Frame} {N m j : ℕ} {R : Rows} {Λ : O} {c x y p q r d : O} {g g' h h' : O → O}

/-- The length of the reach. -/
noncomputable def w (R : Rows) (x : O) : O := lh1 R x - x

/-- The value of the reach. -/
noncomputable def cls (R : Rows) (W : O → (O → O) → O → O) (h : O → O) (x : O) : O := hat (W x h) (w R x)

/-- The supremum of the values between `c` and `x` with a reach at least as great. -/
noncomputable def sp (R : Rows) (W : O → (O → O) → O → O) (c : O) (h : O → O) (x : O) : O :=
  sSup {v | ∃ q, c < q ∧ q < x ∧ Prn q ∧ cls R W h x ≤ cls R W h q ∧ v = h q}

noncomputable def V (F : Frame) (N : ℕ) (R : Rows) : ℕ → ℕ → O → (O → O) → O → O
  | 0, j, c, g => fun x => if x < c then theta F.Ω N j (g x) else if x = c then theta F.Ω N j (F.Ω j) else 0
  | m + 1, j, c, g => Ordinal.lt_wf.fix (C := fun _ => O) fun x ih =>
      if x < c then theta F.Ω N j (g x) else if x = c then theta F.Ω N j (F.Ω j) else
        nn F N j (cls R (V F N R m (j + 1)) (fun y => if l : y < x then ih y l else 0) x)
          (sp R (V F N R m (j + 1)) c (fun y => if l : y < x then ih y l else 0) x)

lemma V_low (h : x < c) : V F N R m j c g x = theta F.Ω N j (g x) := by
  cases m with
  | zero => simp [V, h]
  | succ m => rw [V, WellFounded.fix_eq, if_pos h]

lemma V_mid : V F N R m j c g c = theta F.Ω N j (F.Ω j) := by
  cases m with
  | zero => simp [V]
  | succ m => rw [V, WellFounded.fix_eq, if_neg (lt_irrefl c), if_pos rfl]

lemma V_congr (h : ∀ p < c, g p = g' p) : V F N R m j c g = V F N R m j c g' := by
  funext x
  cases m with
  | zero =>
    by_cases hx : x < c
    · simp [V, hx, h x hx]
    · simp [V, hx]
  | succ m =>
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx : x < c
      · rw [V_low hx, V_low hx, h x hx]
      rw [V, V, WellFounded.fix_eq, WellFounded.fix_eq, if_neg hx, if_neg hx]
      have e : (fun y => if l : y < x then V F N R (m + 1) j c g y else 0) = fun y => if l : y < x then V F N R (m + 1) j c g' y else 0 := by
        funext y; split
        · exact ih y ‹_›
        · rfl
      simp only [V] at e
      rw [e]

lemma cls_congr (h' : ∀ p < x, g p = g' p) : cls R (V F N R m j) g x = cls R (V F N R m j) g' x := by
  unfold cls; rw [V_congr h']

lemma sp_congr (e : ∀ p < x, g p = g' p) : sp R (V F N R m j) c g x = sp R (V F N R m j) c g' x := by
  unfold sp
  congr 1
  ext v
  refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun qx => and_congr_right fun _ => ?_
  rw [cls_congr e, cls_congr fun p hp => e p (hp.trans qx), e q qx]

/-- The equation for `x > c`. -/
lemma V_high (h : c < x) : V F N R (m + 1) j c g x = nn F N j (cls R (V F N R m (j + 1)) (V F N R (m + 1) j c g) x)
    (sp R (V F N R m (j + 1)) c (V F N R (m + 1) j c g) x) := by
  conv_lhs => rw [V, WellFounded.fix_eq, if_neg h.not_gt, if_neg h.ne']
  have e : ∀ y < x, (fun y => if l : y < x then V F N R (m + 1) j c g y else 0) y = V F N R (m + 1) j c g y := fun y l => dif_pos l
  simp only [V] at e ⊢
  rw [cls_congr e, sp_congr e]

/-! ### Reaches below `Λ` -/

/-- All reaches from below `Λ` end below `Λ`, and the least sets cover `Λ`. -/
structure Bs (R : Rows) (Λ : O) : Prop where
  hR : presents (· ≤ 1) true R
  bd : ∀ p, Prn p → p < Λ → BoundedReach (R 1) p ∧ lh1 R p < Λ
  core : ∀ x < Λ, ∃ U, Mn R U ∧ x ∈ U

namespace Bs
variable (B : Bs R Λ)
include B

lemma refl (x : O) : R 1 x x := (addR1_laws B.hR).refl x
lemma le (h : R 1 x y) : x ≤ y := (addR1_laws B.hR).le h
lemma tr (h1 : R 1 x y) (h2 : R 1 y r) : R 1 x r := (addR1_laws B.hR).trans h1 h2
lemma bet (h : R 1 x r) (h1 : x ≤ y) (h2 : y ≤ r) : R 1 x y := (addR1_laws B.hR).between h h1 h2

variable (pp : Prn p) (pl : p < Λ)
include pp pl

lemma row_end : R 1 p (lh1 R p) := rowOne_lh1 B.hR (B.bd p pp pl).1
lemma le_end : p ≤ lh1 R p := B.le (B.row_end pp pl)
lemma add_w : p + w R p = lh1 R p := Ordinal.add_sub_cancel_of_le (B.le_end pp pl)
lemma row_iff : R 1 p y ↔ p ≤ y ∧ y ≤ lh1 R p := rowOne_iff_le_lh1 B.hR (B.bd p pp pl).1

lemma row_add : R 1 p (p + d) ↔ d ≤ w R p := by
  rw [B.row_iff pp pl, ← B.add_w pp pl, add_le_add_iff_left]; exact ⟨fun h => h.2, fun h => ⟨le_self_add, h⟩⟩

lemma end_le (px : Prn x) (h1 : p ≤ x) (h2 : x ≤ lh1 R p) : lh1 R x ≤ lh1 R p :=
  ((B.row_iff pp pl).1 (B.tr ((B.row_iff pp pl).2 ⟨h1, h2⟩) (B.row_end px (h2.trans_lt (B.bd p pp pl).2)))).2

lemma le_w (px : Prn x) (h1 : p < x) (h2 : x ≤ lh1 R p) : x ≤ w R p := by
  by_contra no
  rw [not_le] at no
  exact (px.2 h1 no).not_ge ((B.add_w pp pl).trans_ge h2)

lemma w_le : w R p ≤ lh1 R p := by rw [← B.add_w pp pl]; exact le_add_self

end Bs

/-- Chains above `c` have length at most `m`. For `c = 0` they start anywhere. -/
def Cap (R : Rows) (Λ : O) : ℕ → O → Prop
  | 0, c => ∀ x, Prn x → x < Λ → c < x → ¬ (c = 0 ∨ x ≤ lh1 R c)
  | m + 1, c => ∀ x, Prn x → x < Λ → c < x → (c = 0 ∨ x ≤ lh1 R c) → Cap R Λ m x

/-- The domain. -/
def Dm (R : Rows) (Λ c x : O) : Prop := x < Λ ∧ (c = 0 ∨ x ≤ lh1 R c)

/-- Admissible data. -/
structure Wd (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m j : ℕ) (c : O) (g : O → O) : Prop where
  lev : j + m < N
  cc : c = 0 ∨ (Prn c ∧ c < Λ ∧ 1 ≤ j)
  gd : Gd (· < c) g
  lt : ∀ p, Prn p → p < c → g p < F.Ω j
  cap : Cap R Λ m c

namespace Wd
variable (W : Wd F N R Λ m j c g)
include W

lemma cap' (px : Prn x) (cx : c < x) (dx : Dm R Λ c x) : ∃ k, m = k + 1 ∧ Cap R Λ k x := by
  cases m with
  | zero => exact absurd dx.2 (W.cap x px dx.1 cx)
  | succ m => exact ⟨m, rfl, W.cap x px dx.1 cx dx.2⟩

omit W in
lemma dm_down (dx : Dm R Λ c x) (l : y ≤ x) : Dm R Λ c y := ⟨l.trans_lt dx.1, dx.2.imp_right l.trans⟩

lemma c_lt (B : Bs R Λ) : c = 0 ∨ Dm R Λ c c := W.cc.imp_right fun h => ⟨h.2.1, .inr (B.le_end h.1 h.2.1)⟩

lemma dm_end (B : Bs R Λ) (px : Prn x) (cx : c ≤ x) (dx : Dm R Λ c x) (l : y ≤ lh1 R x) : Dm R Λ c y := by
  refine ⟨l.trans_lt (B.bd x px dx.1).2, ?_⟩
  rcases W.cc with h | h
  · exact .inl h
  · rcases dx.2 with h' | h'
    · exact .inl h'
    · exact .inr (l.trans (B.end_le h.1 h.2.1 px cx h'))

end Wd

end LogicUnity.CrossRepo.RoadCompensOne
