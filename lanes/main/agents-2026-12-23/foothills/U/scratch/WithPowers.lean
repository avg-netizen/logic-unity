import Minimal
import LogicUnity.CrossRepo.RoadFoothillsComplete

/-!
# A list for order, sums, `ω ^ x` and resemblance of order 1

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

`Order1` is the list `Base` of region S with five short laws for `≤₁`: reflexive, contained in `≤`,
transitive, `r x y` for `x ≤ y ≤ z` if `r x z`, and `ω ^ x = x` if `r x y` for some `y > x`.
`Pw` is the relation `z = ω ^ x + y`; `ResP Pw R` says that `R` is the relation `≤₁` over it.

* `closed_exact`: every finite set of ordinals that is closed under the parts of normal forms, with any
  relation that has the five laws, has an exact copy among the ordinals with their `≤₁`.
* `complete1`, `complete1_iff`: a statement without quantifiers in `0`, `+`, `ω ^ x`, `<`, `≤₁` is true
  for all ordinals iff it holds in every structure with the list. Copying is not in the list.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsPowers
open Ordinal RoadFoothillBase.Jump RoadFoothillBase.Region RoadFoothillsMinimal
open RoadFoothillsCalculus

/-- The base: `z = ω ^ x + y`. -/
def Pw (x y z : Ordinal.{0}) : Prop := z = ω ^ x + y

/-- What is left after the first summand of the normal form. -/
noncomputable def rest (x : Ordinal.{0}) : Ordinal.{0} := x - ω ^ log ω x

theorem split {x : Ordinal.{0}} (h : x ≠ 0) : x = ω ^ log ω x + rest x :=
  (Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h)).symm

theorem rest_lt {x : Ordinal.{0}} (h : x ≠ 0) : rest x < x := RoadFoothillsComplete.sub_first_lt h

theorem log_le (x : Ordinal.{0}) : log ω x ≤ x := log_le_self ω x

theorem log_fix {x : Ordinal.{0}} (h : log ω x = x) (h0 : x ≠ 0) : ω ^ x = x := by
  refine le_antisymm ?_ (right_le_opow x one_lt_omega0)
  have := opow_log_le_self ω h0
  rwa [h] at this

theorem fix_log {x : Ordinal.{0}} (h : ω ^ x = x) : log ω x = x := by
  conv_lhs => rw [← h]
  exact log_opow one_lt_omega0 x

theorem fix_rest {x : Ordinal.{0}} (h : ω ^ x = x) : rest x = 0 := by
  rw [rest, fix_log h, h, Ordinal.sub_self]

theorem fix_ne {x : Ordinal.{0}} (h : ω ^ x = x) : x ≠ 0 := by
  rintro rfl; simp at h

theorem lt_pow_log (x : Ordinal.{0}) : x < ω ^ (log ω x + 1) := by
  have := lt_opow_succ_log_self one_lt_omega0 x
  simpa using this

/-- Points with a proper `≤₁`-successor are fixed points. -/
theorem res_fix {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP Pw R) {x y : Ordinal.{0}} (k : R x y) (l : x < y) :
    ω ^ x = x := by
  have h0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨w, -, w2, -⟩ := ((h _ _).1 k).2 Unit (fun _ => 0) fun _ => l
    exact absurd (w2 ()) (by simp)
  by_contra hn
  have h1 : log ω x < x := lt_of_le_of_ne (log_le x) fun e => hn (log_fix e h0)
  have h2 := rest_lt h0
  obtain ⟨w, w1, w2, w3⟩ := ((h _ _).1 k).2 (Fin 3) ![log ω x, rest x, x] (by
    intro i; fin_cases i
    exacts [h1.trans l, h2.trans l, l])
  have h3 : Pw (w 0) (w 1) (w 2) := (w1.2.1 0 1 2).1 (split h0)
  have e0 : w 0 = log ω x := w3 0 h1
  have e1 : w 1 = rest x := w3 1 h2
  rw [Pw, e0, e1, ← split h0] at h3
  exact (w2 2).ne h3

/-! ### Maps given by the places of the fixed points -/

section closed
variable (E : Finset Ordinal.{0})

/-- `F` commutes with normal forms on `E` and keeps the order of the fixed points. -/
structure Good (F : Ordinal.{0} → Ordinal.{0}) : Prop where
  zero : F 0 = 0
  step : ∀ x ∈ E, x ≠ 0 → F x = ω ^ F (log ω x) + F (rest x)
  fix : ∀ x ∈ E, ∀ y ∈ E, ω ^ x = x → ω ^ y = y → x < y → F x < F y

variable {E}
variable (E0 : 0 ∈ E) (El : ∀ x ∈ E, x ≠ 0 → log ω x ∈ E) (Er : ∀ x ∈ E, x ≠ 0 → rest x ∈ E)
variable {F : Ordinal.{0} → Ordinal.{0}} (hF : Good E F)

include hF in
theorem Good.pow {x : Ordinal.{0}} (hx : x ∈ E) (h : ω ^ x = x) : ω ^ F x = F x := by
  have := hF.step x hx (fix_ne h)
  rw [fix_log h, fix_rest h, hF.zero, add_zero] at this
  exact this.symm

include El Er hF in
/-- Below `ω ^ c`, if the order is kept below `c`. -/
theorem Good.below {c : Ordinal.{0}} (hc : ∀ x ∈ E, x < c → F x < F c) :
    ∀ x : Ordinal.{0}, x ∈ E → x < ω ^ c → F x < ω ^ F c := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro hx hlt
    by_cases h0 : x = 0
    · rw [h0, hF.zero]; exact opow_pos _ omega0_pos
    have h1 : log ω x < c := (lt_opow_iff_log_lt one_lt_omega0 h0).1 hlt
    rw [hF.step x hx h0]
    refine isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).2 (hc _ (El x hx h0) h1)) ?_
    exact ih _ (rest_lt h0) (Er x hx h0) ((rest_lt h0).trans hlt)

include El Er hF in
theorem Good.mono : ∀ y : Ordinal.{0}, y ∈ E → ∀ x ∈ E, x < y → F x < F y := by
  intro y
  induction y using WellFoundedLT.induction with
  | _ y ihy =>
    intro hy x hx hxy
    have y0 : y ≠ 0 := (bot_le.trans_lt hxy).ne'
    by_cases hfy : ω ^ y = y
    · -- a fixed point above
      revert hxy hx
      induction x using WellFoundedLT.induction with
      | _ x ihx =>
        intro hx hxy
        by_cases x0 : x = 0
        · rw [x0, hF.zero, ← hF.pow hy hfy]; exact opow_pos _ omega0_pos
        by_cases hfx : ω ^ x = x
        · exact hF.fix x hx y hy hfx hfy hxy
        have h1 : log ω x < x := lt_of_le_of_ne (log_le x) fun e => hfx (log_fix e x0)
        have h2 := rest_lt x0
        rw [hF.step x hx x0]
        have k1 := ihx _ h1 (El x hx x0) (h1.trans hxy)
        have k2 := ihx _ h2 (Er x hx x0) (h2.trans hxy)
        rw [← hF.pow hy hfy] at k2 ⊢
        exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).2 k1) k2
    · have h1 : log ω y < y := lt_of_le_of_ne (log_le y) fun e => hfy (log_fix e y0)
      have h2 := rest_lt y0
      by_cases x0 : x = 0
      · rw [x0, hF.zero, hF.step y hy y0]; exact lt_of_lt_of_le (opow_pos _ omega0_pos) le_self_add
      rcases (log_mono_right ω hxy.le).lt_or_eq with k | k
      · have := hF.below El Er (c := log ω y) (fun z hz hzc => ihy _ h1 (El y hy y0) z hz hzc) x hx
          ((lt_opow_iff_log_lt one_lt_omega0 x0).2 k)
        rw [hF.step y hy y0]
        exact this.trans_le le_self_add
      · have h3 : rest x < rest y := by
          have : ω ^ log ω x + rest x < ω ^ log ω y + rest y := by rwa [← split x0, ← split y0]
          rw [k] at this
          exact (add_lt_add_iff_left _).1 this
        rw [hF.step y hy y0, hF.step x hx x0, k]
        exact (add_lt_add_iff_left _).2 (ihy _ h2 (Er y hy y0) _ (Er x hx x0) h3)

include hF in
theorem Good.power {x y : Ordinal.{0}} (hy : y ∈ E) (h : ω ^ x = y) : ω ^ F x = F y := by
  have y0 : y ≠ 0 := h ▸ (opow_pos x omega0_pos).ne'
  have e : log ω y = x := by rw [← h]; exact log_opow one_lt_omega0 x
  have e' : rest y = 0 := by rw [rest, e, h, Ordinal.sub_self]
  rw [hF.step y hy y0, e, e', hF.zero, add_zero]

include El Er hF in
theorem Good.add : ∀ x : Ordinal.{0}, x ∈ E → ∀ y ∈ E, x + y ∈ E → F x + F y = F (x + y) := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro hx y hy hz
    by_cases x0 : x = 0
    · rw [x0, hF.zero, zero_add, zero_add]
    by_cases k : y < ω ^ (log ω x + 1)
    · have z0 : x + y ≠ 0 := fun e => x0 (by have := le_self_add (a := x) (b := y); rw [e] at this; exact le_antisymm this bot_le)
      have e1 : log ω (x + y) = log ω x := by
        refine le_antisymm ?_ (log_mono_right ω le_self_add)
        have : x + y < ω ^ (log ω x + 1) := isPrincipal_add_omega0_opow _ (lt_pow_log x) k
        have := (lt_opow_iff_log_lt one_lt_omega0 z0).1 this
        exact Order.lt_add_one_iff.1 this
      have e2 : rest (x + y) = rest x + y := by
        have h1 := split z0
        rw [e1] at h1
        have h2 : x + y = ω ^ log ω x + (rest x + y) := by rw [← add_assoc, ← split x0]
        exact (add_right_inj _).1 (h1.symm.trans h2)
      have h3 := ih _ (rest_lt x0) (Er x hx x0) y hy (e2 ▸ Er _ hz z0)
      rw [hF.step _ hz z0, e1, e2, ← h3, hF.step x hx x0, add_assoc]
    · have k := not_lt.1 k
      have y0 : y ≠ 0 := ((opow_pos _ omega0_pos).trans_le k).ne'
      have k1 : log ω x < log ω y := Order.add_one_le_iff.1 ((opow_le_iff_le_log one_lt_omega0 y0).1 k)
      have e : ∀ {a b c : Ordinal.{0}}, a < ω ^ c → a + (ω ^ c + b) = ω ^ c + b := fun h => by
        rw [← add_assoc, add_omega0_opow h]
      have k2 : x < ω ^ log ω y := (lt_opow_iff_log_lt one_lt_omega0 x0).2 k1
      have h4 : x + y = y := by rw [split y0]; exact e k2
      rw [h4, hF.step y hy y0]
      exact e (hF.below El Er (fun z hz hzc => hF.mono El Er _ (El y hy y0) z hz hzc) x hx k2)

/-- Maps can be built along normal forms. -/
theorem build (y : Ordinal.{0}) (h f : Ordinal.{0} → Ordinal.{0}) : ∃ g : Ordinal.{0} → Ordinal.{0},
    (∀ x < y, g x = h x) ∧ (∀ x, y ≤ x → ω ^ x = x → g x = f x) ∧
    ∀ x, y ≤ x → ω ^ x ≠ x → x ≠ 0 → g x = ω ^ g (log ω x) + g (rest x) := by
  classical
  let G : ∀ x : Ordinal.{0}, (∀ z, z < x → Ordinal.{0}) → Ordinal.{0} := fun x ih =>
    if x < y then h x else if hx : ω ^ x = x then f x else if h0 : x = 0 then 0 else
      ω ^ ih (log ω x) (lt_of_le_of_ne (log_le x) fun e => hx (log_fix e h0)) + ih (rest x) (rest_lt h0)
  refine ⟨WellFoundedLT.fix G, fun x hx => ?_, fun x hx k => ?_, fun x hx k k0 => ?_⟩
  · rw [WellFoundedLT.fix_eq]; simp only [G, hx, if_true]
  · rw [WellFoundedLT.fix_eq]; simp only [G, not_lt.2 hx, k, if_false, dif_pos]
  · conv_lhs => rw [WellFoundedLT.fix_eq]
    simp only [G, not_lt.2 hx, k, k0, if_false, dif_neg, not_false_eq_true]

include E0 El Er in
/-- **Exact copies of closed sets.** -/
theorem closed_exact {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP Pw R) {r : E → E → Prop} (hr : Laws r)
    (hfix : ∀ x y, r x y → x < y → ω ^ x.1 = x.1) :
    ∃ F, Good E F ∧ ∀ x y : E, r x y ↔ R (F x.1) (F y.1) := by
  classical
  let 𝓕 : Set (E → Ordinal.{0}) := {f | ∃ F, Good E F ∧ ∀ x : E, f x = F x.1}
  have hm : ∀ f ∈ 𝓕, StrictMono f := by
    rintro f ⟨F, hF, e⟩ x y hxy
    rw [e, e]; exact hF.mono El Er _ y.2 _ x.2 hxy
  -- the start: fixed points go to points that reach everything
  choose k k1 k2 k3 using universal h (fun x => ω ^ x + 1)
  have kf : ∀ ξ, ω ^ k ξ = k ξ := fun ξ => by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    refine (opow_le_of_isSuccLimit omega0_ne_zero ?_).2 fun x hx => ((lt_add_one _).trans (k2 ξ x hx)).le
    refine ⟨?_, ?_⟩
    · rw [isMin_iff_eq_bot]; exact ((bot_le.trans_lt (k1 ξ))).ne'
    · intro x hx
      have h1 := hx.1
      have h2 := k2 ξ x h1
      exact hx.2 (Order.lt_add_one_iff.2 (right_le_opow x one_lt_omega0)) h2
  let c : ℕ → Ordinal.{0} := fun n => k^[n + 1] 0
  have c1 : ∀ n, c (n + 1) = k (c n) := fun n => Function.iterate_succ_apply' _ _ _
  have cm : StrictMono c := strictMono_nat_of_lt_succ fun n => by rw [c1]; exact k1 _
  have cr : ∀ n, ω ^ c n = c n ∧ ∀ β, c n ≤ β → R (c n) β := fun n => by
    cases n with
    | zero => exact ⟨kf 0, k3 0⟩
    | succ n => rw [c1]; exact ⟨kf _, k3 _⟩
  let q : Ordinal.{0} → ℕ := fun z => (E.filter (· < z)).card
  have qm : ∀ a ∈ E, ∀ b, a < b → q a < q b := fun a ha b hab =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hab⟩).2
      ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩)
  obtain ⟨F₀, a1, a2, a3⟩ := build 1 (fun _ => 0) (fun x => c (q x))
  have one_le : ∀ {x : Ordinal.{0}}, x ≠ 0 → 1 ≤ x := fun h => Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h)
  have g₀ : Good E F₀ := by
    have z : F₀ 0 = 0 := a1 0 zero_lt_one
    refine ⟨z, fun x hx x0 => ?_, fun x hx y hy fx fy hxy => ?_⟩
    · by_cases fx : ω ^ x = x
      · rw [fix_log fx, fix_rest fx, z, add_zero, a2 x (one_le x0) fx]; exact (cr _).1.symm
      · exact a3 x (one_le x0) fx x0
    · rw [a2 x (one_le (fix_ne fx)) fx, a2 y (one_le (fix_ne fy)) fy]; exact cm (qm x hx y hxy)
  suffices H : ∃ f ∈ 𝓕, (∀ z : E, f z ≤ F₀ z.1) ∧ ∀ p y, r p y ↔ R (f p) (f y) by
    obtain ⟨f, ⟨F, hF, e⟩, -, hf⟩ := H
    exact ⟨F, hF, fun x y => by rw [hf, e, e]⟩
  refine RoadFoothillsMinimal.exact hr (fun x : E => ω ^ x.1 = x.1) h 𝓕 hm ?_ ?_ (fun x : E => F₀ x.1) ⟨F₀, g₀, fun _ => rfl⟩ ?_
  · -- only fixed points reach further
    rintro f ⟨F, hF, e⟩ p y py hR
    rw [e, e] at hR
    have h1 := res_fix h hR (hF.mono El Er _ y.2 _ p.2 py)
    by_contra hn
    have p0 : p.1 ≠ 0 := by
      intro h; rw [h, hF.zero] at h1; simp at h1
    have h2 : log ω p.1 < p.1 := lt_of_le_of_ne (log_le _) fun e => hn (log_fix e p0)
    have h3 := hF.mono El Er _ p.2 _ (El _ p.2 p0) h2
    have h4 := hF.mono El Er _ p.2 _ (Er _ p.2 p0) (rest_lt p0)
    have h5 : F p.1 < ω ^ F p.1 := by
      conv_lhs => rw [hF.step _ p.2 p0]
      refine isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).2 h3) ?_
      rw [h1]; exact h4
    exact h5.ne h1.symm
  · -- a copy in the place of a piece
    rintro f ⟨F, hF, e⟩ p y hp py w w1 w1' w2 w3
    have fp0 : (0 : Ordinal.{0}) < p.1 := pos_iff_ne_zero.2 (fix_ne hp)
    have py' : p.1 < y.1 := py
    let W : Ordinal.{0} → Ordinal.{0} := fun x => if hx : ∃ (hE : x ∈ E), x < y.1 then w ⟨x, hx.1⟩ else 0
    have hW : ∀ x (hE : x ∈ E) (hx : x < y.1), W x = w ⟨x, hE⟩ := fun x hE hx => dif_pos ⟨hE, hx⟩
    obtain ⟨g, g1, g2, g3⟩ := build y.1 W F
    have hg : ∀ x (hE : x ∈ E) (hx : x < y.1), g x = w ⟨x, hE⟩ := fun x hE hx => (g1 x hx).trans (hW x hE hx)
    have g0 : g 0 = 0 := by
      rw [hg 0 E0 (fp0.trans py'), w3 _ fp0, e]; exact hF.zero
    have hle : ∀ x (hE : x ∈ E) (hx : x < y.1), g x ≤ F x := fun x hE hx => by
      rw [hg x hE hx]
      rcases lt_or_ge x p.1 with l | l
      · rw [w3 _ l, e]
      · refine (w2 _ hx).le.trans ?_
        have := (hm f ⟨F, hF, e⟩).monotone (show p ≤ ⟨x, hE⟩ from l)
        rwa [e ⟨x, hE⟩] at this
    have gg : Good E g := by
      refine ⟨g0, fun x hx x0 => ?_, fun x hx z hz fx fz hxz => ?_⟩
      · by_cases l : x < y.1
        · have l1 := (log_le x).trans_lt l
          have l2 := (rest_lt x0).trans l
          rw [hg x hx l, hg _ (El x hx x0) l1, hg _ (Er x hx x0) l2]
          refine (w1' ⟨_, El x hx x0⟩ l1 ⟨_, Er x hx x0⟩ l2 ⟨x, hx⟩ l).1 ?_
          show f _ = ω ^ f _ + f _
          rw [e, e, e]; exact hF.step x hx x0
        · by_cases fx : ω ^ x = x
          · rw [fix_log fx, fix_rest fx, g0, add_zero, g2 x (not_lt.1 l) fx]; exact (hF.pow hx fx).symm
          · exact g3 x (not_lt.1 l) fx x0
      · by_cases l : z < y.1
        · rw [hg x hx (hxz.trans l), hg z hz l]
          refine (w1 ⟨x, hx⟩ (hxz.trans l) ⟨z, hz⟩ l).1 ?_
          show f _ < f _
          rw [e, e]; exact hF.fix x hx z hz fx fz hxz
        · rw [g2 z (not_lt.1 l) fz]
          by_cases l' : x < y.1
          · exact (hle x hx l').trans_lt (hF.fix x hx z hz fx fz hxz)
          · rw [g2 x (not_lt.1 l') fx]; exact hF.fix x hx z hz fx fz hxz
    refine ⟨fun x => g x.1, ⟨g, gg, fun _ => rfl⟩, fun z hz => hg _ z.2 hz, fun z hz fz => ?_, ?_⟩
    · rw [e]; exact g2 z.1 hz fz
    · have key : ∀ x : Ordinal.{0}, x ∈ E → g x ≤ F x := by
        intro x
        induction x using WellFoundedLT.induction with
        | _ x ih =>
          intro hx
          by_cases l : x < y.1
          · exact hle x hx l
          by_cases fx : ω ^ x = x
          · exact (g2 x (not_lt.1 l) fx).le
          have x0 : x ≠ 0 := ((fp0.trans py').trans_le (not_lt.1 l)).ne'
          rw [g3 x (not_lt.1 l) fx x0, hF.step x hx x0]
          exact add_le_add (opow_le_opow_right omega0_pos (ih _ (lt_of_le_of_ne (log_le x) fun e => fx (log_fix e x0)) (El x hx x0)))
            (ih _ (rest_lt x0) (Er x hx x0))
      exact fun z => (key z.1 z.2).trans_eq (e z).symm
  · intro p y hpy
    rcases (hr.le _ _ hpy).eq_or_lt with rfl | l
    · exact refl h _
    · have fp := hfix p y hpy l
      have h1 : F₀ p.1 = c (q p.1) := a2 _ (one_le (fix_ne fp)) fp
      show R (F₀ p.1) (F₀ y.1)
      have h2 := (g₀.mono El Er _ y.2 _ p.2 l).le
      rw [h1] at h2 ⊢; exact (cr _).2 _ h2

end closed

/-- Every finite set of ordinals lies in a finite set that is closed under the parts of normal forms. -/
theorem close (S : Finset Ordinal.{0}) : ∃ E : Finset Ordinal.{0}, S ⊆ E ∧ 0 ∈ E ∧
    (∀ x ∈ E, x ≠ 0 → log ω x ∈ E) ∧ ∀ x ∈ E, x ≠ 0 → rest x ∈ E := by
  classical
  have one : ∀ x : Ordinal.{0}, ∃ E : Finset Ordinal.{0}, x ∈ E ∧ 0 ∈ E ∧
      (∀ x ∈ E, x ≠ 0 → log ω x ∈ E) ∧ ∀ x ∈ E, x ≠ 0 → rest x ∈ E := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      by_cases x0 : x = 0
      · exact ⟨{0}, by simp [x0], by simp, fun y hy h => absurd (Finset.mem_singleton.1 hy) h,
          fun y hy h => absurd (Finset.mem_singleton.1 hy) h⟩
      obtain ⟨B, b1, b2, b3, b4⟩ := ih _ (rest_lt x0)
      by_cases fx : ω ^ x = x
      · refine ⟨insert x B, by simp, by simp [b2], fun y hy h => ?_, fun y hy h => ?_⟩
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · rw [fix_log fx]; simp
          · exact Finset.mem_insert_of_mem (b3 y hy h)
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Finset.mem_insert_of_mem b1
          · exact Finset.mem_insert_of_mem (b4 y hy h)
      · obtain ⟨A, a1, a2, a3, a4⟩ := ih _ (lt_of_le_of_ne (log_le x) fun e => fx (log_fix e x0))
        refine ⟨insert x (A ∪ B), by simp, by simp [b2], fun y hy h => ?_, fun y hy h => ?_⟩
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · simp [a1]
          · rcases Finset.mem_union.1 hy with hy | hy
            · simp [a3 y hy h]
            · simp [b3 y hy h]
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · simp [b1]
          · rcases Finset.mem_union.1 hy with hy | hy
            · simp [a4 y hy h]
            · simp [b4 y hy h]
  choose T t1 t2 t3 t4 using one
  refine ⟨insert 0 (S.biUnion T), fun x hx => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, t1 x⟩), by simp,
    fun y hy h => ?_, fun y hy h => ?_⟩
  · obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 ((Finset.mem_insert.1 hy).resolve_left h)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, t3 x y hy h⟩)
  · obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 ((Finset.mem_insert.1 hy).resolve_left h)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, t4 x y hy h⟩)

/-! ### The list and its statements -/

/-- The list for order, sums, `ω ^ x` and `≤₁`. -/
class Order1 (N : Type*) extends Base N where
  r : N → N → Prop
  r_refl : ∀ x, r x x
  r_le : ∀ x y, r x y → x ≤ y
  r_trans : ∀ x y z, r x y → r y z → r x z
  r_mid : ∀ x y z, r x z → x ≤ y → y ≤ z → r x y
  r_fix : ∀ x y, r x y → x < y → e x = x

open RoadFoothillsComplete

/-- Statements without quantifiers, with `≤₁`. -/
inductive Form1
  | base (φ : Form)
  | res (s t : Term)
  | not (φ : Form1)
  | and (φ ψ : Form1)

/-- Truth in a structure with the list. -/
def Form1.True {N : Type*} [Order1 N] (v : ℕ → N) : Form1 → Prop
  | base φ => φ.True v
  | res s t => Order1.r (s.val v) (t.val v)
  | not φ => ¬ φ.True v
  | and φ ψ => φ.True v ∧ ψ.True v

/-- Truth among the ordinals. -/
def Form1.Ord (R : Ordinal.{0} → Ordinal.{0} → Prop) (v : ℕ → Ordinal.{0}) : Form1 → Prop
  | base φ => φ.Ord v
  | res s t => R (s.ord v) (t.ord v)
  | not φ => ¬ φ.Ord R v
  | and φ ψ => φ.Ord R v ∧ ψ.Ord R v

open Classical in
noncomputable def Form1.parts {N : Type*} [Order1 N] (v : ℕ → N) : Form1 → Finset N
  | base φ => φ.parts v
  | res s t => s.parts v ∪ t.parts v
  | not φ => φ.parts v
  | and φ ψ => φ.parts v ∪ ψ.parts v

open Classical in
/-- **The list proves every true universal statement about order, sums, `ω ^ x` and `≤₁`.** -/
theorem complete1 {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP Pw R) (φ : Form1)
    (hφ : ∀ v : ℕ → Ordinal.{0}, φ.Ord R v) {N : Type*} [Order1 N] (v : ℕ → N) : φ.True v := by
  set A : Finset N := insert 0 (φ.parts v) with hA
  obtain ⟨E', AE, hE'⟩ := picture A (Finset.mem_insert_self _ _)
  obtain ⟨ν, -, h2, h3, h4, h5, h6⟩ := hE'
    (fun g => ((E'.filter fun g' => Base.e g' = g' ∧ g' < g).card : Ordinal.{0})) (by
      intro g hg g' _ h1 _ hlt
      have : (E'.filter fun x => Base.e x = x ∧ x < g).card <
          (E'.filter fun x => Base.e x = x ∧ x < g').card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
          ⟨g, Finset.mem_filter.2 ⟨hg, h1, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩)
        obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨q1, q2, q3.trans hlt⟩
      exact_mod_cast this)
  have νle : ∀ x ∈ A, ∀ y ∈ A, ν x ≤ ν y → x ≤ y := fun x hx y hy hxy =>
    not_lt.1 fun l => absurd hxy (not_le.2 (h3 y hy x hx l))
  have νmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → ν x ≤ ν y := fun x hx y hy hxy =>
    hxy.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (h3 x hx y hy l).le
  have νinj : ∀ x ∈ A, ∀ y ∈ A, ν x = ν y → x = y := fun x hx y hy e =>
    le_antisymm (νle x hx y hy e.le) (νle y hy x hx e.ge)
  obtain ⟨E, SE, E0, El, Er⟩ := close (A.image ν)
  have hE : ∀ x ∈ A, ν x ∈ E := fun x hx => SE (Finset.mem_image_of_mem _ hx)
  let r : E → E → Prop := fun x y => x = y ∨ ∃ a ∈ A, ∃ b ∈ A, Order1.r a b ∧ ν a = x.1 ∧ x ≤ y ∧ y.1 ≤ ν b
  have rr : ∀ (a b : N) (ha : a ∈ A) (hb : b ∈ A), r ⟨ν a, hE a ha⟩ ⟨ν b, hE b hb⟩ ↔ Order1.r a b := by
    intro a b ha hb
    constructor
    · rintro (e | ⟨a', ha', b', hb', h1, h2, h3, h4⟩)
      · rw [νinj a ha b hb (congrArg Subtype.val e)]; exact Order1.r_refl _
      · obtain rfl := νinj a' ha' a ha h2
        exact Order1.r_mid _ _ _ h1 (νle _ ha _ hb h3) (νle _ hb _ hb' h4)
    · exact fun h1 => .inr ⟨a, ha, b, hb, h1, rfl, νmono a ha b hb (Order1.r_le _ _ h1), le_rfl⟩
  have hr : Laws r := by
    refine ⟨fun _ => .inl rfl, ?_, ?_, ?_⟩
    · rintro x y (rfl | ⟨a, ha, b, hb, h1, h2, h3, h4⟩)
      exacts [le_rfl, h3]
    · rintro x y z (rfl | ⟨a, ha, b, hb, k1, k2, k3, k4⟩) hyz
      · exact hyz
      rcases hyz with rfl | ⟨a', ha', b', hb', l1, l2, l3, l4⟩
      · exact .inr ⟨a, ha, b, hb, k1, k2, k3, k4⟩
      · refine .inr ⟨a, ha, b', hb', Order1.r_trans _ a' _ (Order1.r_mid _ _ _ k1 ?_ ?_) l1, k2, k3.trans l3, l4⟩
        · exact νle a ha a' ha' (by rw [k2, l2]; exact k3)
        · exact νle a' ha' b hb (by rw [l2]; exact k4)
    · rintro x y z (rfl | ⟨a, ha, b, hb, k1, k2, k3, k4⟩) h1 h2
      · exact .inl (le_antisymm h1 h2)
      · exact .inr ⟨a, ha, b, hb, k1, k2, h1, (show y.1 ≤ z.1 from h2).trans k4⟩
  obtain ⟨F, hF, hFr⟩ := closed_exact E0 El Er h hr (by
    rintro x y (rfl | ⟨a, ha, b, hb, k1, k2, k3, k4⟩) l
    · exact absurd l (lt_irrefl _)
    · have hab : a < b := lt_of_le_of_ne (Order1.r_le _ _ k1) fun e => by
        subst e; exact absurd (show x.1 < y.1 from l) (not_lt.2 (k4.trans_eq k2))
      rw [← k2, h6 a ha (Order1.r_fix _ _ k1 hab)]; exact omega0_opow_epsilon _)
  -- the copy of the whole
  let μ : N → Ordinal.{0} := fun x => F (ν x)
  have m2 : μ 0 = 0 := by show F (ν 0) = 0; rw [h2]; exact hF.zero
  have m3 : ∀ x ∈ A, ∀ y ∈ A, x < y → μ x < μ y := fun x hx y hy l =>
    hF.mono El Er _ (hE y hy) _ (hE x hx) (h3 x hx y hy l)
  have m4 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = z → μ x + μ y = μ z := fun x hx y hy z hz e => by
    have := h4 x hx y hy z hz e
    show F (ν x) + F (ν y) = F (ν z)
    rw [← this]; exact hF.add El Er _ (hE x hx) _ (hE y hy) (this ▸ hE z hz)
  have m5 : ∀ x ∈ A, ∀ y ∈ A, Base.e x = y → ω ^ μ x = μ y := fun x hx y hy e =>
    hF.power (hE y hy) (h5 x hx y hy e)
  let w : ℕ → Ordinal.{0} := fun i => μ (v i)
  have ht : ∀ t : Term, t.parts v ⊆ A → t.ord w = μ (t.val v) := by
    intro t
    induction t with
    | var i => intro _; rfl
    | zero => intro _; exact m2.symm
    | add s t is it =>
      intro hs
      have s1 : s.parts v ⊆ A := fun x hx => hs (by simp [Term.parts, hx])
      have s2 : t.parts v ⊆ A := fun x hx => hs (by simp [Term.parts, hx])
      simp only [Term.ord, Term.val]
      rw [is s1, it s2]
      exact m4 _ (s1 (s.val_mem v)) _ (s2 (t.val_mem v)) _ (hs (by simp [Term.parts])) rfl
    | e t it =>
      intro hs
      have s2 : t.parts v ⊆ A := fun x hx => hs (by simp [Term.parts, hx])
      simp only [Term.ord, Term.val]
      rw [it s2]
      exact m5 _ (s2 (t.val_mem v)) _ (hs (by simp [Term.parts])) rfl
  have key : ∀ ψ : Form1, ψ.parts v ⊆ A → (ψ.Ord R w ↔ ψ.True v) := by
    intro ψ
    induction ψ with
    | base ψ => exact copy_iff A μ m2 m3 m4 m5 v w (fun _ _ => rfl) ψ
    | res s t =>
      intro hs
      have s1 : s.parts v ⊆ A := fun x hx => hs (by simp [Form1.parts, hx])
      have s2 : t.parts v ⊆ A := fun x hx => hs (by simp [Form1.parts, hx])
      have a1 := s1 (s.val_mem v)
      have a2 := s2 (t.val_mem v)
      simp only [Form1.Ord, Form1.True]
      rw [ht s s1, ht t s2, ← rr _ _ a1 a2]
      exact (hFr ⟨ν (s.val v), hE _ a1⟩ ⟨ν (t.val v), hE _ a2⟩).symm
    | not ψ ih => intro hs; exact not_congr (ih hs)
    | and ψ χ ih ih' =>
      intro hs
      exact and_congr (ih fun x hx => hs (by simp [Form1.parts, hx]))
        (ih' fun x hx => hs (by simp [Form1.parts, hx]))
  exact (key φ (Finset.subset_insert _ _)).1 (hφ w)

/-- The ordinals below an epsilon number satisfy the list. -/
@[reducible] noncomputable def sound1 {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP Pw R) (o : Ordinal.{0}) :
    Order1 (Set.Iio (ε_ o)) :=
  { soundAt o with
    r := fun x y => R x.1 y.1
    r_refl := fun _ => refl h _
    r_le := fun _ _ k => le h k
    r_trans := fun _ _ _ => trans h
    r_mid := fun _ _ _ k h1 h2 => h.mid k h1 h2
    r_fix := fun _ _ k l => Subtype.ext (res_fix h k l) }

/-- **Sound and complete.** -/
theorem complete1_iff {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP Pw R) (φ : Form1) :
    (∀ v : ℕ → Ordinal.{0}, φ.Ord R v) ↔ ∀ (N : Type 1) [Order1 N] (v : ℕ → N), φ.True v := by
  refine ⟨fun hφ N _ v => complete1 h φ hφ v, fun hφ v => ?_⟩
  let o : Ordinal.{0} := iSup fun i => v i + 1
  have ho : ∀ i, v i < ε_ o := fun i =>
    ((Order.lt_add_one_iff.2 le_rfl).trans_le (le_ciSup (Ordinal.bddAbove_of_small (s := Set.range fun i => v i + 1)) i)).trans_le
      (StrictMono.le_apply (f := fun a => ε_ a) fun a b hab => veblen_lt_veblen_iff_right.2 hab)
  letI := sound1 h o
  have key : ∀ ψ : Form1, ψ.True (fun i => (⟨v i, ho i⟩ : Set.Iio (ε_ o))) ↔ ψ.Ord R v := by
    intro ψ
    induction ψ with
    | base ψ => exact Form.ord_iff (fun i => ⟨v i, ho i⟩) ψ
    | res s t =>
      have e1 := Term.ord_eq (fun i => (⟨v i, ho i⟩ : Set.Iio (ε_ o))) s
      have e2 := Term.ord_eq (fun i => (⟨v i, ho i⟩ : Set.Iio (ε_ o))) t
      simp only [Form1.Ord]
      rw [← e1, ← e2]; exact Iff.rfl
    | not ψ ih => exact not_congr ih
    | and ψ χ ih ih' => exact and_congr ih ih'
  exact (key φ).1 (hφ _ _)

#print axioms closed_exact
#print axioms complete1_iff
end LogicUnity.CrossRepo.RoadFoothillsPowers
