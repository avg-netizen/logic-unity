import LogicUnity.CrossRepo.RoadCompensOneCover
import LogicUnity.CrossRepo.RoadPatMatAddOne
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import Proofs.N61.HigherIncoming

/-!
# Order one with addition ends at `1^∞`

In `R₁⁺`, the ordinals with `≤₁` and addition, the least ordinal that is `≤₁` all greater ones is Wilken's `1^∞`
(`mu_eq`; Wilken 2007, Corollary 5.10, here by a different proof). With `RoadPatMatAddOne.lower_one` this is Carlson's
compensation conjecture for `n = 1`: the core of `R₁⁺` and the core of the pure order `R₂` have the same order type
(`compensation_one`).

The proof. Let `Λ` be the least ordinal in level `k` (level `0`: the epsilon numbers; level `k + 1`: the points of level `k`
that are `≤₁` the next one). All reaches from below `Λ` end below `Λ`, and chains there are shorter. So the values `V` of `RoadCompensOneWorld` with `k + 2`
levels map `Λ` into Wilken's hull `T`, and keep the order (`level_le`). So `Λ < 1^∞`. On the other side each finite
set has a covering by a chain (`cover_chain`), and a least set lies below all its coverings (`Mn.le`). So every `x < μ` lies
below some `Λ` (`below_level`).
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical OriginalProblems.Patterns Proofs.N61
open Proofs.N27 (presents_canon)
open Wilken2021 (theta T thetaSup oneInf stdΩ stdLadder stdΩ_zero T_iff_lt_thetaSup)
open ConeWilkenCompare (Frame Param)
open RnWilken2007SkolemHull (lh1 rowOne_iff_le_lh1 rowOne_lh1 boundedReach_iff_not_unbounded)
open RnKappaIndex (BoundedReach)
open RnAdditiveComponents (addR1_laws)

local notation "Prn" => DotBuchholzWilken.Principal
local notation "μ" => epsilonIntersectionMin

variable {F : Frame} {N m j i k n : ℕ} {R : Rows} {Λ : O} {a b c x y z p q r d : O} {φ : O → O} {U : Finset O}

/-! ### Levels and chains -/

lemma eps_of_row (hR : presents (· ≤ 1) true R) (px : Prn x) (py : Prn y) (l : x < y) (h : R 1 x y) : (ω : O) ^ x = x :=
  additive_double_necessary_general hR le_rfl px.1 ((addR1_laws hR).between h le_self_add (py.2 l l).le)

lemma level_eps (h : x ∈ level R n) : (ω : O) ^ x = x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma level_prin (h : x ∈ level R n) : Prn x := by
  have e := level_eps h
  rw [← e]; exact ⟨opow_pos _ omega0_pos, isPrincipal_add_omega0_opow _⟩

lemma level_of_row (hR : presents (· ≤ 1) true R) (px : Prn x) (hy : y ∈ level R n) (l : x < y) (h : R 1 x y) : x ∈ level R n := by
  induction n with
  | zero => exact eps_of_row hR px (level_prin (n := 0) hy) l h
  | succ n ih =>
    refine ⟨ih hy.1, ?_⟩
    obtain ⟨b, ⟨b1, b2⟩, hb⟩ := wellFounded_lt.has_min (level R n ∩ Set.Ioi x) ⟨y, hy.1, l⟩
    exact ⟨b, ⟨⟨b1, b2⟩, fun z hz => not_lt.1 (hb z hz)⟩, (addR1_laws hR).between h (le_of_lt b2) (not_lt.1 (hb y ⟨hy.1, l⟩))⟩

lemma Cap.succ (h : Cap R Λ n c) : Cap R Λ (n + 1) c := by
  induction n generalizing c with
  | zero => exact fun x px xl cx hx => absurd hx (h x px xl cx)
  | succ n ih => exact fun x px xl cx hx => ih (h x px xl cx hx)

/-- A long chain puts its start into a high level. -/
lemma cap_of_level (B : Bs R Λ) (px : Prn x) (xl : x < Λ) (h : x ∉ level R n) : Cap R Λ n x := by
  induction n generalizing x with
  | zero =>
    intro y py yl xy hy
    refine h (eps_of_row B.hR px py xy ((B.row_iff px xl).2 ⟨xy.le, hy.resolve_left px.1.ne'⟩))
  | succ n ih =>
    by_cases hx : x ∈ level R n
    · intro y py yl xy hy
      have row := (B.row_iff px xl).2 ⟨xy.le, hy.resolve_left px.1.ne'⟩
      refine ih py yl fun hy' => h ⟨hx, ?_⟩
      obtain ⟨b, ⟨b1, b2⟩, hb⟩ := wellFounded_lt.has_min (level R n ∩ Set.Ioi x) ⟨y, hy', xy⟩
      exact ⟨b, ⟨⟨b1, b2⟩, fun z hz => not_lt.1 (hb z hz)⟩, B.bet row (le_of_lt b2) (not_lt.1 (hb y ⟨hy', xy⟩))⟩
    · exact (ih px xl hx).succ

lemma mu_level (hR : presents (· ≤ 1) true R) (n : ℕ) : μ ∈ level R n := by
  have h := (one_row_least_unbounded hR).1
  rw [← iv6_all_levels_eq_unbounded hR] at h
  exact h n

/-- The least ordinal of a level. -/
theorem exists_least (hR : presents (· ≤ 1) true R) (n : ℕ) : ∃ Λ, IsLeast (level R n) Λ ∧ Λ ≤ μ := by
  obtain ⟨a, h1, h2⟩ := wellFounded_lt.has_min (level R n) ⟨_, mu_level hR n⟩
  exact ⟨a, ⟨h1, fun z hz => not_lt.1 (h2 z hz)⟩, not_lt.1 (h2 _ (mu_level hR n))⟩

theorem bs_level (hR : presents (· ≤ 1) true R) (h : IsLeast (level R n) Λ) (l : Λ ≤ μ) : Bs R Λ := by
  refine ⟨hR, fun p pp pl => ?_, fun x hx => exists_mn hR (hx.trans_le l)⟩
  have bd : BoundedReach (R 1) p := (boundedReach_iff_not_unbounded hR p).2 fun hu =>
    (((one_row_least_unbounded hR).2 hu).trans_lt pl).not_ge l
  refine ⟨bd, not_le.1 fun h' => ?_⟩
  exact (h.2 (level_of_row hR pp h.1 pl ((addR1_laws hR).between (rowOne_lh1 hR bd) pl.le h'))).not_gt pl

/-! ### The least ordinal of a level lies below `1^∞` -/

theorem level_le (hR : presents (· ≤ 1) true R) (F : Frame) (h : IsLeast (level R n) Λ) (l : Λ ≤ μ) :
    Λ ≤ thetaSup F.Ω (n + 2) 0 := by
  have B := bs_level hR h l
  have W : Wd F (n + 2) R Λ (n + 1) 0 0 id := by
    refine ⟨by omega, .inl rfl, ⟨fun p _ h => absurd h not_lt_zero, fun p q _ _ h => absurd h not_lt_zero⟩,
      fun p _ h => absurd h not_lt_zero, fun x px xl _ _ => cap_of_level B px xl fun hx => (h.2 hx).not_gt xl⟩
  have A := all (F := F) (N := n + 2) B (n + 1)
  let f : O → O := hat (V F (n + 2) R (n + 1) 0 0 id)
  have dm : ∀ x < Λ, Ls (Dm R Λ 0) x := fun x hx => ls_of_le fun p _ hp => ⟨hp.trans_lt hx, .inl rfl⟩
  have mo : ∀ x y, x < y → y < Λ → f x < f y := fun x y xy yl => hat_lt (A.gd _ _ _ W) (dm x (xy.trans yl)) (dm y yl) xy
  have ge : ∀ x, x < Λ → x ≤ f x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih => exact fun xl => le_of_forall_lt fun y hy => (ih y hy (hy.trans xl)).trans_lt (mo y x hy xl)
  refine le_of_forall_lt fun x hx => (ge x hx).trans_lt ?_
  have pd : ∀ p ∈ pt x, Prn p ∧ Dm R Λ 0 p := fun p hp => ⟨pt_heads x p hp, dm x hx p hp⟩
  refine (T_iff_lt_thetaSup F.ladder (by omega) ?_).1 ?_
  · exact hat_lt_of (prin_Ω F 1) fun p hp => (A.fine _ _ _ W p (pd p hp).1 (pd p hp).2).hi
  · exact hat_pred (T_zero F _) (fun _ _ => .add) fun p hp =>
      A.mem _ _ _ W (fun p h => absurd h not_lt_zero) p (pd p hp).1 (pd p hp).2

/-! ### The least ordinals of the levels go up to `μ` -/

/-- A chain of `n` steps from a point of level `n`. -/
lemma chain_of_level (h : x ∈ level R n) : ∃ s : ℕ → O, s 0 = x ∧ (∀ i ≤ n, Prn (s i)) ∧ ∀ i < n, s i < s (i + 1) ∧ R 1 (s i) (s (i + 1)) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, rfl, fun _ _ => level_prin h, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨hx, b, ⟨⟨b1, b2⟩, -⟩, row⟩ := h
    obtain ⟨s, s0, s1, s2⟩ := ih b1
    refine ⟨fun i => if i = 0 then x else s (i - 1), by simp, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h0 : i = 0
      · simp only [h0, if_true]; exact level_prin hx
      · simp only [h0, if_false]; exact s1 _ (by omega)
    · by_cases h0 : i = 0
      · subst h0; simp only [if_true, zero_add, one_ne_zero, if_false, Nat.sub_self, s0]; exact ⟨b2, row⟩
      · have := s2 (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        simpa [h0] using this

/-- **Every finite set has a covering by a chain.** -/
theorem cover_chain (hR : presents (· ≤ 1) true R) (hU : Tc U) (h : x ∈ level R U.card) :
    ∃ φ, Cv R U φ ∧ ∀ p ∈ U, Prn p → x ≤ φ p ∧ R 1 x (φ p) := by
  have L := addR1_laws hR
  obtain ⟨s, s0, s1, s2⟩ := chain_of_level h
  have up : ∀ i k, i ≤ k → k ≤ U.card → R 1 (s i) (s k) ∧ (i < k → s i < s k) := by
    intro i k ik
    induction k, ik using Nat.le_induction with
    | base => exact fun _ => ⟨L.refl _, fun h => absurd h (lt_irrefl _)⟩
    | succ k ik ih =>
      intro hk
      obtain ⟨h1, h2⟩ := s2 k (by omega)
      obtain ⟨h3, h4⟩ := ih (by omega)
      exact ⟨L.trans h3 h2, fun _ => (L.le h3).trans_lt h1⟩
  let e : O → ℕ := fun p => (U.filter (· < p)).card
  have e1 : ∀ p ∈ U, e p < U.card := fun p hp => Finset.card_lt_card
    (Finset.filter_ssubset.2 ⟨p, hp, lt_irrefl p⟩)
  have e2 : ∀ p ∈ U, ∀ q, p < q → e p < e q := fun p hp q l => Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy; exact Finset.mem_filter.2 ⟨h1, lt_trans h2 l⟩) |>.2
      ⟨p, Finset.mem_filter.2 ⟨hp, l⟩, fun h => (Finset.mem_filter.1 h).2.false⟩)
  have gd : Gd (· ∈ U) fun p => s (e p) := ⟨fun p _ hp => s1 _ (e1 p hp).le,
    fun p q _ _ hp hq l => (up _ _ (e2 p hp q l).le (e1 q hq).le).2 (e2 p hp q l)⟩
  have top : ∀ p ∈ U, s (e p) < s U.card := fun p hp => (up _ _ (e1 p hp).le le_rfl).2 (e1 p hp)
  refine ⟨fun p => s (e p), ⟨gd, fun r rU pr d dU _ => ?_⟩, fun p hp _ => ?_⟩
  · refine L.between (up _ _ (e1 r rU).le le_rfl).1 le_self_add (le_of_lt ?_)
    have pt := s1 U.card le_rfl
    exact pt.2 (top r rU) (hat_lt_of pt fun p hp => top p ((hU _ dU).right p hp))
  · have := (up 0 (e p) (Nat.zero_le _) (e1 p hp).le).1
    rw [s0] at this; exact ⟨L.le this, this⟩

/-- A least set lies below all its coverings. -/
theorem Mn.le (hR : presents (· ≤ 1) true R) (hU : Mn R U) (h : Cv R U φ) (hp : p ∈ U) (pp : Prn p) : p ≤ φ p := by
  have L := addR1_laws hR
  let ψ : O → O := fun q => min (φ q) q
  have cv : Cv R U ψ := by
    refine ⟨⟨fun q pq hq => ?_, fun q r pq pr hq hr l => lt_min ((min_le_left _ _).trans_lt (h.gd.lt q r pq pr hq hr l))
      ((min_le_right _ _).trans_lt l)⟩, fun r rU pr d dU row => ?_⟩
    · rcases min_choice (φ q) q with e | e <;> simp only [ψ, e]
      · exact h.gd.pr q pq hq
      · exact pq
    · rcases min_choice (φ r) r with e | e
      · rw [show ψ r = φ r from e]
        exact L.between (h.row r rU pr d dU row) le_self_add
          ((add_le_add_iff_left _).2 (hat_le_hat fun q _ => min_le_left _ _))
      · rw [show ψ r = r from e]
        refine L.between row le_self_add ((add_le_add_iff_left _).2 ?_)
        conv_rhs => rw [← hat_id d]
        exact hat_le_hat fun q _ => min_le_right _ _
  have e : min (φ p) p = p := hU.fix ψ cv (fun q _ _ => min_le_right _ _) p hp pp
  exact min_eq_right_iff.1 e

theorem below_level (hR : presents (· ≤ 1) true R) (hx : x < μ) : ∃ n Λ, IsLeast (level R n) Λ ∧ Λ ≤ μ ∧ x < Λ := by
  obtain ⟨U, hU, xU⟩ := exists_mn hR hx
  obtain ⟨a, ha, -⟩ := exists_least hR U.card
  obtain ⟨Λ, hΛ, l⟩ := exists_least hR (U.card + 1)
  have B := bs_level hR hΛ l
  refine ⟨_, Λ, hΛ, l, ?_⟩
  have aΛ : a < Λ := by
    refine lt_of_not_ge fun h => ?_
    obtain ⟨y, y1, y2, y3⟩ := level_succ_cofinal hR hΛ.1 0 (level_prin hΛ.1).1
    exact ((ha.2 y3).trans_lt y1).not_ge h
  obtain ⟨φ, cv, h⟩ := cover_chain hR hU.tc ha.1
  have pa := level_prin ha.1
  have key : ∀ p ∈ U, Prn p → p < Λ := fun p hp pp =>
    ((hU.le hR cv hp pp).trans ((B.row_iff pa aΛ).1 (h p hp pp).2).2).trans_lt (B.bd a pa aΛ).2
  rw [← hat_id x]
  exact hat_lt_of (level_prin hΛ.1) fun p hp => key p (hU.tc x xU p hp) (pt_heads x p hp)

/-! ### The result -/

/-- **`μ ≤ 1^∞`.** -/
theorem mu_le_oneInf : μ ≤ oneInf stdΩ := by
  have hR := presents_canon (· ≤ 1) true
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨n, Λ, h1, h2, h3⟩ := below_level hR hx
  exact (h3.trans_le (level_le hR ⟨stdΩ, stdLadder, stdΩ_zero⟩ h1 h2)).trans (HeightCoreThetaDichotomy.thetaSup_lt_oneInf (n + 1))

/-- **The least ordinal that is `≤₁` all greater ones in `R₁⁺` is `1^∞`.** -/
theorem mu_eq : μ = oneInf stdΩ := le_antisymm mu_le_oneInf RoadPatMatAddOne.oneInf_le_mu

theorem mu_eq_O : μ = DotBuchholzReference.O := mu_eq.trans ConeWilkenUpper.W_eq_O

theorem least_unbounded (hR : presents (· ≤ 1) true R) : IsLeast (unboundedRowOne R) (oneInf stdΩ) :=
  mu_eq ▸ one_row_least_unbounded hR

/-- The core of `R₁⁺` is `1^∞`, as a set. -/
theorem core_one (hR : presents (· ≤ 1) true R) : sourceCore 1 true R = Set.Iio (oneInf stdΩ) := by
  rw [one_row_core hR, mu_eq]

theorem upper_one : RoadCompens.Upper 1 := RoadPatMatAddOne.upper_one_iff.2 mu_eq_O

/-- **Carlson's compensation conjecture for `n = 1`**: the core of `≤₁` with addition and the core of pure `≤₁, ≤₂` have the
same order type. -/
theorem compensation_one : canonicalCoreType 1 true = canonicalAnswer 2 :=
  (RoadCompens.both_iff 1).1 ⟨upper_one, RoadPatMatAddOne.lower_half_one⟩

#print axioms mu_eq
#print axioms compensation_one
#print axioms core_one

end LogicUnity.CrossRepo.RoadCompensOne
