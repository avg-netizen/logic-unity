import LogicUnity.CrossRepo.RoadFoothillBaseEq
import LogicUnity.CrossRepo.RoadFoothillsRule

/-!
# A base with marks whose place is the rank of the word 0 3

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

* `gap_eps`: the ordinals below `ε₀` with `≤₁` over the order alone can be used for the places in the gaps. This rests on lane F's
  `RoadFoothillsRule.rule`, the rule for `≤₁` below `ε₀`.
* `exists_place_eq`: **there is a base with marks in which the least power that reaches everything stands exactly at the rank of the word
  0 3 in lane B's copying system.** `chains_below`: so below this rank there are chains of every finite length.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP)
open Region (refl le trans region bot_iff)
open RoadFoothillsMinimal (Laws exists_resP)
open RoadFoothillsRule (Rel ρ rule ρ_lt' pow_eps le_ρ lt_pow last_lt)
open Ordinal

variable {G : Type 1} [LinearOrder G] [OrderBot G]

theorem add_eps {a b : Ordinal.{0}} (ha : a < ε₀) (hb : b < ε₀) : a + b < ε₀ := by
  have e : ω ^ (ε₀ : Ordinal.{0}) = ε₀ := omega0_opow_epsilon 0
  rw [← e] at ha hb ⊢; exact isPrincipal_add_omega0_opow _ ha hb

/-- Chains of every finite length below `ε₀`. -/
theorem chain_eps (k : ℕ) : ∃ b < (ε₀ : Ordinal.{0}), ∀ θ : Ordinal.{0}, ∃ c : ℕ → Ordinal.{0}, StrictMono c ∧ θ < c 0 ∧ (∀ i ≤ k, c i ≤ θ + b) ∧
    ∀ i j, i ≤ j → j ≤ k → Rel (c i) (c j) := by
  induction k with
  | zero =>
    refine ⟨1, by simpa using natCast_lt_epsilon 1 0, fun θ => ⟨fun i => θ + 1 + i, fun i j l => (add_lt_add_iff_left _).2 (by exact_mod_cast l), by simp, fun i hi => ?_,
      fun i j h1 h2 => ?_⟩⟩
    · obtain rfl := Nat.le_zero.1 hi; simp
    · obtain rfl := Nat.le_zero.1 h2; obtain rfl := Nat.le_zero.1 h1; exact .inl rfl
  | succ k ih =>
    obtain ⟨b, hb, H⟩ := ih
    refine ⟨ω ^ b + b, add_eps (pow_eps hb) hb, fun θ => ?_⟩
    obtain ⟨c, c1, c2, c3, c4⟩ := H (θ + ω ^ b)
    have l0 : θ < θ + ω ^ b := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have mm : StrictMono fun i : ℕ => (Nat.casesOn i (θ + ω ^ b) c : Ordinal.{0}) := strictMono_nat_of_lt_succ fun i => by
      cases i with
      | zero => exact c2
      | succ i => exact c1 (Nat.lt_succ_self i)
    refine ⟨fun i => Nat.casesOn i (θ + ω ^ b) c, mm, l0, fun i hi => ?_, fun i j h1 h2 => ?_⟩
    · cases i with
      | zero => show θ + ω ^ b ≤ _; rw [← add_assoc]; exact le_self_add
      | succ i => show c i ≤ _; rw [← add_assoc]; exact c3 i (by omega)
    · cases i with
      | zero =>
        cases j with
        | zero => exact .inl rfl
        | succ j => exact .inr ⟨θ, b, rfl, mm.monotone (Nat.zero_le (j + 1)), (c3 j (by omega)).trans (add_le_add_right (le_ρ hb) _)⟩
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact c4 i j (by omega) (by omega)

/-- **The ordinals below `ε₀` are enough for the places.** -/
theorem gap_eps : ∃ (G : Type 1) (_ : LinearOrder G) (_ : OrderBot G) (_ : WellFoundedLT G) (_ : Small.{0} G) (S : G → G → Prop) (i : G → Ordinal.{0}),
    Gap S ∧ StrictMono i ∧ ∀ d, i d < ε₀ := by
  classical
  obtain ⟨S, hS⟩ := exists_resP (M := Ordinal.{0}) (P := fun _ _ _ => False)
  have k0 : (0 : Ordinal.{0}) < ε₀ := epsilon_pos 0
  letI : OrderBot (Set.Iio (ε₀ : Ordinal.{0})) := { bot := ⟨0, k0⟩, bot_le := fun x => (zero_le : (0 : Ordinal) ≤ x.1) }
  have res : ResP (M := Set.Iio (ε₀ : Ordinal.{0})) (fun _ _ _ => False) (fun a b => S a.1 b.1) := by
    intro α β
    constructor
    · intro k
      refine ⟨le hS k, fun A _ z hz => ?_⟩
      obtain ⟨w, w1, w2, w3⟩ := ((hS _ _).1 k).2 A (fun a => (z a).1) hz
      exact ⟨fun a => ⟨w a, (w2 a).trans α.2⟩, ⟨w1.1, fun _ _ _ => Iff.rfl, w1.2.2⟩, w2, fun a ha => Subtype.ext (w3 a ha)⟩
    · rintro ⟨l, k⟩
      refine (hS _ _).2 ⟨l, fun A _ z hz => ?_⟩
      obtain ⟨w, w1, w2, w3⟩ := k A (fun a => ⟨z a, (hz a).trans β.2⟩) hz
      exact ⟨fun a => (w a).1, ⟨w1.1, fun _ _ _ => Iff.rfl, w1.2.2⟩, w2, fun a ha => congrArg Subtype.val (w3 a ha)⟩
  refine ⟨Set.Iio (ε₀ : Ordinal.{0}), inferInstance, inferInstance, inferInstance, Ordinal.small_Iio _, fun a b => S a.1 b.1, Subtype.val, ⟨res, ?_, ?_⟩, fun _ _ l => l, fun d => d.2⟩
  · intro ι _ _ r hr d₀
    have := Fintype.ofFinite ι
    let q : ι → ℕ := fun z => (Finset.univ.filter (· < z)).card
    have qm : StrictMono q := fun a b hab => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.trans hab).2 ⟨a, by simpa using hab, by simp⟩)
    have qb : ∀ z, q z ≤ Fintype.card ι := fun z => Finset.card_le_univ _
    obtain ⟨b, hb, H⟩ := chain_eps (Fintype.card ι)
    obtain ⟨c, c1, -, c3, c4⟩ := H 0
    have cε : ∀ z, c (q z) < ε₀ := fun z => (c3 _ (qb z)).trans_lt (by rwa [zero_add])
    obtain ⟨f, f1, -, f2⟩ := RoadFoothillsMinimal.exact (P := fun _ _ _ => False) (R := fun a b : Set.Iio (ε₀ : Ordinal.{0}) => S a.1 b.1) hr (fun _ => True) res
      {f | StrictMono f} (fun f hf => hf) (fun _ _ _ _ _ _ => trivial) (fun f hf p y _ py w w1 _ w2 w3 => by
        have hf : StrictMono f := hf
        refine ⟨fun z => if z < y then w z else f z, fun a b hab => ?_, fun z hz => by simp [hz], fun z hz _ => by simp [not_lt.2 hz], fun z => ?_⟩
        · by_cases hb : b < y
          · simp only [hb, hab.trans hb, if_true]; exact (w1 a (hab.trans hb) b hb).1 (hf hab)
          · by_cases ha : a < y
            · simp only [ha, hb, if_true, if_false]; exact (w2 a ha).trans (hf (py.trans_le (not_lt.1 hb)))
            · simp only [ha, hb, if_false]; exact hf hab
        · by_cases hz : z < y
          · simp only [hz, if_true]
            rcases lt_or_ge z p with zp | pz
            · exact (w3 z zp).le
            · exact (w2 z hz).le.trans (hf.monotone pz)
          · simp [hz])
      (fun z => ⟨c (q z), cε z⟩) (fun a b l => c1 (qm l)) (fun a b k => (rule hS (cε b)).2 (c4 _ _ (qm.monotone (hr.le _ _ k)) (qb b)))
    have f1 : StrictMono f := f1
    -- the picture beyond `d₀`
    let θ := Order.succ d₀.1
    have θs : ∀ y, S θ y → y = θ := fun y k => succ_iso hS (Order.lt_succ d₀.1) (fun x hx => Order.succ_le_of_lt hx) k
    have sh : ∀ a b, S a b ↔ S (θ + a) (θ + b) := by
      intro a b
      rcases eq_or_ne a 0 with rfl | ha
      · have e := bot_iff hS b
        rw [Ordinal.bot_eq_zero] at e
        rw [e, add_zero]
        exact ⟨fun q => by rw [q, add_zero]; exact refl hS _, fun q => by
          have := θs _ q
          exact (add_right_inj θ).1 (this.trans (add_zero θ).symm)⟩
      · refine region hS hS (fun x => θ + x) (fun x y l => by simpa using l) (fun x m h1 _ => ?_) (fun _ _ _ => Iff.rfl)
          (fun _ _ _ => False.elim) (fun _ _ _ => False.elim) (fun _ _ _ _ => Iff.rfl) b a (by
            rw [Ordinal.bot_eq_zero]; exact pos_iff_ne_zero.2 ha)
        refine ⟨m - θ, Ordinal.add_sub_cancel_of_le (_root_.le_trans ?_ h1)⟩
        simp
    have θε : θ < ε₀ := by
      show Order.succ d₀.1 < _
      rw [Order.succ_eq_add_one]; exact add_eps d₀.2 (by simpa using natCast_lt_epsilon 1 0)
    refine ⟨fun i => ⟨θ + (f i).1, add_eps θε (f i).2⟩, fun i j l => ?_, fun i => ?_, fun i j => (f2 i j).trans (sh _ _)⟩
    · exact (add_lt_add_iff_left θ).2 (f1 l)
    · exact (Order.lt_succ d₀.1).trans_le (show θ ≤ θ + (f i).1 from le_self_add)
  · intro d hd
    have d0 : d.1 ≠ 0 := fun e => hd (Subtype.ext e)
    obtain ⟨θ, e, he⟩ := RoadFoothillsRule.last_exists d.1 d0
    have eε := last_lt he d.2
    have ρε : ρ e < ε₀ := (ρ_lt' eε).trans (pow_eps (add_eps eε (by simpa using natCast_lt_epsilon 1 0)))
    have yε : d.1 + (ρ e + 1) < ε₀ := add_eps d.2 (add_eps ρε (by simpa using natCast_lt_epsilon 1 0))
    have l : d.1 + ρ e < d.1 + (ρ e + 1) := (add_lt_add_iff_left _).2 (lt_add_one _)
    refine ⟨⟨_, yε⟩, show d.1 < d.1 + (ρ e + 1) from le_self_add.trans_lt l, fun k => ?_⟩
    exact absurd ((RoadFoothillsRule.rel_iff he).1 ((rule hS yε).1 k)).2 (not_le.2 l)

/-- **There is a base with marks whose place is the rank of the word 0 3.** -/
theorem exists_place_eq : ∃ (G : Type 1) (_ : LinearOrder G) (_ : OrderBot G) (R : Mm G → Mm G → Prop) (ζ : Ordinal.{0}), ResP PM R ∧
    (0 < ζ ∧ ∀ y, ok y → Pt.v ζ 0 ≤ y → Q R (Pt.v ζ 0) y) ∧ (∀ ξ < ζ, 0 < ξ → ∃ y, ok y ∧ Pt.v ξ 0 ≤ y ∧ ¬ Q R (Pt.v ξ 0) y) ∧
    ζ = (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank := by
  obtain ⟨G, _, _, _, _, S, i, hS, hi, hi'⟩ := gap_eps
  obtain ⟨R, h⟩ := RoadFoothillsMinimal.exists_resP (M := Mm G) (P := PM)
  obtain ⟨ζ', h1, h2⟩ := power_all hS h 0
  obtain ⟨ζ, ⟨k1, k2⟩, k3⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {ζ | 0 < ζ ∧ ∀ y, ok y → Pt.v ζ 0 ≤ y → Q R (Pt.v ζ 0) y} ⟨ζ', h1, h2⟩
  have least : ∀ ξ < ζ, 0 < ξ → ∃ y, ok y ∧ Pt.v ξ 0 ≤ y ∧ ¬ Q R (Pt.v ξ 0) y := fun ξ l ξ0 => by
    by_contra c; push Not at c
    exact k3 ξ ⟨ξ0, c⟩ l
  exact ⟨G, inferInstance, inferInstance, R, ζ, h, ⟨k1, k2⟩, least, Cov.place_eq hS h k1 k2 least i hi hi'⟩

/-- **Below the rank of the word 0 3 there are chains of every finite length**, beyond each block. -/
theorem chains_below [WellFoundedLT G] [Small.{0} G] {S : G → G → Prop} {R : Mm G → Mm G → Prop} (hS : Gap S) (h : ResP PM R) (i : G → Ordinal.{0}) (hi : StrictMono i)
    (hi' : ∀ d, i d < ε₀) {p : Ordinal.{0}} (hp : p < (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank) (k : ℕ) :
    Chain R p (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank k := by
  obtain ⟨ζ', h1, h2⟩ := power_all hS h 0
  obtain ⟨ζ, ⟨k1, k2⟩, k3⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {ζ | 0 < ζ ∧ ∀ y, ok y → Pt.v ζ 0 ≤ y → Q R (Pt.v ζ 0) y} ⟨ζ', h1, h2⟩
  have e := Cov.place_eq hS h k1 k2 (fun ξ l ξ0 => by
    by_contra c; push Not at c
    exact k3 ξ ⟨ξ0, c⟩ l) i hi hi'
  rw [← e] at hp ⊢
  exact chain_of_full hS h k2 hp k

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
