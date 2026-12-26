import LogicUnity.CrossRepo.RoadFoothillBaseLeast

/-!
# A segment of the ordinals in which every finite picture occurs

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`Gap S`: `S` is `≤₁` over the order `G` alone; every finite picture with the four laws occurs beyond every point; and each point
except the least loses somewhere. `exists_gap`: the ordinals below the least `κ > 0` that reaches everything are such an order.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP)
open Region (refl le trans lost region bot_iff)
open Label (On copy_on)
open RoadFoothillsMinimal (Laws exists_resP order_alone universal)

structure Gap {G : Type 1} [LinearOrder G] [OrderBot G] (S : G → G → Prop) : Prop where
  res : ResP (fun _ _ _ => False) S
  all : ∀ {ι : Type 1} [Finite ι] [LinearOrder ι] {r : ι → ι → Prop}, Laws r → ∀ d₀ : G,
    ∃ f : ι → G, StrictMono f ∧ (∀ i, d₀ < f i) ∧ ∀ i j, r i j ↔ S (f i) (f j)
  fin : ∀ d : G, d ≠ ⊥ → ∃ e, d < e ∧ ¬ S d e

theorem exists_gap : ∃ (G : Type 1) (_ : LinearOrder G) (_ : OrderBot G) (_ : WellFoundedLT G) (_ : Small.{0} G) (S : G → G → Prop),
    Gap S := by
  classical
  obtain ⟨S, hS⟩ := exists_resP (M := Ordinal.{0}) (P := fun _ _ _ => False)
  have ex : ∃ κ : Ordinal.{0}, 0 < κ ∧ ∀ β, κ ≤ β → S κ β := (universal hS id 0).imp fun _ k => ⟨k.1, k.2.2⟩
  obtain ⟨κ, ⟨k0, k1⟩, k2⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {κ | 0 < κ ∧ ∀ β, κ ≤ β → S κ β} ex
  have lim : ∀ m < κ, Order.succ m < κ := fun m hm => by
    refine lt_of_le_of_ne (Order.succ_le_of_lt hm) fun e => ?_
    have := succ_iso hS hm (fun x hx => e ▸ Order.succ_le_of_lt hx) (k1 (Order.succ κ) (Order.le_succ κ))
    exact (Order.lt_succ κ).ne' this
  letI : OrderBot (Set.Iio κ) := { bot := ⟨0, k0⟩, bot_le := fun x => (zero_le : (0 : Ordinal) ≤ x.1) }
  refine ⟨Set.Iio κ, inferInstance, inferInstance, inferInstance, Ordinal.small_Iio κ, fun a b => S a.1 b.1, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · intro k
      refine ⟨le hS k, fun A _ z hz => ?_⟩
      obtain ⟨w, w1, w2, w3⟩ := ((hS _ _).1 k).2 A (fun a => (z a).1) hz
      exact ⟨fun a => ⟨w a, (w2 a).trans α.2⟩, ⟨w1.1, fun _ _ _ => Iff.rfl, w1.2.2⟩, w2, fun a ha => Subtype.ext (w3 a ha)⟩
    · rintro ⟨l, k⟩
      refine (hS _ _).2 ⟨l, fun A _ z hz => ?_⟩
      obtain ⟨w, w1, w2, w3⟩ := k A (fun a => ⟨z a, (hz a).trans β.2⟩) hz
      exact ⟨fun a => (w a).1, ⟨w1.1, fun _ _ _ => Iff.rfl, w1.2.2⟩, w2, fun a ha => congrArg Subtype.val (w3 a ha)⟩
  · intro ι _ _ r hr d₀
    obtain ⟨f, f1, f2⟩ := order_alone hr hS
    -- shift the picture beyond `d₀`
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
        refine ⟨m - θ, Ordinal.add_sub_cancel_of_le (le_trans ?_ h1)⟩
        simp
    let β : Ordinal.{0} := max κ (Order.succ (⨆ i, θ + f i))
    have hb : ∀ i, θ + f i < β := fun i => lt_of_lt_of_le (Order.lt_succ_of_le
      (le_ciSup (f := fun i => θ + f i) (Set.finite_range _).bddAbove i)) (le_max_right _ _)
    obtain ⟨g, g1, g2, g3⟩ := copy_on hS (k1 β (le_max_left _ _)) (G := insert d₀.1 (Set.range fun i => θ + f i))
      ((Set.finite_range _).insert _) (by
        rintro x (rfl | ⟨i, rfl⟩)
        · exact lt_of_lt_of_le d₀.2 (le_max_left _ _)
        · exact hb i)
    have mem : ∀ i, θ + f i ∈ insert d₀.1 (Set.range fun i => θ + f i) := fun i => .inr ⟨i, rfl⟩
    refine ⟨fun i => ⟨g (θ + f i), g2 _ (mem i)⟩, fun i j l => ?_, fun i => ?_, fun i j => ?_⟩
    · exact (g1.1 _ (mem i) _ (mem j)).1 (by simpa using f1 l)
    · have := (g1.1 _ (.inl rfl) _ (mem i)).1 ((Order.lt_succ d₀.1).trans_le (by simp [θ]))
      rwa [g3 _ (.inl rfl) d₀.2] at this
    · exact (f2 i j).trans ((sh _ _).trans (g1.2.2 _ (mem i) _ (mem j)))
  · intro d hd
    have d0 : 0 < d.1 := pos_iff_ne_zero.2 fun e => hd (Subtype.ext e)
    by_contra q
    push Not at q
    refine k2 d.1 ⟨d0, ?_⟩ d.2
    have dk : S d.1 κ := by
      by_contra q'
      obtain ⟨m, m1, m2⟩ := lost hS d.2 q'
      have l := lim _ (max_lt m1 d.2)
      exact m2 _ ((le_max_left _ _).trans_lt (Order.lt_succ (max m d.1))) (q ⟨_, l⟩ (show d.1 < Order.succ (max m d.1) from (le_max_right _ _).trans_lt (Order.lt_succ (max m d.1))))
    intro β hβ
    rcases le_total κ β with l | l
    · exact trans hS dk (k1 β l)
    · exact hS.mid dk hβ l

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
