import LogicUnity.CrossRepo.RoadFoothillBaseLowering

/-!
# Points that reach everything, for bases that are not the ordinals

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`exists_all`: lane F's `RoadFoothillsMinimal.universal` for every well-order in which initial segments are small and small sets
are bounded. `power_all`: in the base of `RoadFoothillBaseBlocks` there are powers beyond each block that reach everything. So
the hypotheses of `lowering` are met: such a power reaches values with labels that are not below it (`lowering_met`).
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Pt

theorem exists_all {M : Type 1} [LinearOrder M] [WellFoundedLT M] [sm : ∀ m : M, Small.{0} (Set.Iio m)]
    (bd : ∀ (J : Type) (f : J → M), ∃ m, ∀ j, f j < m) {P : M → M → M → Prop} {R : M → M → Prop} (h : ResP P R) (ξ : M) :
    ∃ κ, ξ < κ ∧ ∀ β, κ ≤ β → R κ β := by
  classical
  have step : ∀ α : M, ∃ α', α < α' ∧ ∀ (n : ℕ) (z : Fin n → M), ∃ w, Cp P R z w ∧ (∀ a, w a < α') ∧ ∀ a, z a < α → w a = z a := by
    intro α
    let J : Type := Σ n : ℕ, (Fin n → Option (Shrink.{0} (Set.Iio α))) × (Fin n → Fin n → Prop) × (Fin n → Fin n → Fin n → Prop) ×
      (Fin n → Fin n → Prop)
    let code : ∀ n : ℕ, (Fin n → M) → J := fun n z => ⟨n, fun a =>
      if hz : z a < α then some (equivShrink _ ⟨z a, hz⟩) else none, fun a b => z a < z b, fun a b c => P (z a) (z b) (z c),
      fun a b => R (z a) (z b)⟩
    let pick : ∀ j : J, Fin j.1 → M := fun j => if hj : ∃ z, code j.1 z = j then hj.choose else fun _ => α
    obtain ⟨α', hα'⟩ := bd (Option (Σ j : J, Fin j.1)) fun | none => α | some q => pick q.1 q.2
    refine ⟨α', hα' none, fun n z => ?_⟩
    have hj : ∃ z', code n z' = code n z := ⟨z, rfl⟩
    have e1 : pick (code n z) = hj.choose := dif_pos hj
    have e2 := hj.choose_spec
    refine ⟨hj.choose, ?_, fun a => ?_, fun a ha => ?_⟩
    · generalize hj.choose = w at e2
      obtain ⟨-, h⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e2).2)
      obtain ⟨h1, h⟩ := Prod.mk.inj h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      exact ⟨fun a b => (iff_of_eq (congrFun (congrFun h1 a) b)).symm,
        fun a b d => (iff_of_eq (congrFun (congrFun (congrFun h2 a) b) d)).symm,
        fun a b => (iff_of_eq (congrFun (congrFun h3 a) b)).symm⟩
    · have := hα' (some ⟨code n z, a⟩)
      simp only at this; rw [e1] at this; exact this
    · generalize hj.choose = w at e2
      have h1 := congrFun (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e2).2)).1 a
      simp only [ha, dif_pos] at h1
      split_ifs at h1 with h2
      · simpa using h1
  choose s s1 s3 using step
  let t : ℕ → M := fun n => s^[n] (s ξ)
  have t1 : ∀ n, t (n + 1) = s (t n) := fun n => Function.iterate_succ_apply' _ _ _
  have tm : StrictMono t := strictMono_nat_of_lt_succ fun n => by rw [t1]; exact s1 _
  obtain ⟨κ, k1, k2⟩ := (wellFounded_lt (α := M)).has_min {m | ∀ n, t n < m} (bd ℕ t)
  have lt_ex : ∀ x < κ, ∃ n, x < t n := fun x hx => by
    by_contra q
    push Not at q
    exact k2 x (fun n => (tm (Nat.lt_succ_self n)).trans_le (q _)) hx
  refine ⟨κ, (s1 ξ).trans (k1 0), fun β hβ => (h _ _).2 ⟨hβ, fun A _ z hz => ?_⟩⟩
  obtain ⟨N, hN⟩ : ∃ n, ∀ a, z a < κ → z a < t n := by
    have hh : ∀ a, ∃ n, z a < κ → z a < t n := fun a => by
      by_cases k : z a < κ
      · obtain ⟨n, hn⟩ := lt_ex _ k; exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h k⟩
    choose n hn using hh
    obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
    exact ⟨N, fun a ha => (hn a ha).trans_le (tm.monotone (hN ⟨a, rfl⟩))⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨w, w1, w2, w3⟩ := s3 (t N) m (z ∘ e.symm)
  refine ⟨w ∘ e, ?_, fun a => ((w2 _).trans_eq (t1 N).symm).trans (k1 _), fun a ha => ?_⟩
  · have := w1.comp e
    simpa [Function.comp_assoc] using this
  · have := w3 (e a) (by simpa using hN a ha)
    simpa using this

variable {G : Type 1} [LinearOrder G] [OrderBot G] [Small.{0} G]

instance (m : Mm G) : Small.{0} (Set.Iio m) := by
  let T := Set.Iic (blk m.1) × ℕ × Set.Iic (blk m.1) × G
  have : Small.{0} (Set.Iic (blk m.1)) := Ordinal.small_Iic _
  refine small_of_injective (β := T) (f := fun p => (⟨blk p.1.1, blk_le (le_of_lt p.2)⟩, kd p.1.1,
    ⟨nx p.1.1, (nx_le p.1.2).trans (blk_le (le_of_lt p.2))⟩, dx p.1.1)) ?_
  rintro ⟨⟨p, hp⟩, h1⟩ ⟨⟨q, hq⟩, h2⟩ e
  have e1 : blk p = blk q := congrArg (fun t : T => t.1.1) e
  have e2 : kd p = kd q := congrArg (fun t : T => t.2.1) e
  have e3 : nx p = nx q := congrArg (fun t : T => t.2.2.1.1) e
  have e4 : dx p = dx q := congrArg (fun t : T => t.2.2.2) e
  have : p = q := by cases p <;> cases q <;> simp_all
  subst this; rfl

/-- Beyond each block there is a power that reaches everything. -/
theorem power_all [WellFoundedLT G] {S : G → G → Prop} (hS : Gap S) {R : Mm G → Mm G → Prop} (h : ResP PM R) (a : Ordinal.{0}) :
    ∃ ζ, a < ζ ∧ ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y := by
  obtain ⟨⟨p, hp⟩, k1, k2⟩ := exists_all (M := Mm G) (fun J f => ⟨⟨v (Order.succ (⨆ j, blk (f j).1)) 0, .inl rfl⟩, fun j =>
    lt_v.2 (Order.lt_succ_of_le (le_ciSup (f := fun j => blk (f j).1) (Ordinal.bddAbove_of_small) j))⟩) h ⟨n a, trivial⟩
  have k1 : n a < p := k1
  have all : ∀ y, ok y → p ≤ y → Q R p y := fun y hy l => ⟨hp, hy, k2 ⟨y, hy⟩ l⟩
  have far : Q R p (v (Order.succ (blk p)) 0) := all _ (.inl rfl) (lt_v.2 (Order.lt_succ _)).le
  have ap : a < blk p := by
    by_contra q; exact k1.not_ge (le_n.2 (not_lt.1 q))
  suffices ∃ b, p = v b 0 by
    obtain ⟨b, rfl⟩ := this; exact ⟨b, ap, all⟩
  have no : ∀ y : Pt G, blk y ≤ blk p → v (Order.succ (blk p)) 0 ≠ y := fun y hy e => by
    rw [← e] at hy; exact (Order.lt_succ (blk p)).not_ge hy
  cases p with
  | v b x =>
    by_cases hx : x = 0
    · exact ⟨b, by rw [hx]⟩
    · exact absurd (Q_v h hx far) (no _ le_rfl)
  | w b => exact absurd (Q_w h far) (no _ le_rfl)
  | n b => exact absurd (Q_n h far) (no _ le_rfl)
  | z b x d =>
    by_cases hd : d = ⊥
    · subst hd
      by_cases hx : x = 0
      · subst hx; exact absurd (Q_z0 h far) (no _ le_rfl)
      · exact absurd ((Q_c h hS hp hx (show ok (v _ 0 : Pt G) from .inl rfl)).1 far).2 (Order.lt_succ b).not_ge
    · obtain ⟨d', e, -⟩ := (Q_z h hS hp hd).1 far
      exact absurd e (no _ le_rfl)

/-- The hypotheses of `lowering` are met. -/
theorem lowering_met : ∃ (G : Type 1) (_ : LinearOrder G) (_ : OrderBot G) (_ : WellFoundedLT G) (S : G → G → Prop)
    (R : Mm G → Mm G → Prop) (ζ c s : Ordinal.{0}), Gap S ∧ ResP PM R ∧ ζ ≤ s ∧ s < c ∧ Q R (v ζ 0) (v c s) := by
  obtain ⟨G, i1, i2, i3, i4, S, hS⟩ := exists_gap
  obtain ⟨R, hR⟩ := RoadFoothillsMinimal.exists_resP (M := Mm G) (P := PM)
  obtain ⟨ζ, -, h⟩ := power_all hS hR 0
  exact ⟨G, i1, i2, i3, S, R, ζ, Order.succ ζ, ζ, hS, hR, le_rfl, Order.lt_succ ζ,
    h _ (.inr (Order.lt_succ ζ)) (v_le.2 (Order.le_succ ζ))⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
