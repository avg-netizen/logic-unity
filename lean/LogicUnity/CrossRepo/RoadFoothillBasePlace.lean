import LogicUnity.CrossRepo.RoadFoothillBaseMarked
import LogicUnity.CrossRepo.RoadFoothillBaseSize

/-!
# The base with marks: the place is at least the rank of the word 0 3

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`closed_lim`: `Label.closed_loc` with the remark that all values are `m₀` or limits of points `y`; the proof is the same.
`marked_blocks`: so below a power `v ζ 0` of the base with marks that reaches everything the closed terms of one collapse have
values that are ordinals below `ζ`, numbers of blocks. `marked_place`: `ζ` is at least the order type of the collapse of F nested
twice over two points, and `marked_rank`: at least the rank of the word 0 3 in lane B's copying system. `exists_place`: such a
base, and a least such `ζ`, exist.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Jump (Cp ResP)

variable {M : Type*} [LinearOrder M] {P : M → M → M → Prop} {R : M → M → Prop} {lt : M → M → Prop} {m₀ : M} {cd : M → M}

theorem closed_lim [WellFoundedLT M] (H : Rule P lt) (h : Loc P R)
    (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    (h0 : ∀ m, m₀ ≤ m) (cd1 : ∀ v w, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → Lim P w → cd m₀ < w → v < w → lt (cd v) (cd w))
    (cd2 : ∀ v, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → v ≤ cd v)
    (cd3 : ∀ v κ, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → Lim P κ → cd m₀ < κ → v < κ → cd v < κ)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) (hc : cd m₀ < α) :
    ∃ v : C true → M, (∀ t, v t < α) ∧ (∀ t, v t = m₀ ∨ Lim P (v t)) ∧ ∀ s t, CLt s t → v s < v t := by
  obtain ⟨ϑ, h1, h2⟩ := collapse_loc H h big hα hP
  have αl := lim_top_loc H h big hα hP
  have m0 : m₀ < α := by obtain ⟨x, z, hx⟩ := hP; exact (h0 x).trans_lt (H.low _ _ _ hx)
  have A : ∀ {b} (t : C b), Good α (val m₀ cd ϑ t).1 ∧ (val m₀ cd ϑ t).2 < α ∧
      ((val m₀ cd ϑ t).2 = m₀ ∨ (Lim P (val m₀ cd ϑ t).2 ∧ cd m₀ < (val m₀ cd ϑ t).2)) := by
    intro b t
    induction t with
    | nil => exact ⟨trivial, m0, .inl rfl⟩
    | zero => exact ⟨trivial, m0, .inl rfl⟩
    | cons e s l ie is il => exact ⟨⟨ie.1, cd3 _ α is.2.2 αl hc is.2.1, il.1⟩, m0, .inl rfl⟩
    | th e s ie is =>
      have k := h1 _ _ ie.1 (cd3 _ α is.2.2 αl hc is.2.1)
      refine ⟨trivial, k.1, .inr ⟨k.2.2.2, lt_of_le_of_lt ?_ k.2.2.1⟩⟩
      rcases is.2.2 with e0 | e0
      · rw [e0]
      · exact e0.2.le.trans (cd2 _ is.2.2)
  have αc : ∀ (s : C true), cd (val m₀ cd ϑ s).2 < α := fun s => cd3 _ α (A s).2.2 αl hc (A s).2.1
  have lim : ∀ (e : C false) (s : C true), Lim P (val m₀ cd ϑ (.th e s)).2 := fun e s => (h1 _ _ (A e).1 (αc s)).2.2.2
  -- the value of `ϑ` is closed under codes
  have K : ∀ (e : C false) (s c : C true), (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 →
      cd (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 := fun e s c =>
    cd3 _ _ (A c).2.2 (lim e s) ((A (.th e s)).2.2.resolve_left fun e0 => by
      have := (h1 _ _ (A e).1 (αc s)).2.2.1
      exact ((h0 _).trans_lt this).ne' e0).2
  have par : ∀ (e : C false) (s c : C true), Pr c e ∨ c = s → (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 := by
    intro e s c hc
    have k := h1 _ _ (A e).1 (αc s)
    rcases hc with hc | rfl
    · exact pr_val (fun v hv => (cd2 _ (A v).2.2).trans_lt hv) e k.2.1 c hc
    · exact (cd2 _ (A _).2.2).trans_lt k.2.2.1
  have cd1' : ∀ (s t : C true), (val m₀ cd ϑ s).2 < (val m₀ cd ϑ t).2 →
      lt (cd (val m₀ cd ϑ s).2) (cd (val m₀ cd ϑ t).2) := fun s t l =>
    cd1 _ _ (A s).2.2 ((A t).2.2.resolve_left fun e => ((h0 _).trans_lt l).ne' e).1
      ((A t).2.2.resolve_left fun e => ((h0 _).trans_lt l).ne' e).2 l
  have key : ∀ {b} (s t : C b), CLt s t → (b = false → Lt lt (val m₀ cd ϑ s).1 (val m₀ cd ϑ t).1) ∧
      (b = true → (val m₀ cd ϑ s).2 < (val m₀ cd ϑ t).2) := by
    intro b s t l
    induction l with
    | nil_cons e s l => exact ⟨fun _ => .nil_cons _ _ _, nofun⟩
    | tail e s _ ih => exact ⟨fun _ => .tail _ _ (ih.1 rfl), nofun⟩
    | @head t e s l f _ j2 _ i1 i3 =>
      refine ⟨fun _ => .head _ fun c' d' hcd ne => ?_, nofun⟩
      obtain ⟨c, d, k, rfl, rfl⟩ := hd_val t hcd
      cases e0 : f c d with
      | true => exact (i1 c d k e0).1 rfl
      | false => exact absurd ⟨by rw [j2 c d k e0], cd1' _ _ ((i3 c d k e0).2 rfl)⟩ ne
    | zero_th e s => exact ⟨nofun, fun _ => (h0 _).trans_lt (par e s s (.inr rfl))⟩
    | @fst e s e' s' _ _ _ i1 i2 i3 =>
      exact ⟨nofun, fun _ => h2 _ _ _ _ (A e).1 (αc s) (A e').1 (αc s') (.inl (i1.1 rfl))
        (good_val (K e' s') e fun c hc => (i2 c hc).2 rfl) (K e' s' _ (i3.2 rfl))⟩
    | @snd e s s' _ _ _ i1 i2 i3 =>
      exact ⟨nofun, fun _ => h2 _ _ _ _ (A e).1 (αc s) (A e).1 (αc s') (.inr ⟨rfl, cd1' _ _ (i1.2 rfl)⟩)
        (good_val (K e s') e fun c hc => (i2 c hc).2 rfl) (K e s' _ (i3.2 rfl))⟩
    | par_eq hc => exact ⟨nofun, fun _ => par _ _ _ hc⟩
    | par_lt hc _ ih => exact ⟨nofun, fun _ => (ih.2 rfl).trans (par _ _ _ hc)⟩
  exact ⟨fun t => (val m₀ cd ϑ t).2, fun t => (A t).2.1, fun t => (A t).2.2.imp_right And.left, fun s t l => (key s t l).2 rfl⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Label

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Label (Rule Loc C CLt closed_lim Lim rank_of size)
open Pt LogicUnity.FoothillSystems

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- **Numbers of blocks for the closed terms**, below the number of each power that reaches everything. -/
theorem marked_blocks [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ)
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) :
    ∃ f : C true → Ordinal.{0}, (∀ t, f t < ζ) ∧ ∀ s t, CLt s t → f s < f t := by
  classical
  let cd : Mm G → Mm G := fun p => ⟨z (blk p.1) (blk p.1) ⊥, le_rfl⟩
  have L : ∀ p : Mm G, Lim PV p → ∃ a, p.1 = v a 0 := fun p ⟨⟨_, _, a, _, e, _⟩, _⟩ => ⟨a, e⟩
  have mono : ∀ p q : Mm G, (∃ a, q.1 = v a 0) → p < q → blk p.1 < blk q.1 := by
    rintro ⟨p, _⟩ ⟨q, _⟩ ⟨a, e⟩ l
    have e : q = v a 0 := e
    subst e; exact lt_v.1 l
  have main : ∃ v : C true → Mm G, (∀ t, v t < ⟨Pt.v ζ 0, .inl rfl⟩) ∧ (∀ t, v t = ⟨Pt.v 0 0, .inl rfl⟩ ∨ Lim PV (v t)) ∧ ∀ s t, CLt s t → v s < v t := by
    refine closed_lim (m₀ := ⟨v 0 0, .inl rfl⟩) (cd := cd) rule_PV (loc_PV h) (fun m => ?_) (fun m => v_le.2 zero_le) ?_ ?_ ?_
      (α := ⟨v ζ 0, .inl rfl⟩) (fun β l => (hζ β.1 β.2 l).2.2) ⟨⟨v 0 0, .inl rfl⟩, ⟨v ζ 0, .inl rfl⟩, ζ, ζ0, rfl, rfl⟩
      (by show (z (blk (v 0 0 : Pt G)) (blk (v 0 0 : Pt G)) ⊥ : Pt G) < v ζ 0; exact lt_v.2 ζ0)
    · obtain ⟨μ, h1, h2⟩ := power_all hS h (blk m.1)
      exact ⟨⟨v μ 0, .inl rfl⟩, lt_v.2 h1, ⟨⟨v 0 0, .inl rfl⟩, ⟨v μ 0, .inl rfl⟩, μ, (zero_le).trans_lt h1, rfl, rfl⟩,
        fun β l => (h2 β.1 β.2 l).2.2⟩
    · intro p q _ hq _ l
      show lab (z _ _ ⊥) < lab (z _ _ ⊥)
      rw [lab_z, lab_z]; exact mono p q (L q hq) l
    · rintro ⟨p, hp⟩ hp'
      have : ∃ a, p = v a 0 := hp'.elim (fun e => ⟨0, congrArg Subtype.val e⟩) fun k => L _ k.1
      obtain ⟨a, rfl⟩ := this
      exact v_le.2 le_rfl
    · rintro p ⟨q, _⟩ _ hq _ l
      have := mono p _ (L _ hq) l
      obtain ⟨a, e⟩ := L _ hq
      have e : q = v a 0 := e
      subst e; exact lt_v.2 this
  obtain ⟨f, f1, f2, f3⟩ := main
  have pow : ∀ t, ∃ a, (f t).1 = v a 0 := fun t => (f2 t).elim (fun e => ⟨0, congrArg Subtype.val e⟩) (L _)
  refine ⟨fun t => blk (f t).1, fun t => mono _ _ ⟨ζ, rfl⟩ (f1 t), fun s t l => mono _ _ (pow t) (f3 s t l)⟩

/-- **At least the size of F nested twice.** -/
theorem marked_place [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ)
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn 1).D (Fin 2) E) : Ordinal.type (α := E) (· < ·) ≤ ζ := by
  obtain ⟨f, f1, f2⟩ := marked_blocks hS h ζ0 hζ
  rw [← RoadFootRankAll.start_eq 1 K]; exact rank_of f f1 f2

/-- **At least the rank of the word 0 3 in the copying system.** -/
theorem marked_rank [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ)
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) : (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank ≤ ζ := by
  obtain ⟨f, f1, f2⟩ := marked_blocks hS h ζ0 hζ
  exact rank_of f f1 f2

/-- There is such a base, with a least `ζ > 0` whose power reaches everything. -/
theorem exists_place : ∃ (G : Type 1) (_ : LinearOrder G) (_ : OrderBot G) (R : Mm G → Mm G → Prop) (ζ : Ordinal.{0}), ResP PM R ∧
    (0 < ζ ∧ ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) ∧ (∀ ξ < ζ, 0 < ξ → ∃ y, ok y ∧ v ξ 0 ≤ y ∧ ¬ Q R (v ξ 0) y) ∧
    (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank ≤ ζ := by
  obtain ⟨G, _, _, _, _, S, hS⟩ := exists_gap
  obtain ⟨R, h⟩ := RoadFoothillsMinimal.exists_resP (M := Mm G) (P := PM)
  obtain ⟨ζ', h1, h2⟩ := power_all hS h 0
  obtain ⟨ζ, ⟨k1, k2⟩, k3⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {ζ | 0 < ζ ∧ ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y} ⟨ζ', h1, h2⟩
  refine ⟨G, inferInstance, inferInstance, R, ζ, h, ⟨k1, k2⟩, fun ξ l ξ0 => ?_, marked_rank hS h k1 k2⟩
  by_contra c; push Not at c
  exact k3 ξ ⟨ξ0, c⟩ l

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
