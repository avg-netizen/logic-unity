import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevPair

/-!
# Ordinals with room for a recursion

`LimC d`: d is closed and a limit of closed ordinals. `Room D E s`: s is an increasing sequence of length D·D + 1 of such
ordinals between D and E. `Ample E`: there is one for each D below E.

`ample_card`: uncountable cardinals are ample. `exists_ample`: below a regular uncountable cardinal the ample ordinals are
cofinal; so there are ample ordinals between a cardinal and its successor.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal

set_option autoImplicit false

universe u

/-- A closed limit of closed ordinals. -/
def LimC (d : Ordinal.{u}) : Prop := Closed d ∧ ∀ x < d, ∃ c, x < c ∧ c < d ∧ Closed c

/-- An increasing sequence of closed limits of closed ordinals. -/
structure Room (D E : Ordinal.{u}) (s : Ordinal.{u} → Ordinal.{u}) : Prop where
  lo : ∀ x ≤ D * D, D < s x
  hi : ∀ x ≤ D * D, s x < E
  lim : ∀ x ≤ D * D, LimC (s x)
  mono : ∀ x y, x < y → y ≤ D * D → s x < s y

/-- There is room above each smaller ordinal. -/
def Ample (E : Ordinal.{u}) : Prop := ∀ D < E, ∃ s, Room D E s

theorem Ample.lt_closed {E : Ordinal.{u}} (h : Ample E) {a : Ordinal.{u}} (ha : a < E) : ∃ d, a < d ∧ d < E ∧ Closed d := by
  obtain ⟨s, hs⟩ := h a ha
  exact ⟨s 0, hs.lo 0 zero_le, hs.hi 0 zero_le, (hs.lim 0 zero_le).1⟩

/-- An ample ordinal above 0 is closed. -/
theorem Ample.closed {E : Ordinal.{u}} (h : Ample E) (h0 : 0 < E) : Closed E := by
  refine ⟨(lim_iff E).mpr ⟨h0.ne', ?_⟩, fun a ha b hb => ?_⟩
  · refine isSuccPrelimit_iff_omega0_dvd.mp (Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => ?_)
    obtain ⟨c, c1, c2, -⟩ := h.lt_closed hx
    exact (Order.succ_le_of_lt c1).trans_lt c2
  · obtain ⟨c, c1, c2, c3⟩ := h.lt_closed (max_lt ha hb)
    obtain ⟨p, p1, p2⟩ := c3.2 a ((le_max_left _ _).trans_lt c1) b ((le_max_right _ _).trans_lt c1)
    exact ⟨p, p1.trans c2, p2⟩

/-- The least possible sequence. -/
noncomputable def sq (D x : Ordinal.{u}) : Ordinal.{u} := sInf {d | LimC d ∧ D < d ∧ ∀ y : Iio x, sq D y.1 < d}
termination_by x
decreasing_by exact y.2

section Regular
variable {κ : Cardinal.{u}} (r : κ.IsRegular) (h : ℵ₀ < κ)
include r h

theorem room_regular {D : Ordinal.{u}} (hD : D < κ.ord) : Room D κ.ord (sq D) := by
  have key : ∀ x < κ.ord, sq D x < κ.ord ∧ LimC (sq D x) ∧ D < sq D x ∧ ∀ y : Iio x, sq D y.1 < sq D x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      obtain ⟨s, s1, s2⟩ := bound r hx (sq D) fun y hy => (ih y hy (hy.trans hx)).1
      obtain ⟨d, d1, d2, d3⟩ := exists_closed r h (max_lt hD s1)
      have m : d ∈ {d | LimC d ∧ D < d ∧ ∀ y : Iio x, sq D y.1 < d} :=
        ⟨d3, (le_max_left _ _).trans_lt d1, fun y => (s2 y.1 y.2).trans_lt ((le_max_right _ _).trans_lt d1)⟩
      have := csInf_mem (s := {d | LimC d ∧ D < d ∧ ∀ y : Iio x, sq D y.1 < d}) ⟨d, m⟩
      rw [sq]
      exact ⟨(csInf_le' m).trans_lt d2, this⟩
  have sm : D * D < κ.ord := isPrincipal_mul_ord h.le hD hD
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x y l hy => ?_⟩
  · exact (key x (hx.trans_lt sm)).2.2.1
  · exact (key x (hx.trans_lt sm)).1
  · exact (key x (hx.trans_lt sm)).2.1
  · exact (key y (hy.trans_lt sm)).2.2.2 ⟨x, l⟩

/-- **Ample ordinals are cofinal below κ.** -/
theorem exists_ample {a : Ordinal.{u}} (ha : a < κ.ord) : ∃ E, a < E ∧ E < κ.ord ∧ Ample E := by
  have hκ := closed_card h
  have hF : ∀ D < κ.ord, D < sq D (D * D) + 1 ∧ sq D (D * D) + 1 < κ.ord := by
    intro D hD
    have R := room_regular r h hD
    exact ⟨(R.lo _ le_rfl).trans (lt_add_of_pos_right _ one_pos), by simpa using hκ.nat (R.hi _ le_rfl) 1⟩
  obtain ⟨E, e1, e2, e3⟩ := close r h (F := fun D => sq D (D * D) + 1) hF ha
  · refine ⟨E, e1, e2, fun D hD => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := e3 D hD
    have R := room_regular r h (c2.trans e2)
    have le : D * D ≤ c * c := mul_le_mul' c1.le c1.le
    refine ⟨sq c, fun x hx => c1.trans (R.lo x (hx.trans le)), fun x hx => ?_, fun x hx => R.lim x (hx.trans le),
      fun x y l hy => R.mono x y l (hy.trans le)⟩
    refine lt_of_le_of_lt ?_ ((lt_add_of_pos_right _ one_pos).trans c3)
    rcases (hx.trans le).lt_or_eq with l | l
    · exact (R.mono _ _ l le_rfl).le
    · rw [l]

end Regular

/-- **Uncountable cardinals are ample.** -/
theorem ample_card {κ : Cardinal.{u}} (h : ℵ₀ < κ) : Ample κ.ord := by
  intro D hD
  have R := room_regular (κ := Order.succ (max D.card ℵ₀)) (D := D) (isRegular_succ (le_max_right _ _))
    ((le_max_right _ _).trans_lt (Order.lt_succ _)) (lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _)))
  exact ⟨_, R.lo, fun x hx => (R.hi x hx).trans_le (ord_le_ord.mpr (Order.succ_le_of_lt (max_lt (lt_ord.mp hD) h))),
    R.lim, R.mono⟩

end LogicUnity.CrossRepo.MainCoitPart
