import LogicUnity.CrossRepo.RnSerialMinima
import LogicUnity.CrossRepo.RnPositiveExactNoGap
import LogicUnity.CrossRepo.RnFirstPairWitnessBase

open Ordinal

namespace LogicUnity.CrossRepo.RnExactHorizon

/-- The row-one laws used: reflexive, transitive, right-convex (downward closed). -/
structure Row1Laws (R : Ordinal.{0} → Ordinal.{0} → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  between : ∀ {a b c}, R a c → a ≤ b → b ≤ c → R a b

variable {R : Ordinal.{0} → Ordinal.{0} → Prop}

/-- `a` has a bounded horizon: some `c > a` is not reached. -/
def Bounded (R : Ordinal.{0} → Ordinal.{0} → Prop) (a : Ordinal.{0}) : Prop :=
  ∃ c, a < c ∧ ¬ R a c

/-- The row-one horizon: least `c > a` not reached from `a`. -/
noncomputable def hor (R : Ordinal.{0} → Ordinal.{0} → Prop) (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf {c | a < c ∧ ¬ R a c}

theorem hor_mem {a : Ordinal.{0}} (h : Bounded R a) : a < hor R a ∧ ¬ R a (hor R a) :=
  csInf_mem (s := {c | a < c ∧ ¬ R a c}) h

/-- **Interval law.** For a bounded point, `R a b ↔ b < hor a` above `a`. -/
theorem R_iff_lt_hor (L : Row1Laws R) {a b : Ordinal.{0}} (hB : Bounded R a) (hab : a ≤ b) :
    R a b ↔ b < hor R a := by
  obtain ⟨hgt, hnot⟩ := hor_mem hB
  constructor
  · intro h; by_contra hle; push Not at hle
    exact hnot (L.between h hgt.le hle)
  · intro hb; by_contra hn
    rcases hab.lt_or_eq with hlt | rfl
    · exact (csInf_le' (show b ∈ {c | a < c ∧ ¬ R a c} from ⟨hlt, hn⟩)).not_gt hb
    · exact hn (L.refl _)

/-- An unbounded point reaches everything above it. -/
theorem R_of_not_bounded {a b : Ordinal.{0}} (hB : ¬ Bounded R a) (hab : a < b) : R a b := by
  by_contra h; exact hB ⟨b, hab, h⟩

/-- **Nesting.** A point strictly inside a bounded horizon is bounded, with smaller horizon. -/
theorem hor_nest (L : Row1Laws R) {a b : Ordinal.{0}} (hB : Bounded R a) (hab : a ≤ b)
    (hb : b < hor R a) : Bounded R b ∧ hor R b ≤ hor R a := by
  have hRab := (R_iff_lt_hor L hB hab).2 hb
  have hn : ¬ R b (hor R a) := fun h => (hor_mem hB).2 (L.trans hRab h)
  exact ⟨⟨_, hb, hn⟩, csInf_le' (show hor R a ∈ {c | b < c ∧ ¬ R b c} from ⟨hb, hn⟩)⟩

/-- **Laminarity.** Horizon intervals of bounded points are nested or disjoint. -/
theorem laminar (L : Row1Laws R) {a b : Ordinal.{0}} (hB : Bounded R a) (hab : a ≤ b) :
    hor R a ≤ b ∨ (Bounded R b ∧ hor R b ≤ hor R a) := by
  rcases lt_or_ge b (hor R a) with h | h
  · exact Or.inr (hor_nest L hB hab h)
  · exact Or.inl h

/-! ### Pure R₁ instances -/

theorem pureR1_laws : Row1Laws R1Calculator.PureR1.R1 :=
  ⟨R1Calculator.PureR1.R1_refl, R1Calculator.PureR1.R1_trans,
    fun h hab hbc => R1Calculator.PureR1.R1_between h hab hbc⟩

/-- ε₀ is unbounded in pure R₁ (so a horizon need not exist). -/
theorem epsilon_not_bounded : ¬ Bounded R1Calculator.PureR1.R1 (ε₀ : Ordinal.{0}) :=
  fun ⟨_, hc, hn⟩ => hn (LogicUnity.CrossRepo.RnFirstPairWitness.epsilon_reaches hc.le)

end LogicUnity.CrossRepo.RnExactHorizon
