-- Origin: logic-lineages-papers, module R1Calculator.CarlsonSupport; 94 of 244 lines, cut by cut.py.
-- Author: no record of the author.
import Mathlib.Data.Finset.Sort
import R1Calculator.EndpointClosure
import R1Calculator.NotationCoverage

/-! # CarlsonSupport

10 of the 20 declarations of the library file are kept. Used by other files, or end theorems, in the namespace R1Calculator.PureR1:
`ArithmeticR1`, `arithmeticR1_note_iff`, `arithmeticR1_le`, `arithmeticR1_note_refl`,
`arithmeticR1_refl_below`, `arithmeticR1_between`, `arithmeticR1_trans`, `arithmeticR1_cross_cut`,
`lastPrincipal_prefix`.
-/

noncomputable section

namespace R1Calculator.PureR1

/-- The arithmetic candidate on ordinals, using actual normal notations.
Only the left point needs a notation witness. This is NOT a semantic R1
definition or an assumed correctness premise. Its local fixed-point
characterization below normal-notation bounds is proved in `Correctness.lean`. -/
def ArithmeticR1 (a b : Ordinal.{0}) : Prop :=
  ∃ c : NONote, c.repr = a ∧ a ≤ b ∧ b ≤ (endpointNF c).repr

theorem note_repr_injective : Function.Injective NONote.repr := by
  intro a b h
  apply le_antisymm
  · change a.repr ≤ b.repr
    exact h.le
  · change b.repr ≤ a.repr
    exact h.symm.le

/-- At every represented left endpoint the candidate has its exact arithmetic
interval meaning, even when the right point is not supplied as a notation. -/
theorem arithmeticR1_note_iff (a : NONote) (b : Ordinal.{0}) :
    ArithmeticR1 a.repr b ↔ a.repr ≤ b ∧ b ≤ (endpointNF a).repr := by
  constructor
  · rintro ⟨c, hc, hab, hbe⟩
    have he : c = a := note_repr_injective hc
    subst c
    exact ⟨hab, hbe⟩
  · intro h
    exact ⟨a, rfl, h⟩

theorem arithmeticR1_le {a b : Ordinal.{0}} (h : ArithmeticR1 a b) : a ≤ b := by
  obtain ⟨_, _, h, _⟩ := h
  exact h

theorem arithmeticR1_note_refl (a : NONote) : ArithmeticR1 a.repr a.repr :=
  (arithmeticR1_note_iff a a.repr).mpr ⟨le_rfl, repr_le_endpoint a.2⟩

/-- Every actual ordinal in a represented cut has the candidate diagonal atom.
This uses the proved notation-coverage theorem, not notation-only quantifiers. -/
theorem arithmeticR1_refl_below (b : NONote) {a : Ordinal.{0}} (ha : a ≤ b.repr) :
    ArithmeticR1 a a := by
  obtain ⟨c, hc, he⟩ := exists_nf_repr_of_le b.2 ha
  exact he ▸ arithmeticR1_note_refl ⟨c, hc⟩

theorem arithmeticR1_between {a b c : Ordinal.{0}} (hab : ArithmeticR1 a b)
    (hac : a ≤ c) (hcb : c ≤ b) : ArithmeticR1 a c := by
  obtain ⟨d, hd, _, hb⟩ := hab
  exact ⟨d, hd, hac, hcb.trans hb⟩

/-- The candidate is actually transitive: its endpoint-nesting premise has
been proved structurally from the arithmetic recurrence. -/
theorem arithmeticR1_trans {a b c : Ordinal.{0}} (hab : ArithmeticR1 a b)
    (hbc : ArithmeticR1 b c) : ArithmeticR1 a c := by
  obtain ⟨d, hd, hab, hbd⟩ := hab
  obtain ⟨e, he, hbc, hce⟩ := hbc
  have hde : d.repr ≤ e.repr := by simpa only [hd, he] using hab
  have hed : e.repr ≤ (endpointNF d).repr := by simpa only [he] using hbd
  have hend : (endpointNF e).repr ≤ (endpointNF d).repr :=
    endpoint_nested d.2 e.2 hde hed
  exact ⟨d, hd, hab.trans hbc, hce.trans hend⟩

theorem arithmeticR1_cross_cut {a b x y : Ordinal.{0}} (hab : ArithmeticR1 a b)
    (hx : x ≤ a) (hay : a ≤ y) (hyb : y ≤ b) :
    ArithmeticR1 x y ↔ ArithmeticR1 x a := by
  constructor
  · intro hxy
    exact arithmeticR1_between hxy hx hay
  · intro hxa
    exact arithmeticR1_trans hxa (arithmeticR1_between hab hay hyb)

/-- Split off the final principal summand. The prefix is an ACTUAL ordinal,
so it is available as a fixed parameter in an endpoint obstruction. -/
theorem lastPrincipal_prefix : ∀ {a : ONote}, a.NF → a ≠ 0 →
    ∃ ξ : Ordinal.{0}, ξ < a.repr ∧
      a.repr = ξ + Ordinal.omega0 ^ (lastExponent a).repr
  | .zero, _, ha => (ha rfl).elim
  | .oadd e n t, ha, _ => by
      cases t with
      | zero =>
          let ρ : Ordinal.{0} := Ordinal.omega0 ^ e.repr
          let j : Nat := (n : Nat) - 1
          have heq : (ONote.oadd e n ONote.zero).repr = ρ * (j : Ordinal) + ρ := by
            have hn : (n : Nat) = j + 1 :=
              (Nat.sub_add_cancel (Nat.succ_le_of_lt n.pos)).symm
            change ρ * (n : Nat) + 0 = _
            rw [add_zero]
            calc
              ρ * (n : Nat) = ρ * ((j + 1 : Nat) : Ordinal) :=
                congrArg (fun q : Nat => ρ * (q : Ordinal)) hn
              _ = ρ * (j : Ordinal) + ρ := by
                simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          refine ⟨ρ * (j : Ordinal), ?_, heq⟩
          have hp : 0 < ρ := Ordinal.opow_pos _ Ordinal.omega0_pos
          have hlt : ρ * (j : Ordinal) < ρ * (j : Ordinal) + ρ := by
            simpa only [add_zero] using (add_lt_add_iff_left (ρ * (j : Ordinal))).mpr hp
          exact hlt.trans_eq heq.symm
      | oadd d m s =>
          obtain ⟨ξ, hξ, heq⟩ := lastPrincipal_prefix (a := .oadd d m s)
            ha.snd (by intro h; cases h)
          refine ⟨Ordinal.omega0 ^ e.repr * (n : Nat) + ξ, ?_, ?_⟩
          · change Ordinal.omega0 ^ e.repr * (n : Nat) + ξ <
              Ordinal.omega0 ^ e.repr * (n : Nat) + (ONote.oadd d m s).repr
            exact (add_lt_add_iff_left _).mpr hξ
          · change Ordinal.omega0 ^ e.repr * (n : Nat) + (ONote.oadd d m s).repr = _
            rw [heq]
            exact (add_assoc _ _ _).symm

end R1Calculator.PureR1

end
