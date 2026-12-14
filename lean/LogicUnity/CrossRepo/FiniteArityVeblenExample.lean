import LogicUnity.CrossRepo.FiniteArityVeblenCode

/-! Executable checks of the finitary Veblen notation. Every `#eval` runs the
computable `valid`/`less`/`cmp`; `less_spec`, `valid_iff` and `cmp_spec` turn the
outputs into statements about `Ordinal` values. -/
namespace LogicUnity.CrossRepo.FiniteArityVeblenExample

open LogicUnity.CrossRepo.FiniteArityVeblenCode
open LogicUnity.CrossRepo.FiniteArityVeblenCode.Code

def one : Code := node zero 1 zero
def two : Code := node zero 2 zero
def om : Code := node one 1 zero
/-- `ε₀ = φ(1,0)`. -/
def eps0 : Code := atom [one] zero
/-- `φ(ω,0)`, the top of `EffectiveFiniteVeblen`. -/
def phiOmega : Code := atom [om] zero
/-- `Γ₀ = φ(1,0,0)`. -/
def gamma0 : Code := atom [one, zero] zero
def gamma1 : Code := atom [one, zero] one
/-- `φ(1,1,0)`. -/
def phi110 : Code := atom [one, one] zero
/-- `φ(2,0,0)`. -/
def phi200 : Code := atom [two, zero] zero
/-- The Ackermann ordinal `φ(1,0,0,0)`. -/
def ack : Code := atom [one, zero, zero] zero
/-- `φ(ω,0,0,0,0)`. -/
def big : Code := atom [om, zero, zero, zero] zero

-- Normal forms: all valid.
#eval [one, om, eps0, phiOmega, gamma0, gamma1, phi110, phi200, ack, big].map valid

-- Not normal: `φ(Γ₀,0) = Γ₀`, `φ(1,φ(2,0,0),0) = φ(2,0,0)`, `φ(1,0,φ(2,0,0)) = φ(2,0,0)`,
-- `φ(0,Γ₀,0)` (zero head), `φ(1,Γ₀) = ε_Γ₀ = Γ₀`, `φ(1,0,0,φ(1,0,1,0)) = φ(1,0,1,0)`.
-- Expected: all `false`.
#eval [atom [gamma0] zero, atom [one, phi200] zero, atom [one, zero] phi200,
  atom [zero, gamma0] zero, atom [one] gamma0,
  atom [one, zero, zero] (atom [one, zero, one] zero)].map valid
-- Normal although its argument is the Ackermann ordinal: `φ(1,0,0,Ack) > Ack`. Expected `true`.
#eval valid (atom [one, zero, zero] ack)

-- `φ(1,Γ₀,0)` is normal and exceeds `Γ₀`.
#eval (valid (atom [one, gamma0] zero), less gamma0 (atom [one, gamma0] zero))

-- A chain: `ε₀ < φ(ω,0) < Γ₀ < Γ₁ < φ(1,1,0) < φ(2,0,0) < Ackermann < φ(ω,0,0,0,0)`.
-- Expected: all `true`.
#eval [less eps0 phiOmega, less phiOmega gamma0, less gamma0 gamma1, less gamma1 phi110,
  less phi110 phi200, less phi200 ack, less ack big]

-- Converse comparisons and equality. Expected: `false`, `false`, `.gt`, `.eq`.
#eval (less big ack, less gamma0 eps0, cmp ack gamma0, cmp gamma1 gamma1)

-- `φ(Γ₀,1)` is normal; `Γ₁` is the next fixed point of `α ↦ φ(α,0)` after `Γ₀`,
-- so `φ(Γ₀,1) < Γ₁`. Expected: `(true, true)`.
#eval (valid (atom [gamma0] one), less (atom [gamma0] one) gamma1)

theorem gamma0_lt_ack_val : eval gamma0 < eval ack := by
  have h1 : valid gamma0 = true := by
    simp [gamma0, one, valid, less, headOKb, power, Code.isAtom]
  have h2 : valid ack = true := by
    simp [ack, one, valid, less, headOKb, power, Code.isAtom]
  exact (less_spec ((valid_iff _).1 h1) ((valid_iff _).1 h2)).1
    (by simp [gamma0, ack, one, less, cut, firstDiff])

theorem big_lt_svo : eval big < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal :=
  eval_lt_svo big ((valid_iff _).1
    (by simp [big, om, one, valid, less, headOKb, power, Code.isAtom]))

end LogicUnity.CrossRepo.FiniteArityVeblenExample

#print axioms LogicUnity.CrossRepo.FiniteArityVeblenExample.gamma0_lt_ack_val
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenExample.big_lt_svo
