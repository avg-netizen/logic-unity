import LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite

/-! Examples for the transfinite Veblen notation, and the order facts that follow from the
value semantics.

Codes: `one = 1`, `om = ω`, `eps0 = φ(1@0)(0) = ε₀`, `gamma0 = φ(1@1)(0) = Γ₀`,
`svo = φ(1@ω)(0)`, the small Veblen ordinal (`eval_svo`, proved through
`TransfiniteVeblenCodeFinite.sec_omega_svo`), and `big = φ(1@ε₀)(0)`, whose position is itself
an atom. The `#eval` lines run the executable `valid` and `less` (EXECUTED). -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCodeExample

open Ordinal LogicUnity.CrossRepo.TransfiniteVeblenCodeSem LogicUnity.CrossRepo.TransfiniteVeblenCode
  LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite

def one : Code := .node .zero 1 .zero
def om : Code := .node one 1 .zero
def eps0 : Code := .atom [(.zero, one)] .zero
def eps1 : Code := .atom [(.zero, one)] one
def gamma0 : Code := .atom [(one, one)] .zero
def svo : Code := .atom [(om, one)] .zero
def svo1 : Code := .atom [(om, one), (.zero, one)] .zero
def big : Code := .atom [(eps0, one)] .zero
def bigger : Code := .atom [(big, one)] .zero

#eval [one, om, eps0, eps1, gamma0, svo, svo1, big, bigger].map valid
#eval (less eps0 gamma0, less gamma0 svo, less svo svo1, less svo1 big, less big bigger)
#eval (less gamma0 eps0, less big svo, less bigger big)
-- `φ(1@1)(Γ₀) = Γ₁` is a normal form; `φ(1@0)(Γ₀) = ε_{Γ₀} = Γ₀` is not
#eval (valid (.atom [(one, one)] gamma0), valid (.atom [(.zero, one)] gamma0))

theorem eval_one : eval one = 1 := by simp [one, eval_node, eval_zero]

theorem eval_om : eval om = ω := by simp [om, eval_node, eval_zero, eval_one]

/-- The code `svo` denotes the small Veblen ordinal. -/
theorem eval_svo : eval svo = LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  rw [svo, eval_atom, ← sec_omega_svo]
  simp [ev, eval_om, eval_one, eval_zero, V_cons, V_nil]

/-! ### `less` is a strict linear order on normal forms (through values) -/

theorem less_irrefl' {a : Code} (ha : a.Good) : less a a = false := by
  have := (less_spec ha ha).not.2 (lt_irrefl _)
  simpa using this

theorem less_trans' {a b c : Code} (ha : a.Good) (hb : b.Good) (hc : c.Good)
    (h1 : less a b = true) (h2 : less b c = true) : less a c = true :=
  (less_spec ha hc).2 (((less_spec ha hb).1 h1).trans ((less_spec hb hc).1 h2))

theorem less_trichotomy' {a b : Code} (ha : a.Good) (hb : b.Good) :
    less a b = true ∨ a = b ∨ less b a = true := by
  rcases lt_trichotomy (eval a) (eval b) with h | h | h
  · exact Or.inl ((less_spec ha hb).2 h)
  · exact Or.inr (Or.inl ((eq_spec ha hb).1 h))
  · exact Or.inr (Or.inr ((less_spec hb ha).2 h))

end LogicUnity.CrossRepo.TransfiniteVeblenCodeExample

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeExample.eval_svo
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeExample.less_trichotomy'
