-- Origin: logic-lineages-papers, module R1Calculator.Ordinal; 91 of 178 lines, cut by cut.py.
-- Author: no record of the author.
import Mathlib.SetTheory.Ordinal.Notation

/-! # Ordinal

18 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace R1Calculator:
`lastExponent`, `principalSum`, `endpoint`, `endpoint_zero`, `lastExponent_nf`, `principalSum_nf`,
`endpointNF`, `endpoint_principal_repr`, `repr_le_endpoint`.
-/

namespace R1Calculator

open ONote

/-- The final exponent of a Cantor-normal-form notation; zero is assigned zero. -/
def lastExponent : ONote → ONote
  | .zero => 0
  | .oadd e _ .zero => e
  | .oadd _ _ a => lastExponent a

/-- Sum of the endpoints of the principal summands, retaining natural coefficients.
`ONote.mulNat u n` denotes `u * n`, not `n * u`. -/
def principalSum : ONote → ONote
  | .zero => 0
  | .oadd e n a =>
      ONote.mulNat (.oadd e 1 0 + principalSum e) (n : ℕ) + principalSum a

/-- The arithmetic endpoint recurrence, defined structurally on raw syntax. -/
def endpoint (a : ONote) : ONote :=
  a + principalSum (lastExponent a)

/-- Principal summands in order, expanded only for the mathematical specification. -/
def principalSummands : ONote → List ONote
  | .zero => []
  | .oadd e n a => List.replicate (n : ℕ) (.oadd e 1 0) ++ principalSummands a

@[simp] theorem lastExponent_zero : lastExponent 0 = 0 := rfl

@[simp] theorem principalSum_zero : principalSum 0 = 0 := rfl

@[simp] theorem endpoint_zero : endpoint 0 = 0 := rfl

@[simp] theorem principalSummands_zero : principalSummands 0 = [] := rfl

@[simp] theorem lastExponent_principal (e : ONote) :
    lastExponent (.oadd e 1 0) = e := rfl

theorem lastExponent_nf : ∀ {a : ONote}, NF a → NF (lastExponent a)
  | .zero, _ => NF.zero
  | .oadd _ _ a, h => by
      cases a with
      | zero => exact h.fst
      | oadd e n b => exact lastExponent_nf (a := .oadd e n b) h.snd

theorem principalSum_nf : ∀ {a : ONote}, NF a → NF (principalSum a)
  | .zero, _ => NF.zero
  | .oadd e _ a, h => by
      haveI : NF e := h.fst
      haveI : NF (principalSum e) := principalSum_nf h.fst
      haveI : NF (principalSum a) := principalSum_nf h.snd
      exact ONote.add_nf _ _

theorem endpoint_nf {a : ONote} (h : NF a) : NF (endpoint a) := by
  haveI : NF a := h
  haveI : NF (principalSum (lastExponent a)) :=
    principalSum_nf (lastExponent_nf h)
  exact ONote.add_nf _ _

/-- Public executable endpoint on intrinsically normal input, with normal output. -/
def endpointNF (a : NONote) : NONote :=
  ⟨endpoint a.1, endpoint_nf a.2⟩

@[simp] theorem endpointNF_val (a : NONote) :
    (endpointNF a).1 = endpoint a.1 := rfl

theorem endpoint_principal_repr (e : ONote) (h : NF e) :
    (endpoint (.oadd e 1 0)).repr =
      (ONote.oadd e 1 0).repr + (principalSum e).repr := by
  haveI : NF e := h
  haveI : NF (principalSum e) := principalSum_nf h
  change (.oadd e 1 0 + principalSum e).repr = _
  exact ONote.repr_add _ _

/-- Compressed right-natural multiplication equals the ordered sum of endpoints
of the expanded principal summands. This is an equality in `Ordinal`. -/
theorem principalSum_repr : ∀ {a : ONote}, NF a →
    (principalSum a).repr =
      ((principalSummands a).map (fun r => (endpoint r).repr)).sum
  | .zero, _ => by simp [principalSum, principalSummands]
  | .oadd e n a, h => by
      haveI : NF e := h.fst
      haveI : NF a := h.snd
      haveI : NF (principalSum e) := principalSum_nf h.fst
      haveI : NF (principalSum a) := principalSum_nf h.snd
      calc
        (principalSum (.oadd e n a)).repr =
            ((ONote.oadd e 1 0).repr + (principalSum e).repr) * (n : ℕ) +
              (principalSum a).repr := by
          simp only [principalSum, ONote.mulNat_eq_mul, ONote.repr_add,
            ONote.repr_mul, ONote.repr_ofNat]
        _ = (endpoint (.oadd e 1 0)).repr * (n : ℕ) +
            ((principalSummands a).map (fun r => (endpoint r).repr)).sum := by
          rw [endpoint_principal_repr e h.fst, principalSum_repr h.snd]
        _ = ((principalSummands (.oadd e n a)).map
            (fun r => (endpoint r).repr)).sum := by
          simp only [principalSummands, List.map_append, List.map_replicate,
            List.sum_append, List.sum_replicate, Ordinal.nsmul_eq_mul]

/-- Wilken's endpoint recursion in ordinal denotation, with the zero case included.
The semantic identification with pure R1 is not assumed by this theorem. -/
theorem endpoint_recursion {a : ONote} (h : NF a) :
    (endpoint a).repr = a.repr +
      ((principalSummands (lastExponent a)).map (fun r => (endpoint r).repr)).sum := by
  haveI : NF a := h
  haveI : NF (principalSum (lastExponent a)) :=
    principalSum_nf (lastExponent_nf h)
  rw [endpoint, ONote.repr_add, principalSum_repr (lastExponent_nf h)]

theorem repr_le_endpoint {a : ONote} (h : NF a) :
    a.repr ≤ (endpoint a).repr := by
  rw [endpoint_recursion h]
  exact le_self_add

end R1Calculator
