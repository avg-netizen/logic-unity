import LogicUnity.CrossRepo.RoadCrossRootPlainRunNames

/-! # The joint class as a whole, as statements

Statements only, no proofs. They depend only on mathlib and on definitions of the namespace `Plain`. They belong to section 3 of the exposition and to appendix C. Proofs:
`RoadCrossRootPlainRunJointProof` (`jointResults`).

The class: `OrdZ`, that is `Joint` (closure properties, `RoadCrossRootPlainBlocks`) over the blocks `RecBlock` of the recursive class. It is contained in `OrdP` and so in `OrdW`; hence every tape of
it has exactly one rank, two of its tapes are compared by the program of `PlainMain.CompareKnown`, and sums, products and powers have tapes in `OrdW` by `PlainArith.TapesClosed`. What
is stated here is what holds for the class itself.

The exposition describes the ranks by normal terms. Here the parts of an ordinal are used in their place (`PlainCount.Parts`: the powers of ω, in non-increasing order, whose sum it is). -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainJoint

open PlainMain PlainMore PlainCount
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}

/-- **The joint class.** -/
def OrdZ : Tape → Prop := Joint RecBlock
/-- x is a rank of the joint class. -/
def RankZ (x : O) : Prop := ∃ P, OrdZ P ∧ PlainRank P x
/-- x is a rank of the recursive class. (`PlainArith.RanksOfClass` says which ordinals these are.) -/
def RankRec (x : O) : Prop := ∃ P, RecTape P ∧ PlainRank P x

/-- **Its place**: it contains the recursive class and lies in `OrdP` and in `OrdK`; all three inclusions are strict. -/
def JointPlace : Prop := (∀ P, RecTape P → OrdZ P) ∧ (∀ P, OrdZ P → OrdP P ∧ OrdK P) ∧
  (∃ P, OrdZ P ∧ ¬ RecTape P) ∧ (∃ P, OrdP P ∧ ¬ OrdZ P) ∧ ∃ P, OrdK P ∧ ¬ OrdZ P
/-- **Two of its starting points**: a valid tape for which rule 5 is never used, at any depth of the recursion, has a rank below ε₀; the tape with an assembled block has the rank that the
definition of `Assembled` gives, and it is below ε_(ω^ω). (That these tapes are in the class is part of the definition of `Joint` and is not stated here.) -/
def JointPieces : Prop := (∀ P, Valid P → (∀ Q, Reached P Q → rule Q ≠ 5) → ∃ x < ε₀, PlainRank P x) ∧
  ∀ U x, Assembled U x → Valid (stem ++ U) ∧ PlainRank (stem ++ U) x ∧ x < ε_ (ω^(ω:O))
/-- An exponent that occurs: it is below ε_(ω^ω), or it is d+n with a natural number n and a rank d of the recursive class. -/
def Occurs (e : O) : Prop := e < ε_ (ω^(ω:O)) ∨ ∃ (d : O) (n : ℕ), RankRec d ∧ e = d+n
/-- **The ranks of the class**: the ordinals all of whose parts are ω^e with an exponent that occurs. So C is one, and C·C is none. -/
def JointRanks : Prop := (∀ x : O, RankZ x ↔ ∃ l, Parts l x ∧ ∀ p ∈ l, ∃ e : O, p = ω^e ∧ Occurs e) ∧ RankZ C ∧ ¬ RankZ (C*C)
/-- **A test for the class**, in the sense of `Tested`: it halts on every valid tape with a rank, and it is never wrong. -/
def JointTested : Prop := Tested OrdZ
/-- **Canonical tapes**: a partial recursive function that halts exactly on the tapes of the class, returns a tape of the class with the same rank, and returns the same tape for two tapes exactly if they
have the same rank. -/
def JointCanon : Prop := ∃ f : Tape →. Tape, Partrec f ∧ (∀ P, (f P).Dom ↔ OrdZ P) ∧ (∀ P, ∀ R ∈ f P, OrdZ R ∧ ∃ x, PlainRank P x ∧ PlainRank R x) ∧
  ∀ P Q, ∀ R ∈ f P, ∀ S ∈ f Q, (R = S ↔ ∃ x, PlainRank P x ∧ PlainRank Q x)
/-- A program for an operation inside the class: from two tapes of the class with the ranks x and y it finds a tape of the class with the rank `op x y`, if there is one, and otherwise it does not halt. -/
def InsideZ (op : O → O → O) : Prop := ∃ f : Tape × Tape →. Tape, Partrec f ∧
  (∀ P Q x y, OrdZ P → OrdZ Q → PlainRank P x → PlainRank Q y → ((f (P,Q)).Dom ↔ RankZ (op x y))) ∧
  ∀ P Q, ∀ R ∈ f (P,Q), OrdZ P ∧ OrdZ Q ∧ OrdZ R ∧ ∃ x y, PlainRank P x ∧ PlainRank Q y ∧ PlainRank R (op x y)
/-- **Sums, products and powers inside the class.** -/
def JointPrograms : Prop := InsideZ (fun x y => x+y) ∧ InsideZ (fun x y => x*y) ∧ InsideZ (fun x y => x^y)
/-- **Which sums, products and powers of ranks of the class are ranks of it**, except for powers x^y with x < ε_(ω^ω) ≤ y, about which nothing is said here. Every sum is. A product x·y is one exactly if x < ε_(ω^ω), or every part ω^e of y has e < ω or a+e = e, where
ω^a is the greatest power of ω up to x. A power x^y of ranks below ε_(ω^ω) is one; for x ≥ ε_(ω^ω) it is one exactly if y is 0, 1 or a rank of the recursive class above x. -/
def JointArith : Prop := (∀ x y : O, RankZ x → RankZ y → RankZ (x+y)) ∧
  (∀ x y : O, RankZ x → RankZ y → (RankZ (x*y) ↔ x < ε_ (ω^(ω:O)) ∨ ∃ l, Parts l y ∧ ∀ p ∈ l, ∃ e : O, p = ω^e ∧ (e < ω ∨ Ordinal.log ω x + e = e))) ∧
  (∀ x y : O, x < ε_ (ω^(ω:O)) → y < ε_ (ω^(ω:O)) → RankZ (x^y)) ∧
  ∀ x y : O, RankZ x → ε_ (ω^(ω:O)) ≤ x → (RankZ (x^y) ↔ y = 0 ∨ y = 1 ∨ RankRec y ∧ x < y)

def JointResults : Prop := (JointPlace ∧ JointPieces) ∧ (JointRanks ∧ JointTested ∧ JointCanon) ∧ (JointPrograms ∧ JointArith)

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainJoint
