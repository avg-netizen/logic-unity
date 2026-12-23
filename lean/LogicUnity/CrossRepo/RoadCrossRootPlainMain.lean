import LogicUnity.CrossRepo.RoadCrossRootPlainMainTrees
import Mathlib.Computability.Partrec

/-! # The main question and the main results, as statements

This file contains statements only, no proofs. The statements depend only on mathlib and on 124 definitions of the namespace `Plain` (the main question on 31), checked by a
program over the environment. The files with these definitions also contain proofs of agreement with the library, and for these they import it; no definition used here does:

* `RoadCrossRootPlain`: tapes, `Valid`, the five rules and the calls, `PlainRank P x` ("P has the rank x");
* `RoadCrossRootPlainNames`: the tapes `T n`, `Move`, `Names n ms x` ("the moves ms lead from T_n to a tape of rank x"), `Reached`, the ordinal `H`;
* `RoadCrossRootPlainOps`, `…PlainBlocks`, `…PlainTrees`, `…PlainRead`, `…PlainClasses`: the operations on tapes and blocks, and the closure `Over`;
* `RoadCrossRootPlainMainTrees`: the blocks `RecBlock` of the recursive class and the wider blocks `WideBlock`.

All statements but `MainQuestion` are proved in `RoadCrossRootPlainMainProof`. `MainQuestion` is open; it is proved there to be equivalent to the question of the library.
"Partial recursive" is `Partrec` of mathlib, for tapes as lists of pairs of a list of numbers and a number; `f : α →. β` is a partial function, `(f a).Dom` says that it
halts at a, and `b ∈ f a` that it halts at a with the value b. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain

private abbrev O := Ordinal.{0}

/-! ## The classes of tapes -/

/-- **`OrdP`**: over the blocks composed (x·y, x^y, x^x) from recursive and assembled blocks. -/
def OrdP : Tape → Prop := ClassP RecBlock
/-- **`OrdK`**: over the recursive, assembled and further blocks, and all tapes reached by calls from some T_n. -/
def OrdK : Tape → Prop := ClassK RecBlock
/-- **`OrdC`**: over the blocks composed from those of `OrdK` and some of the tapes reached by calls from some T_n, and all these tapes. -/
def OrdC : Tape → Prop := ClassC RecBlock
/-- **`OrdW`**: over the wider blocks. -/
def OrdW : Tape → Prop := Over WideBlock fun _ => False
/-- **`OrdA`**: like `OrdC`, with the wider blocks in addition. -/
def OrdA : Tape → Prop := Over (Composed fun U => BlocksC RecBlock U ∨ WideBlock U) InChain

/-- All inclusions between the five classes, and three tapes that exclude all others. -/
def ClassMap : Prop :=
  (∀ P, OrdP P → OrdW P) ∧ (∀ P, OrdP P → OrdC P) ∧ (∀ P, OrdK P → OrdC P) ∧ (∀ P, OrdC P → OrdA P) ∧ (∀ P, OrdW P → OrdA P) ∧
  (∃ P, OrdP P ∧ ¬ OrdK P) ∧ (∃ P, OrdK P ∧ ¬ OrdW P) ∧ (∃ P, OrdW P ∧ ¬ OrdC P)

/-- Every tape of these classes is valid and has a rank, and the rank is below H. -/
def ClassRanked : Prop := ∀ P, OrdA P → Valid P ∧ ∃ x < H, PlainRank P x
/-- The ranks of the tapes in `OrdK`, those in `OrdC` and those in `OrdA` are exactly the ordinals below H. -/
def RanksAll : Prop := ∀ x : O, ((∃ P, OrdK P ∧ PlainRank P x) ↔ x < H) ∧ ((∃ P, OrdC P ∧ PlainRank P x) ↔ x < H) ∧ ((∃ P, OrdA P ∧ PlainRank P x) ↔ x < H)

/-! ## Names -/

/-- A name as data: the number n, and a list of numbers of two kinds, for the calls and for the cuts. -/
abbrev Name := ℕ × List (ℕ ⊕ ℕ)
def toMove : ℕ ⊕ ℕ → Move
  | .inl i => .call i
  | .inr k => .cut k
/-- **i is a name of x**: the moves of i lead from the tape T_n to a tape of rank x. -/
def IsName (i : Name) (x : O) : Prop := Names i.1 (i.2.map toMove) x

/-- Exactly the ordinals below H have names. -/
def NamesAll : Prop := ∀ x : O, (∃ i, IsName i x) ↔ x < H

/-- **THE MAIN QUESTION (open).** Is there a partial recursive function that takes a tape alone, halts on every valid tape with a rank below H, and returns a name of
this rank? -/
def MainQuestion : Prop := ∃ f : Tape →. Name, Partrec f ∧ ∀ P x, Valid P → PlainRank P x → x < H → ∃ i ∈ f P, IsName i x

/-- f returns a name of the rank for every tape of `OrdK`, and it never returns a wrong name, on any tape. -/
def NamesWell (f : Tape →. Name) : Prop :=
  Partrec f ∧ (∀ P, OrdK P → ∃ x, PlainRank P x ∧ ∃ i ∈ f P, IsName i x) ∧ ∀ P, ∀ i ∈ f P, Valid P ∧ ∃ x, PlainRank P x ∧ IsName i x

/-- **The known case of the main question: the tapes of `OrdK`**, without wrong names elsewhere. -/
def NamesKnown : Prop := ∃ f, NamesWell f

/-! ## Tests -/

/-- A partial recursive test for the tapes of K: it halts on every valid tape with a rank, and whenever it halts, on any tape, its answer is right.
It answers yes at some valid tape and no at some other. -/
def Tested (K : Tape → Prop) : Prop :=
  ∃ f : Tape →. Bool, Partrec f ∧ (∀ P x, Valid P → PlainRank P x → (f P).Dom) ∧ (∀ P, ∀ b ∈ f P, b = true ↔ K P) ∧
    (∃ P, Valid P ∧ true ∈ f P) ∧ ∃ P, Valid P ∧ false ∈ f P

/-- **Each of the five classes has such a test.** -/
def TestsKnown : Prop := Tested OrdP ∧ Tested OrdK ∧ Tested OrdC ∧ Tested OrdW ∧ Tested OrdA

/-! ## Comparison of ranks -/

/-- P is in `OrdP`, f names Q, and some tape R in `OrdP` that f names has its rank between those of P and Q. -/
def Between (f : Tape →. Name) (P Q : Tape) : Prop :=
  OrdP P ∧ (f Q).Dom ∧ ∃ R, OrdP R ∧ (f R).Dom ∧ ∃ x y z, PlainRank P x ∧ PlainRank Q y ∧ PlainRank R z ∧ (x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x)

/-- **Where the comparison answers**: both tapes are in `OrdW`, or f names both, or one is in `OrdP`, f names the other, and there is a tape between them. -/
def Compared (f : Tape →. Name) (P Q : Tape) : Prop := OrdW P ∧ OrdW Q ∨ (f P).Dom ∧ (f Q).Dom ∨ Between f P Q ∨ Between f Q P

/-- **The comparison.** There is a function f that names the ranks as above, and with it a partial recursive g that compares the ranks of two tapes: it halts exactly at the pairs
with `Compared`, and every answer is right: 0, 1 or 2 if the first rank is smaller, equal or larger. (So it halts for two tapes of `OrdW` and for two tapes of `OrdK`; nothing is said about all pairs of `OrdC` or `OrdA`.) -/
def CompareKnown : Prop := ∃ f, NamesWell f ∧ ∃ g : Tape × Tape →. ℕ, Partrec g ∧ (∀ P Q, (g (P,Q)).Dom ↔ Compared f P Q) ∧
  ∀ P Q, ∀ a ∈ g (P,Q), ∃ x y, PlainRank P x ∧ PlainRank Q y ∧ (a = 0 ∧ x < y ∨ a = 1 ∧ x = y ∨ a = 2 ∧ y < x)

/-! ## All results together -/

/-- What is proved. -/
def MainResults : Prop := ClassMap ∧ ClassRanked ∧ RanksAll ∧ NamesAll ∧ NamesKnown ∧ TestsKnown ∧ CompareKnown

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain
