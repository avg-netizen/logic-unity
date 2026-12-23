import LogicUnity.CrossRepo.RoadCrossRootPlainMore

/-! # Names at other bases, as statements

Statements only, no proofs. They depend only on mathlib and on definitions of the namespace `Plain`. They belong to section 6 of the exposition and to appendix E. Proofs:
`RoadCrossRootPlainBaseProof` (`baseResults`).

1. `Block`, `Base`: blocks, and a supported base J for a normal function F. `EpsBase`, `BaseDerived`: the ε-jump is one, and each gives one for the fixed points.
2. `Chain`, `NamesOver`: the chain and the names of a base. `BaseNames`: which ordinals have names; they include all ordinals below H.
3. `BaseExample`: a tape whose rank is the first fixed point of a ↦ ε_a, with its name over the second base.
4. `BaseLeast`, `BaseShort`: the least number of rows along the chains, and tapes that are reached from no chain.

Not stated: the three programs that look for names over a base (`nameB`, `nameN`, `nameP` of the library) and the classes on which they answer. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainBase

open PlainMain PlainMore
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}

/-! ## 1. Bases -/

/-- **A block of rank z**: a list of allowed rows; the tape `stem ++ U` is valid and stable and has the rank z, and rule 2 is used nowhere in the computation of this rank. -/
def Block (U : Tape) (z : O) : Prop :=
  (∀ r ∈ U, BlockRow r) ∧ Valid (stem ++ U) ∧ Stable (stem ++ U) ∧ (∀ Q, Reached (stem ++ U) Q → rule Q ≠ 2) ∧ PlainRank (stem ++ U) z
/-- Entries from c on are raised by d. -/
def raise (c d : ℕ) (U : Tape) : Tape := U.map fun r => (r.1.map fun x => if x < c then x else x+d,r.2)
/-- **J is a supported base for F.** F is normal (strictly increasing and continuous) and its values are epsilon numbers. For j > 4 the list J(j) begins with (3,4,j,j+1), and J(j+d) arises from J(j) if
the entries from c on are raised by d, 4 < c ≤ j. If J(j), j the next row number, is appended to a non-empty block whose rank z is an epsilon number, the result is a block, and its rank is the next value
of F above z. -/
def Base (J : ℕ → Tape) (F : O → O) : Prop :=
  Order.IsNormal F ∧ (∀ x, ω^(F x) = F x) ∧
  (∀ j > 4, ∃ R, J j = ([3,4,j,j+1],1) :: R) ∧ (∀ j > 4, ∀ c > 4, c ≤ j → ∀ d, raise c d (J j) = J (j+d)) ∧
  ∀ U z, Block U z → ω^z = z → U ≠ [] → ∃ y, IsLeast {y | z < y ∧ ∃ x, F x = y} y ∧ Block (U ++ J (next U)) y
/-- Two more rows. -/
def up (J : ℕ → Tape) (j : ℕ) : Tape := J j ++ [([3,4,j,j+(J j).length,j+(J j).length+1],2),([0,1,2,j,j+(J j).length+1,j+(J j).length+2],3)]
/-- The ε-jump is a supported base for a ↦ ε_a. -/
def EpsBase : Prop := Base epsJump fun a => ε_ a
/-- **From a base for F one gets a base for the function that enumerates the fixed points of F**, by the two rows of `up`. -/
def BaseDerived : Prop := ∀ J F, Base J F → Base (up J) (enumOrd {x | F x = x})

/-! ## 2. Chains and names -/

/-- J(j), followed n times by the six rows of the chain of section 4. -/
def lift (J : ℕ → Tape) (j : ℕ) : ℕ → Tape
  | 0 => J j
  | n+1 => lift J j n ++ sixRows j (j + (lift J j n).length)
/-- **The chain of J**: the tape of C, followed by a list built from J. -/
def Chain (J : ℕ → Tape) (n : ℕ) : Tape := eight ++ lift J 9 (n+1)
/-- **A name over J**: the moves lead from `Chain J n` to a tape of rank x. -/
def NamesOver (J : ℕ → Tape) (n : ℕ) (ms : List Move) (x : O) : Prop := ∃ Q, follow (Chain J n) ms = some Q ∧ PlainRank Q x
/-- The supremum of the ranks of the chain. -/
noncomputable def Height (J : ℕ → Tape) : O := sSup {x | ∃ n, PlainRank (Chain J n) x}
/-- **Chains and names.** For the ε-jump the chain is that of section 4. Over every supported base the tapes of the chain are valid and have ranks that increase strictly, the ordinals with a
name are those below the supremum of these ranks, and every ordinal below H is among them. -/
def BaseNames : Prop := Chain epsJump = T ∧ ∀ J F, Base J F →
  (∀ n, Valid (Chain J n)) ∧ (∃ f : ℕ → O, StrictMono f ∧ ∀ n, PlainRank (Chain J n) (f n)) ∧
  (∀ x, (∃ n ms, NamesOver J n ms x) ↔ x < Height J) ∧ H ≤ Height J

/-! ## 3. An example -/

/-- **The first fixed point z of a ↦ ε_a.** The first 6 rows of the tape of C have the rank ε₀. Followed by the rows of `up epsJump` they have the rank z, and z has a name
over the base `up epsJump`: chain 0, cut 7, call 0, cut 7, call 0, call 0, call 0. -/
def BaseExample : Prop := PlainRank (eight.take 6) ε₀ ∧ ∃ z : O, IsLeast {a | ε_ a = a} z ∧ PlainRank (eight.take 6 ++ up epsJump 7) z ∧
  NamesOver (up epsJump) 0 [.cut 7,.call 0,.cut 7,.call 0,.call 0,.call 0] z

/-! ## 4. The least number of rows -/

/-- **One shortest tape for all chains.** For every v < ε_(ω^ω) there is a tape of rank ω^v that is reached by calls from every tape of the chain of every supported base, and no tape of this rank reached from there has fewer rows. -/
def BaseLeast : Prop := ∀ v < ε_ (ω^(ω:O)), ∃ P, PlainRank P (ω^v) ∧ ∀ J F, Base J F → ∀ n, Reached (Chain J n) P ∧
  ∀ Q, Reached (Chain J n) Q → PlainRank Q (ω^v) → P.length ≤ Q.length
/-- P is valid and has the rank ε_f, and every tape of the recursive class with this rank has more rows. -/
def Shorter (P : Tape) (f : O) : Prop := Valid P ∧ PlainRank P (ε_ f) ∧ ∀ Q, RecTape Q → PlainRank Q (ε_ f) → P.length < Q.length
/-- **Shorter tapes are reached from no chain**, for f < ω^ω; and there are such tapes for every f < ω^ω except perhaps ω and ω². -/
def BaseShort : Prop := (∀ f < ω^(ω:O), ∀ P, Shorter P f → ∀ J F, Base J F → ∀ n, ¬ Reached (Chain J n) P) ∧
  ∀ f < ω^(ω:O), f ≠ ω → f ≠ ω^(2:O) → ∃ P, Shorter P f

def BaseResults : Prop := (EpsBase ∧ BaseDerived) ∧ (BaseNames ∧ BaseExample) ∧ (BaseLeast ∧ BaseShort)

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainBase
