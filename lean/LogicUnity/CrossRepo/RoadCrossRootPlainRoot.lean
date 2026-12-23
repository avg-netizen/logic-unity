import LogicUnity.CrossRepo.RoadCrossRootPlainArith

/-! # Tapes with one root, as statements

Statements only, no proofs, as in `RoadCrossRootPlainMain`, `RoadCrossRootPlainMore` and `RoadCrossRootPlainArith`: they depend only on mathlib and on definitions of the
namespace `Plain`. They belong to the paragraph "Tapes with one root" of section 5 of the exposition and to appendix F. Proofs: `RoadCrossRootPlainRootProof` (`rootResults`).

1. `arrive`, `Denotes`: an address, and the ordinal it denotes. `Coverage`: which ordinals have an address.
2. `earlier`: the comparison of two addresses by numbers of rows. `Right P`: it is right for all addresses from P.
3. `Calm P`: a condition under which it is right (`CalmRight`), with a test (`CalmTest`), and what follows from it (`OneAddress`). It is not necessary (`NotNeeded`).
4. `SixFails`, `FewRows`, `FiveRows`, `LeastFail`: roots where the comparison is wrong.
5. `careful`: a second comparison. It is never wrong (`CarefulSound`) and does not always answer.
6. `RootResults`: all of these together. `IfMeasure`, `IfRanked`: two statements with a hypothesis for which no example is known; they are not part of
`RootResults`. 7. `SeqOneStrict`: the same as `PlainArith.SeqOne`.

"P has a rank" is written `∃ x, PlainRank P x`. That every valid tape has a rank is not known, so this is a hypothesis wherever ordinals of addresses are compared. Tapes for which it is
known are in `ChainRoots` and `Examples`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot

open PlainMain
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}

/-! ## 1. Addresses -/

/-- **An address** is a list of numbers of calls. This is the tape to which it leads from P, if there is one. -/
def arrive : Tape → List ℕ → Option Tape
  | P, [] => some P
  | P, i::xs => (call P i).bind fun Q => arrive Q xs

/-- **The address xs from P denotes y**: it leads to a tape under rule 3 with the rank y+1. -/
def Denotes (P : Tape) (xs : List ℕ) (y : O) : Prop := ∃ Q, arrive P xs = some Q ∧ rule Q = 3 ∧ PlainRank Q (y+1)

/-- **Which ordinals have an address**: an address denotes at most one ordinal, and the ordinals with an address from P are those below the rank of P. -/
def Coverage : Prop := ∀ (P : Tape) (x : O), Valid P → PlainRank P x →
  (∀ xs, ∀ y z : O, Denotes P xs y → Denotes P xs z → y = z) ∧ ∀ y : O, (∃ xs, Denotes P xs y) ↔ y < x

/-! ## 2. The comparison by numbers of rows -/

/-- After its calls under rule 5 the address still has a call. -/
def goesOn : Tape → List ℕ → Bool
  | _, [] => false
  | P, i::xs => if rule P = 5 then (match call P i with | some Q => goesOn Q xs | none => false) else true

/-- **The comparison.** P and Q are the two tapes at which the addresses have arrived, xs and ys what is left of the addresses. The address whose tape has more rows is followed; if both
have the same number of rows, both are followed. If the address with the longer tape is used up, the other one is earlier. The first number bounds the steps. -/
def scan : ℕ → Tape → Tape → List ℕ → List ℕ → Bool
  | 0, P, Q, _, _ => decide (P.length < Q.length)
  | k+1, P, Q, xs, ys =>
    if P.length < Q.length then
      match ys with
      | [] => true
      | j::ys => scan k P ((call Q j).getD Q) xs ys
    else if Q.length < P.length then
      match xs with
      | [] => false
      | i::xs => scan k ((call P i).getD P) Q xs ys
    else
      match xs, ys with
      | [], _ => false
      | _, [] => goesOn P xs
      | i::xs, j::ys => scan k ((call P i).getD P) ((call Q j).getD Q) xs ys

/-- **"xs is earlier than ys"**, for two addresses from P. No ordinal is used. -/
def earlier (P : Tape) (xs ys : List ℕ) : Bool := scan (xs.length + ys.length) P P xs ys

/-- A primitive recursive program gives this answer on every valid tape. -/
def EarlierProgram : Prop := ∃ f : Tape × List ℕ × List ℕ → Bool, Primrec f ∧ ∀ P xs ys, Valid P → f (P,xs,ys) = earlier P xs ys

/-- **The comparison is right at P**: it says "earlier" exactly if the first ordinal is smaller. If no address from P denotes an ordinal, this says nothing. -/
def Right (P : Tape) : Prop := ∀ xs ys, ∀ a b : O, Denotes P xs a → Denotes P ys b → (earlier P xs ys = true ↔ a < b)

/-! ## 3. When it is right -/

/-- **Calm**: every tape under rule 4 that is reached from P is stable. -/
def Calm (P : Tape) : Prop := ∀ Q, Reached P Q → rule Q = 4 → Stable Q

/-- **At a calm root the comparison is right.** The root need not be stable. -/
def CalmRight : Prop := ∀ (P : Tape) (x : O), Valid P → PlainRank P x → Calm P → Right P
/-- **A primitive recursive test decides whether a valid tape is calm**; no rank is assumed. A stable valid tape is calm. -/
def CalmTest : Prop := (∃ f : Tape → Bool, Primrec f ∧ ∀ P, Valid P → (f P = true ↔ Calm P)) ∧ ∀ P, Valid P → Stable P → Calm P
/-- A valid tape is calm exactly if only finitely many unstable tapes are reached from it; no rank is assumed. -/
def CalmFinite : Prop := ∀ P, Valid P → (Calm P ↔ {Q | Reached P Q ∧ ¬ Stable Q}.Finite)
/-- **One address for each ordinal**: a primitive recursive program accepts some addresses. At a calm root P of rank x each of them denotes an ordinal, and each ordinal below x is denoted
by exactly one of them. -/
def OneAddress : Prop := ∃ f : Tape × List ℕ → Bool, Primrec f ∧ ∀ (P : Tape) (x : O), Valid P → PlainRank P x → Calm P →
  (∀ xs, f (P,xs) = true → ∃ y : O, Denotes P xs y) ∧ ∀ y < x, ∃! xs, f (P,xs) = true ∧ Denotes P xs y
/-- At any root the comparison is right for two addresses with a common beginning that leads to a stable tape. -/
def CommonStart : Prop := ∀ (P U : Tape) (x : O) (zs : List ℕ), Valid P → PlainRank P x → arrive P zs = some U → Stable U →
  ∀ xs ys, ∀ a b : O, Denotes P (zs++xs) a → Denotes P (zs++ys) b → (earlier P (zs++xs) (zs++ys) = true ↔ a < b)
/-- **Tapes reached from the chain T_0, T_1, …**: they are valid and stable and have a rank, so the comparison is right, without a hypothesis. -/
def ChainRoots : Prop := ∀ P, InChain P → Valid P ∧ Stable P ∧ (∃ x, PlainRank P x) ∧ Right P

/-- Six rows, rank ω. -/
def rootHarm : Tape := two ++ [([0,1,2,3,4],2),([1,3,4,5],1),([0,2,4,5,6],2),([0,1,2,3,6,7],3)]
/-- Six rows and rank 0, and n more rows for rule 3. -/
def rootFlat (n : ℕ) : Tape := two ++ [([0,3,4],1),([0,2,3,4,5],2),([0,2,4,5,6],2),([0,1,2,5,6,7],3)] ++ (List.range n).map fun k => ([0,1,2,k+7,k+8],2)
/-- **"Calm" is not necessary**: `rootHarm` and all `rootFlat n` are not calm, and the comparison is right there. (From `rootFlat n` the only addresses lead to the added rows; for n = 0 there is none.
`rootHarm` has addresses for all numbers.) -/
def NotNeeded : Prop := (Valid rootHarm ∧ PlainRank rootHarm ω ∧ ¬ Calm rootHarm ∧ Right rootHarm) ∧
  ∀ n : ℕ, Valid (rootFlat n) ∧ (rootFlat n).length = n+6 ∧ PlainRank (rootFlat n) (n : O) ∧ ¬ Calm (rootFlat n) ∧ Right (rootFlat n)

/-! ## 4. Where it is wrong -/

/-- Six rows, rank ω. -/
def rootSix : Tape := two ++ [([0,1,2,3,4],2),([3,4,5],1),([0,2,4,5,6],2),([0,1,2,3,6,7],3)]
/-- **The comparison is wrong at `rootSix`**, a valid tape of rank ω: two addresses denote 2 and 3, and it does not say that the first is earlier; two addresses denote 3, and it says that the
first is earlier. -/
def SixFails : Prop := Valid rootSix ∧ PlainRank rootSix ω ∧ ¬ Right rootSix ∧
  (∃ xs ys, Denotes rootSix xs 2 ∧ Denotes rootSix ys 3 ∧ earlier rootSix xs ys = false) ∧ ∃ xs ys, Denotes rootSix xs 3 ∧ Denotes rootSix ys 3 ∧ earlier rootSix xs ys = true

/-- Five rows; c is 3 or 4. -/
def rootFive (c : ℕ) : Tape := two ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([0,1,2,c,5,6],3)]
/-- **At most four rows**: the comparison is right at every valid tape that has a rank. -/
def FewRows : Prop := ∀ (P : Tape) (x : O), Valid P → PlainRank P x → P.length ≤ 4 → Right P
/-- **At most five rows**: if P has a rank, the comparison is right exactly if P is not one of the valid tapes `rootFive 3`, `rootFive 4`. It is not known whether these two have a rank;
if they have none, the statement says nothing about them. (Not part of this statement: six other tapes with five rows are not calm. From them no address denotes an ordinal [`six_free` in the library], so "right" says nothing there.) -/
def FiveRows : Prop := Valid (rootFive 3) ∧ Valid (rootFive 4) ∧
  ∀ (P : Tape) (x : O), Valid P → PlainRank P x → P.length ≤ 5 → (Right P ↔ P ≠ rootFive 3 ∧ P ≠ rootFive 4)
/-- The numbers of rows of the valid tapes that have a rank and at which the comparison is wrong. -/
def FailRows : Set ℕ := {n | ∃ P, Valid P ∧ (∃ x, PlainRank P x) ∧ P.length = n ∧ ¬ Right P}
/-- **The least such number is five or six**; it is five exactly if one of the two tapes has a rank. -/
def LeastFail : Prop := (IsLeast FailRows 5 ∨ IsLeast FailRows 6) ∧ (IsLeast FailRows 5 ↔ (∃ x, PlainRank (rootFive 3) x) ∨ ∃ x, PlainRank (rootFive 4) x)

/-! ## 5. A second comparison -/

/-- The only call of a tape under rule 2 or 5; it has the same rank. -/
def onlyCall (P : Tape) : Tape := (call P 0).getD []
/-- **A finite check for equal ranks**, in at most k steps: the tapes are equal; or this is so after calls under the rules 2 and 5; or both are under rule 3, and the check succeeds
without the last rows. -/
def same : ℕ → Tape → Tape → Bool
  | 0, P, Q => decide (P = Q)
  | k+1, P, Q =>
    if P = Q then true
    else if rule P = 2 ∨ rule P = 5 then same k (onlyCall P) Q
    else if rule Q = 2 ∨ rule Q = 5 then same k P (onlyCall Q)
    else if rule P = 3 ∧ rule Q = 3 then same k P.dropLast Q.dropLast
    else false
/-- If `same k P Q`: an address from P becomes an address from Q for the same ordinal. -/
def carry : ℕ → Tape → Tape → List ℕ → List ℕ
  | 0, _, _, xs => xs
  | k+1, P, Q, xs =>
    if P = Q then xs
    else if rule P = 2 ∨ rule P = 5 then carry k (onlyCall P) Q xs.tail
    else if rule Q = 2 ∨ rule Q = 5 then 0 :: carry k P (onlyCall Q) xs
    else match xs with
      | [] => []
      | _::xs => 0 :: carry k P.dropLast Q.dropLast xs
/-- The list with the number z, in the numbering of mathlib. -/
def listOf (z : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) z
/-- The list with the number z is f followed by an address from B to a tape W with `same f A W`. -/
def hits (A B : Tape) (z : ℕ) : Bool :=
  match listOf z with
  | [] => false
  | f::ws => match arrive B ws with
    | none => false
    | some W => same f A W
/-- With such a z, an address from A becomes an address from B. -/
def shift (A B : Tape) (z : ℕ) (xs : List ℕ) : List ℕ :=
  match listOf z with
  | [] => xs
  | f::ws => ws ++ carry f A ((arrive B ws).getD []) xs

open Classical in
/-- **The second comparison**, with a budget k; `none` means: no answer yet. At a stable tape it is `earlier`. At another tape equal calls are made together. Where the addresses part, with
the calls A and B, it looks below B for a tape with the rank of A, or below A for one with the rank of B, takes the address over, and goes on there. -/
noncomputable def careful : ℕ → Tape → List ℕ → List ℕ → Option Bool
  | 0, _, _, _ => none
  | k+1, P, xs, ys =>
    if Stable P then some (earlier P xs ys) else
    match xs, ys with
    | [], _ => some false
    | _::_, [] => some true
    | i::xs, j::ys =>
      if i = j then careful k ((call P i).getD []) xs ys else
      let A := (call P i).getD []
      let B := (call P j).getD []
      match (List.range k).find? fun z => hits A B z || hits B A z with
      | none => none
      | some z => if hits A B z then careful k B (shift A B z xs) ys else careful k A xs (shift B A z ys)

/-- A computable function gives this answer on every valid tape. -/
def CarefulProgram : Prop := ∃ f : (ℕ × Tape) × List ℕ × List ℕ → Option Bool, Computable f ∧ ∀ k P xs ys, Valid P → f ((k,P),xs,ys) = careful k P xs ys
/-- **It is never wrong**: at every valid tape that has a rank, each answer is right. -/
def CarefulSound : Prop := ∀ (P : Tape) (x : O), Valid P → PlainRank P x → ∀ k xs ys t, ∀ a b : O, Denotes P xs a → Denotes P ys b → careful k P xs ys = some t → (t = true ↔ a < b)
/-- It answers, for every large enough budget, for all addresses from P that denote an ordinal. -/
def Answers (P : Tape) : Prop := ∀ xs ys, ∀ a b : O, Denotes P xs a → Denotes P ys b → ∃ N, ∀ k ≥ N, ∃ t, careful k P xs ys = some t
/-- **It answers at every calm root that has a rank**, and at `rootSix`, where the first comparison is wrong. -/
def CarefulAnswers : Prop := (∀ (P : Tape) (x : O), Valid P → PlainRank P x → Calm P → Answers P) ∧ Answers rootSix

/-! ## 6. Together -/

/-- **Examples for the hypotheses**: a valid tape with four rows and rank 4 that is calm and not stable. (For stable tapes see `ChainRoots`, for tapes that are not calm `NotNeeded` and
`SixFails`.) -/
def Examples : Prop := Valid (rootFive 3).dropLast ∧ (rootFive 3).dropLast.length = 4 ∧ PlainRank (rootFive 3).dropLast 4 ∧ Calm (rootFive 3).dropLast ∧ ¬ Stable (rootFive 3).dropLast

/-- **All statements of this file**, except the two below. -/
def RootResults : Prop := Coverage ∧ EarlierProgram ∧ (CalmRight ∧ CalmTest ∧ CalmFinite ∧ OneAddress ∧ CommonStart ∧ ChainRoots ∧ NotNeeded) ∧
  (SixFails ∧ FewRows ∧ FiveRows ∧ LeastFail) ∧ (CarefulProgram ∧ CarefulSound ∧ CarefulAnswers) ∧ Examples

/-- **If there is a normal measure, the least number of rows is five.** The hypothesis: a well-order Ω with an ultrafilter that contains every final segment and is closed under countable
and under diagonal intersections. That such an Ω exists is a large cardinal hypothesis; it is not proved here, so there is no example. -/
def IfMeasure.{u} : Prop := ∀ (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] (U : Ultrafilter Ω), (∀ a, Set.Ioi a ∈ U) → (∀ S : ℕ → Set Ω, (∀ n, S n ∈ U) → (⋂ n, S n) ∈ U) →
  (∀ S : Ω → Set Ω, (∀ a, S a ∈ U) → {x | ∀ a < x, x ∈ S a} ∈ U) → IsLeast FailRows 5
/-- **If `rootFive 3` or `rootFive 4` has a rank**: two addresses denote the same ordinal, and the first comparison says that one is earlier. If `rootFive 4` has a rank, then for two of its addresses
that denote ordinals the second comparison never answers. It is not known whether one of the two tapes has a rank. -/
def IfRanked : Prop :=
  (∀ c, c = 3 ∨ c = 4 → (∃ x, PlainRank (rootFive c) x) → ∃ xs ys, ∃ a : O, Denotes (rootFive c) xs a ∧ Denotes (rootFive c) ys a ∧ earlier (rootFive c) xs ys = true) ∧
  ((∃ x, PlainRank (rootFive 4) x) → ∃ xs ys, ∃ a b : O, Denotes (rootFive 4) xs a ∧ Denotes (rootFive 4) ys b ∧ ∀ k, careful k (rootFive 4) xs ys = none)

/-! ## 7. A second name for `PlainArith.SeqOne` -/

/-- **For every x < H and every n there is exactly one entry x[n], and it is below x if x > 0.** This is word for word `PlainArith.SeqOne`. In an earlier version the bound
stood there inside "exactly one", which did not exclude a second entry that is not below x; the name is kept because notes refer to it. Not part of `RootResults`. -/
def SeqOneStrict : Prop := ∀ x < H, ∀ n, (∃! y, PlainArith.Entry x n y) ∧ ∀ y, PlainArith.Entry x n y → 0 < x → y < x

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot
