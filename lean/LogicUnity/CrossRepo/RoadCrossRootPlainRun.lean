import LogicUnity.CrossRepo.RoadCrossRootPlainArith

/-! # Runs of a tape, as statements

Statements only, no proofs, as in `RoadCrossRootPlainMain`, `RoadCrossRootPlainMore`, `RoadCrossRootPlainArith` and `RoadCrossRootPlainRoot`: they depend only on mathlib and on definitions of the
namespace `Plain`. They belong to the paragraph "How long a tape runs" of section 5 of the exposition and to appendix F. Proofs: `RoadCrossRootPlainRunProof` (`runResults`).

1. `Run`: a tape runs with a counter. `RunEnds`: from a tape that has a rank the run ends, in one way.
2. `RunHardy`, `StepsHardy`, `StepsNotRank`: the end of the counter and the Hardy functions, for tapes reached from the chain.
3. `Fast`: the fast-growing functions along the same sequences. `FastKnown`, `FastRows`, `FastMathlib`; `RunFast`: an upper bound for the run.
4. `LongestRun`: the longest run of a tape with a given number of rows.

The rank is a hypothesis in `RunEnds` only as `PlainRank P x` for some x; every tape reached from the chain has a rank (`PlainRoot.ChainRoots`). -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRun

open PlainMain PlainMore PlainArith
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}

/-! ## 1. Runs -/

/-- **`Run t d P k s r`**: started with the counter k, the tape P runs down to two rows in s steps, and then the counter is r. Rule 3 raises the counter by 1, the rules 2 and 5 by t.
Under rule 4 the call is the one whose number is the counter, and the counter is raised by d. -/
inductive Run (t d : ℕ) : Tape → ℕ → ℕ → ℕ → Prop
  | stop {P : Tape} {k : ℕ} : rule P = 1 → Run t d P k 0 k
  | quiet {P Q : Tape} {k s r : ℕ} : rule P = 2 ∨ rule P = 5 → call P 0 = some Q → Run t d Q (k+t) s r → Run t d P k (s+1) r
  | down {P Q : Tape} {k s r : ℕ} : rule P = 3 → call P 0 = some Q → Run t d Q (k+1) s r → Run t d P k (s+1) r
  | limit {P Q : Tape} {k s r : ℕ} : rule P = 4 → call P k = some Q → Run t d Q (k+d) s r → Run t d P k (s+1) r

/-- **From every valid tape that has a rank the run ends**, for every start and every way of counting, with exactly one number of steps and one end. If every step raises the counter by 1, the
end is the start plus the number of steps. -/
def RunEnds : Prop := ∀ (P : Tape) (x : O), Valid P → PlainRank P x →
  (∀ t d k, ∃ s r, Run t d P k s r ∧ ∀ s' r', Run t d P k s' r' → s' = s ∧ r' = r) ∧ ∀ k s r, Run 1 1 P k s r → r = k + s

/-! ## 2. Hardy functions -/

/-- **If only rule 3 raises the counter, it ends at h_x(n)**, x the rank and n the start. If rule 4 raises it, too, it ends below h_x(n+1). -/
def RunHardy : Prop := ∀ (P : Tape) (x : O) (n s r : ℕ), InChain P → PlainRank P x →
  (Run 0 0 P n s r → Hardy x n r) ∧ (Run 0 1 P n s r → ∀ a b, Hardy x n a → Hardy x (n+1) b → a ≤ r ∧ r < b)
/-- **If every step raises the counter, it ends at h_x(n) or later.** -/
def StepsHardy : Prop := ∀ (P : Tape) (x : O) (n s r m : ℕ), InChain P → PlainRank P x → Run 1 1 P n s r → Hardy x n m → m ≤ r
/-- **The number of all steps is not determined by the rank**: two tapes reached from the chain have the rank ω^ω, and for every start the first takes fewer steps. -/
def StepsNotRank : Prop := ∃ P Q, InChain P ∧ InChain Q ∧ PlainRank P (ω^(ω:O)) ∧ PlainRank Q (ω^(ω:O)) ∧
  ∀ n s r s' r', Run 1 1 P n s r → Run 1 1 Q n s' r' → s < s'

/-! ## 3. Fast-growing functions -/

/-- **`Fast x j n m`**: m results from n by applying the function g_x j times. Here g_0(n) = n+1; g_(x+1)(n) results from n by applying g_x n+1 times; g_x(n) = g_(x[n])(n) for a limit x.
So g_x(n) = m is `Fast x 1 n m`. -/
inductive Fast : O → ℕ → ℕ → ℕ → Prop
  | none {x : O} (n : ℕ) : Fast x 0 n n
  | zero {j n m : ℕ} : Fast 0 j (n+1) m → Fast 0 (j+1) n m
  | succ {x : O} {j n a m : ℕ} : Fast x (n+1) n a → Fast (x+1) j a m → Fast (x+1) (j+1) n m
  | limit {x y : O} {j n a m : ℕ} : Order.IsSuccLimit x → Entry x n y → Fast y 1 n a → Fast x j a m → Fast x (j+1) n m
/-- **For x < H this defines a function g_x**; it is strictly increasing; a program computes it from a name of x. -/
def FastKnown : Prop :=
  (∀ x < H, ∀ n, ∃! m, Fast x 1 n m) ∧ (∀ x < H, ∀ n n' m m', n < n' → Fast x 1 n m → Fast x 1 n' m' → m < m') ∧
  ∃ f : Name × ℕ →. ℕ, Partrec f ∧ ∀ i n x, IsName i x → ∃ m ∈ f (i,n), Fast x 1 n m
/-- **The order of these functions**, for n ≥ 1: if y < x, and some tape of rank y reached from the chain has at most 2^(n+1)+1 rows, then g_y(n) < g_x(n). With a larger bound this fails.
For n = 0 all values are 1. -/
def FastRows : Prop := (∀ n b : ℕ, 1 ≤ n →
  ((∀ x < H, ∀ y < x, ∀ P m m', LeastFor P y → P.length ≤ b → Fast y 1 n m → Fast x 1 n m' → m < m') ↔ b ≤ 2^(n+1)+1)) ∧ ∀ x < H, Fast x 1 0 1
/-- **Beside mathlib's functions**, written G_x here, for x < ε₀: G_x(n+1) ≤ g_x(n) + 1; and if x ≥ ω, then g_x(n) < G_x(2^(n+1)). -/
def FastMathlib : Prop := ∀ o : ONote, o.NF → ∀ n m, Fast o.repr 1 n m → o.fastGrowing (n+1) ≤ m+1 ∧ (ω ≤ o.repr → m < o.fastGrowing (2^(n+1)))

/-- **An upper bound for the number of all steps**, for ranks x ≥ ω: with the larger number m of the start and the number of rows, the counter ends at least 4 below g_x(m²+3m+4). -/
def RunFast : Prop := ∀ (P : Tape) (x : O) (k s r g : ℕ), InChain P → PlainRank P x → ω ≤ x → Run 1 1 P k s r →
  Fast x 1 (max k P.length * max k P.length + 3 * max k P.length + 4) g → r + 4 ≤ g

/-! ## 4. The longest run -/

/-- P is reached from the chain, has the rank x < ρ, and at most L rows. -/
def Few (ρ : O) (L : ℕ) (P : Tape) (x : O) : Prop := InChain P ∧ PlainRank P x ∧ x < ρ ∧ P.length ≤ L
/-- **The longest run.** Let M be the largest rank of such a tape, L ≥ 2. If only rule 3 counts, the largest end is h_M(k), provided that L ≤ 2^(k+1)+2. If every step counts and M ≥ ω, there
is a largest end, it is at least h_M(k), and at least 4 below g_M(m²+3m+4), with m the larger number of k and L. -/
def LongestRun : Prop := ∀ (ρ M : O) (L k : ℕ), 2 ≤ L → IsGreatest {x | ∃ P, Few ρ L P x} M →
  (L ≤ 2^(k+1)+2 → ∀ h, Hardy M k h → IsGreatest {r | ∃ P x s, Few ρ L P x ∧ Run 0 0 P k s r} h) ∧
  (ω ≤ M → ∃ r, IsGreatest {r | ∃ P x s, Few ρ L P x ∧ Run 1 1 P k s r} r ∧ (∀ h, Hardy M k h → h ≤ r) ∧
    ∀ g, Fast M 1 (max k L * max k L + 3 * max k L + 4) g → r + 4 ≤ g)
/-- The largest rank below ε₀ of a tape reached from the chain with at most n+3 rows is a tower of n letters ω. (For all valid tapes this is false: one with 4 rows has rank ω^ω.) -/
def LongestTower : Prop := ∀ n : ℕ, IsGreatest {x | ∃ P, Few ε₀ (n+3) P x} (PlainArith.tower n 1)

/-! ## Together -/

def RunResults : Prop := RunEnds ∧ (RunHardy ∧ StepsHardy ∧ StepsNotRank) ∧ (FastKnown ∧ FastRows ∧ FastMathlib ∧ RunFast) ∧ LongestRun ∧ LongestTower

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRun
