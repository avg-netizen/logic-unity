import LogicUnity.CrossRepo.RoadCrossRootWqoXleast
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadCrossRootOpsFacts
/-!
# CROSS-ROOT: the main theorems on the larger classes, on names as ordinals, and on runs

A part of `RoadCrossRootMain`, where the words are explained. Nothing new is proved: the proofs only apply the theorems named in them.

`height εF` is the supremum H of the ranks in the chain of the ε-jump. `CNam` is the type of the canonical names at the epsilon base, `u.ord` the
ordinal of the name `u`, and `fs u n` a program for the name `u[n]`: at limits the entries of a sequence, `(u+1)[n] = u`, `0[n] = 0`.
`runK t d P r n` is the counter at the end of a run of the tape `P` that starts with the counter `n`: under rule 4 the call with the number of the
counter is taken; rule 3 raises the counter by 1, rule 4 by `d`, and rules 2 and 5 raise it by `t`. "A tape of a chain cone" is one with
`Reaches (family epsStep i) P`: it is reached by calls from tape `i` of the chain.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Main
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
open RawCallOrder RawLiteralReach
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 4. Larger classes -/

section
open Calc.Gen
variable {P Q : Pat} {x y : O}

/-- **The ranks of `OrdP`**: the values of the normal terms (`Nz`) in which every description, also inside exponents, is attained (`AllAtt`). -/
theorem ordP_rank_set : (∃ P, OrdP P ∧ HasRankRaw P x) ↔ ∃ t : Compose.Te Ix, Nz t ∧ AllAtt t ∧ vl t = x := ordP_ranks

/-- **They form the least set** that contains 0, ω and the ranks of the well-formed attained descriptions and is closed under `x+y` and `x^y`. -/
theorem ordP_least : (RankP 0 ∧ RankP ω ∧ (∀ D : Desc, D.Ok → Att D → RankP D.rank) ∧ (∀ x y, RankP x → RankP y → RankP (x+y)) ∧
      ∀ x y, RankP x → RankP y → RankP (x^y)) ∧
    ∀ S : O → Prop, S 0 → S ω → (∀ D : Desc, D.Ok → Att D → S D.rank) → (∀ x y, S x → S y → S (x+y)) →
      (∀ x y, S x → S y → S (x^y)) → ∀ x, RankP x → S x := rankP_is_least

/-- **Sum, product and power in `OrdP`**, by programs, for all pairs of tapes of the class; the results are tapes of the class. -/
theorem ordP_arithmetic (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (OrdP (sumP P p Q q) ∧ HasRankRaw (sumP P p Q q) (x+y)) ∧ (OrdP (mulP P p Q q) ∧ HasRankRaw (mulP P p Q q) (x*y)) ∧
      (OrdP (powrP P p Q q) ∧ HasRankRaw (powrP P p Q q) (x^y)) :=
  ⟨sumP_spec p q hx hy,mulP_spec p q hx hy,powrP_spec p q hx hy⟩

/-- **The ranks of `OrdW`**: the values of the normal terms of the type `Wide.Tm` that pass the test `attT`. -/
theorem ordW_rank_set : (∃ P, Wide.OrdW P ∧ HasRankRaw P x) ↔ ∃ t : Wide.Tm, t.Nf ∧ Wide.attT t = true ∧ t.val = x := Wide.ordW_ranks

/-- **They form the least set with the closure properties `CloW`**: it contains 0, ω and C (`coreBound`), is closed under `x+y` and `x^y`, contains `ε_c`
for each sum `c` of powers `ω^e` with `e` in the set and `e < ε₀` or `C ≤ e`, and contains certain values of the functions `F_n[p,q]` (`point`, `first`). -/
theorem ordW_least : Wide.CloW Wide.RankW ∧ ∀ S : O → Prop, Wide.CloW S → ∀ x, Wide.RankW x → S x := Wide.rankW_least

/-- **Sum, product and power in `OrdW`**, by programs, for all pairs of tapes of the class; the results are tapes of the class. These programs search;
quicker ones with the same answers are in the modules `WqoY*`. -/
theorem ordW_arithmetic (p : Wide.OrdW P) (q : Wide.OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (Wide.OrdW (Wide.addW P p Q q) ∧ HasRankRaw (Wide.addW P p Q q) (x+y)) ∧
      (Wide.OrdW (Wide.timW P p Q q) ∧ HasRankRaw (Wide.timW P p Q q) (x*y)) ∧
      (Wide.OrdW (Wide.powW P p Q q) ∧ HasRankRaw (Wide.powW P p Q q) (x^y)) :=
  ⟨Wide.addW_spec p q hx hy,Wide.timW_spec p q hx hy,Wide.powW_spec p q hx hy⟩

/-- **The ranks of `OrdK` are exactly the ordinals below H.** -/
theorem ordK_rank_set : (∃ P, OrdK P ∧ HasRankRaw P x) ↔ x < PointerCover.Stack.height εF := ordK_ranks

end

/-! ## 5. Names as ordinals -/

section
open Calc.Gen Calc.Gen.CNam
variable {N A : Pat} {x : O} {u v : CNam} {n : ℕ}

/-- **Every ordinal below H has exactly one canonical name**, that is, one value of the program `canN`. -/
theorem canonical_name (l : x < PointerCover.Stack.height εF) : ∃! j, denotesE epsStep j x ∧ ∃ i h, j = canN i h := canon_all l

/-- **The canonical names stand one to one for the ordinals below H.** The order of names is by definition that of their ordinals; it is decided by a
program (`decLe`). As one order isomorphism: `CNam.ordIso`. -/
theorem names_are_ordinals : (∀ u v : CNam, u ≤ v ↔ u.ord ≤ v.ord) ∧ (∀ u : CNam, u.ord < PointerCover.Stack.height εF) ∧ ∀ x, x < PointerCover.Stack.height εF → ∃! u : CNam, u.ord = x :=
  ⟨fun _ _ => Iff.rfl,fun u => u.ord_lt,fun _ l => (ord_onto l).elim fun a h => ⟨a,h,fun _ k => ord_inj (k.trans h.symm)⟩⟩

/-- **Fundamental sequences on names**: for a limit `u` the names `u[0], u[1], …` increase strictly, and their supremum is `u`. -/
theorem sequence_sup (h : u.kindC = .limit) : StrictMono (fs u) ∧ IsLUB (Set.range (fs u)) u := ⟨fs_strict h,fs_lub h⟩

/-- **Every tape of a chain cone gives the same sequence.** If such a tape `N` falls under rule 4 and has the rank of `u`, its call `n` has the rank
of `u[n]`. Tapes outside these cones can give other sequences (`two_seqs`). -/
theorem sequence_of_tape (p : ∃ m, Reaches (family epsStep m) N) (c : Raw.case N = .limit) (r : HasRankRaw N u.ord) (e : rawStep N n = some A) :
    HasRankRaw A (fs u n).ord := fs_any p c r e

/-- **Bachmann's property**: if `u[n] < v < u`, then `u[n] ≤ v[m]` for every `m`. -/
theorem sequence_bachmann (lo : fs u n < v) (hi : v < u) (m : ℕ) : fs u n ≤ fs v m := bachmann lo hi m

/-- **Below ε₀ the sequences are subsequences of mathlib's.** Let `o` be a notation in normal form with the sequence `f` in mathlib. Then `u[n]`, for the name `u` of the
same ordinal, is entry `2^(n+1) - 1 + shift o` of `f`. `shift` is a program with values 0 and 1 (`shift_le`). -/
theorem sequence_mathlib {o : ONote} {f : ℕ → ONote} (N : o.NF) (e : u.ord = o.repr) (hf : o.fundamentalSequence = .inr f) (n : ℕ) :
    (fs u n).ord = (f (2^(n+1)-1+shift o)).repr := fs_note N e hf n

/-- **Below ε₀ the fast-growing functions of the names and mathlib's have the same index**, from ω on. `fN x` is `ONote.fastGrowing` at the notation of `x`.
`fast u` iterates `n+1` times at successors, mathlib's function `n` times; at finite `u` see `fast_finite`. -/
theorem fast_mathlib (h : u.ord < ε₀) (inf : ω ≤ u.ord) (n : ℕ) :
    fN u.ord (n+1) ≤ fast u n + 1 ∧ 2^(fast u n+1) ≤ fN u.ord (2^(n+1)) ∧ fast u n < fN u.ord (2^(n+1)) := fast_between h inf n

end

/-! ## 6. Runs -/

section
open Calc.Gen Calc.Gen.CNam
variable {R P : Pat} {x : O} {u : CNam} {i : ℕ}

/-- **Runs that do not count rules 2 and 5 are Hardy functions.** For a root `R` (`Root`: valid, stable, with a rank, and rule 2 does not occur in its computation) and a tape reached from it by calls,
the final counter is the Hardy function `hO d` of the rank along the sequences `coneSeq R` of the ranks of the calls in this cone; `d` is added to the argument at limits.
So this counter depends, within one cone, on the rank and the start only. -/
theorem run_is_hardy (h : Root R) (w : Reaches R P) (r : HasRankRaw P x) (d n : ℕ) : runK 0 d P ⟨x,r⟩ n = hO d (coneSeq R) x n := run_hardy h w r d n

/-- **Runs in which every step counts**, in the chain cones, for ranks from ω on: with `m = max k |P|` the final counter is at least the Hardy function of the
name at `k`, and it is by at least 4 below the fast-growing function of the same name at `m²+3m+4` (`chainS m = m*m+3*m`). -/
theorem run_between_names (w : Reaches (family epsStep i) P) (r : HasRankRaw P u.ord) (inf : (1:CNam).mulW ≤ u) (k : ℕ) :
    hardy u k ≤ runK 1 1 P ⟨_,r⟩ k ∧ runK 1 1 P ⟨_,r⟩ k + 4 ≤ fast u (chainS (max k P.length) + 4) := run_chain_name w r inf k

end

/-! ## 7. The rank of the text -/

/-- **The rank as worded in `EXPOSITION.md` is the rank of the library.** `Plain.Valid` and `Plain.PlainRank` repeat the definition of a valid tape and the
five rules of the text. The two notions of a valid tape agree, and so do the two ranks on every valid tape. On tapes that are not valid the ranks can differ
(`Plain.invalid_differs`). -/
theorem rank_of_text (P : Pat) : (Plain.Valid P ↔ Valid P) ∧ (Valid P → ∀ x : O, Plain.PlainRank P x ↔ HasRankRaw P x) :=
  ⟨Plain.valid_iff,fun v _ => Plain.plainRank_iff (Plain.valid_iff.mpr v)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Main
