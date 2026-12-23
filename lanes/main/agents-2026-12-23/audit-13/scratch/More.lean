import LogicUnity.CrossRepo.RoadCrossRootWqoXleast
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadCrossRootOpsFacts
import LogicUnity.CrossRepo.RoadCrossRootOpsNormFin
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt
import LogicUnity.CrossRepo.RoadCrossRootOpsLongest
import LogicUnity.CrossRepo.RoadCrossRootWqoEname
import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
import LogicUnity.CrossRepo.RoadCrossRootOpsCountOnce
import LogicUnity.CrossRepo.RoadCrossRootUniqTwice
/-!
# CROSS-ROOT: the main theorems on the larger classes, on names as ordinals, on runs, and on numbers of rows

A part of `RoadCrossRootMain`, where the words are explained. Nothing new is proved: the proofs only apply the theorems named in them.

`height εF` is the supremum H of the ranks in the chain of the ε-jump. `CNam` is the type of the canonical names at the epsilon base, `u.ord` the
ordinal of the name `u`, and `fs u n` a program for the name `u[n]`: at limits the entries of a sequence, `(u+1)[n] = u`, `0[n] = 0`.
`runK t d P r n` is the counter at the end of a run of the tape `P` that starts with the counter `n`: under rule 4 the call with the number of the
counter is taken; rule 3 raises the counter by 1, rule 4 by `d`, and rules 2 and 5 raise it by `t`. "A tape of a chain cone" is one with
`Reaches (family epsStep i) P`: it is reached by calls from tape `i` of the chain. `rowsC u` is the least number of rows of such a tape with the rank of `u`.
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

/-- **The sequence at ε₀**: `ε₀[n]` is a tower of `2^(n+1)+1` letters ω (`tw k x`: `k` powers of ω over `x`). -/
theorem sequence_eps0 (h : u.ord = ε₀) (n : ℕ) : (fs u n).ord = tw (2^(n+1)+1) 1 := fs_eps0 h n

/-- **The sequences at `ε_x` for limits `x < ω^ω`**: `ε_x[n] = ε_(x[n])`. -/
theorem sequence_eps_low {w : CNam} (h : Order.IsSuccLimit w.ord) (l : w.ord < (ω:O)^(ω:O)) (e : u.ord = ε_ w.ord) (n : ℕ) :
    (fs u n).ord = ε_ (fs w n).ord := fs_eps_low h l e n

/-- **At `ε_(ω^ω)` this rule fails**: entry `n` is `ε_(ω^(N-1))` with `N = 2^(n+1)`, while `(ω^ω)[n] = ω^N` (`fs_omW`). -/
theorem sequence_eps_ww (h : u.ord = ε_ ((ω:O)^(ω:O))) (n : ℕ) : (fs u n).ord = ε_ ((ω:O)^((2^(n+1)-1 : ℕ):O)) := fs_eps_ww h n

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

/-- **The index of a run at rank `ω^(i+1)`, from above**: when every step counts, the final counter is at most six iterates of the fast-growing function
with the finite index `i+2` at the larger of the start and the number of rows. (`(i+2)•1` is the name of `i+2`.) -/
theorem run_index_above (w : Reaches (family epsStep i) P) {e : ℕ} (r : HasRankRaw P (ω^((e+1 : ℕ):O))) (k : ℕ) :
    runK 1 1 P ⟨_,r⟩ k ≤ (fast ((e+2)•(1:CNam)))^[6] (max k P.length) := run_index w r k

/-- **The index from below**: for a rank from `ω^(e+2)` on and below `ω^(e+3)` the final counter is at least the fast-growing function with index `e+3` at the
start, also when only rule 3 counts. So at rank `ω^m`, `m ≥ 2`, the index is `m+1`. Nothing is said here for ranks below `ω²` (see `run_index_low`). -/
theorem run_index_below (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) {e : ℕ} (lo : (ω:O)^((e+2 : ℕ):O) ≤ x) (hi : x < (ω:O)^((e+3 : ℕ):O)) (k : ℕ) :
    fast ((e+3)•(1:CNam)) k ≤ runK 0 0 P ⟨x,r⟩ k ∧ runK 0 0 P ⟨x,r⟩ k ≤ runK 1 1 P ⟨x,r⟩ k :=
  ⟨(run_index_low w r k).1 e lo hi,(run_index_low w r k).2.2⟩

/-- **The longest run for a number of rows.** `longest 1 1 ε₀ L k` is the largest final counter from `k`, every step counted, over all tapes of the chain cones with at most
`L` rows and rank below ε₀. For `L = n+3` it is at least the fast-growing function `F` of the tower `tt n` (`tt 0 = 0`, `tt (n+1) = ω^tt n`) at `k`, and for `n ≥ 2` below `F` at `2^(m²+3m+4)`, `m = max k L`. -/
theorem longest_run {v : CNam} (n : ℕ) (h : v.ord = tt n) (k : ℕ) : fast v k ≤ longest 1 1 ε₀ (n+3) k ∧
    (2 ≤ n → 2^(longest 1 1 ε₀ (n+3) k+4) ≤ fast v (2^(chainS (max k (n+3))+4))) := longest_tower n h k

end

/-! ## 7. The rank of the text -/

/-- **The rank as worded in `EXPOSITION.md` is the rank of the library.** `Plain.Valid` and `Plain.PlainRank` repeat the definition of a valid tape and the
five rules of the text. The two notions of a valid tape agree, and so do the two ranks on every valid tape. On tapes that are not valid the ranks can differ
(`Plain.invalid_differs`). -/
theorem rank_of_text (P : Pat) : (Plain.Valid P ↔ Valid P) ∧ (Valid P → ∀ x : O, Plain.PlainRank P x ↔ HasRankRaw P x) :=
  ⟨Plain.valid_iff,fun v _ => Plain.plainRank_iff (Plain.valid_iff.mpr v)⟩

/-! ## 8. The least number of rows in the chain cones -/

section
open Calc.Gen Calc.Gen.CNam
variable {u v : CNam} {n : ℕ}

/-- **The least number of rows for every rank below H, in the chain cones.** The program `leastT` gives a tape of a chain cone with the rank of `u`, and no tape of any chain cone
with this rank has fewer rows. Tapes outside these cones can be shorter (`shorter_both`). -/
theorem rows_least_name (u : CNam) : ((∃ i, Reaches (family epsStep i) (leastT u)) ∧ HasRankRaw (leastT u) u.ord ∧ (leastT u).length = rowsC u) ∧
    ∀ i P, Reaches (family epsStep i) P → HasRankRaw P u.ord → rowsC u ≤ P.length :=
  ⟨⟨(leastT_early u).cone,leastT_rank u,rfl⟩,fun _ _ w r => rowsC_least w r⟩

/-- **From which argument on the functions are ordered as their names**: if `v < u`, then the Hardy, slow-growing and fast-growing functions of `v` are below those of `u`
at every `n` from `log₂ (rowsC v)` on (rounded down). The start does not depend on `u`. -/
theorem order_start (l : v < u) (h : Nat.log 2 (rowsC v) ≤ n) : hardy v n < hardy u n ∧ slow v n < slow u n ∧ fast v n < fast u n := lt_log l h

/-- **The sequences by the number of rows**: for a limit `u` the name `u[n]` is the largest name below `u` with at most as many rows as `u[n]`. -/
theorem sequence_rows (h : u.kindC = .limit) (n : ℕ) : IsGreatest {v | v < u ∧ rowsC v ≤ rowsC (fs u n)} (fs u n) := rowsC_max h n

end

/-! ## 9. Small valid tapes, and lower bounds for tapes outside the recursive class -/

section
open Calc.Gen
variable {P Q H : Pat}

/-- **The numbers of valid tapes** with two to six rows. -/
theorem tape_counts : {P : Pat | Valid P ∧ P.length = 2}.ncard = 1 ∧ {P : Pat | Valid P ∧ P.length = 3}.ncard = 7 ∧ {P : Pat | Valid P ∧ P.length = 4}.ncard = 112 ∧
    {P : Pat | Valid P ∧ P.length = 5}.ncard = 4032 ∧ {P : Pat | Valid P ∧ P.length = 6}.ncard = 318528 := Count.valid_counts

/-- **The shortest valid tapes outside all classes have four rows**; valid tapes with at most three rows are in `OrdZ`. -/
theorem outside_least : (∃ P, Valid P ∧ P.length = 4 ∧ ¬Wide.OrdA P) ∧ (∀ P, Valid P → ¬Wide.OrdA P → 4 ≤ P.length) ∧ ∀ P, Valid P → P.length ≤ 3 → OrdZ P :=
  ⟨Count.least_out.1,Count.least_out.2,fun _ => Count.three_in⟩

/-- **No tape that begins with one of the four tapes `Count.out4` is in `OrdA`**, whatever rows follow. -/
theorem outside_beginning (h : H ∈ Count.out4) (p : H <+: P) : ¬Wide.OrdA P := Count.four_stay h p

/-- **A shortest tape of the recursive class that is flat.** If `ε_f`, `f < ε₀`, is a rank of the recursive class (`Att`), the class has a flat tape (`FlatTape`) of this rank with `6 + wN eC f`
rows, and no tape of the class with this rank has fewer. -/
theorem flat_least {f : NONote} (h : Att (.low f)) : ∃ Q, TreeIn Q ∧ FlatTape Q ∧ HasRankRaw Q (ε_ f.repr) ∧ Q.length = 6+wN eC f.1 ∧
    ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := class_flat h

/-- **A lower bound for tapes that lead to flat ones.** Let `L = 6 + wN eC f ≥ 14` be the least number of rows of the class at the rank `ε_f`. A valid tape `P` of this rank, stable without its last row,
that leads by calls of the rules 2, 3 and 5 to a flat tape of the class has at least `(L+16)/3` rows. Other tapes of this rank are not covered. -/
theorem lower_third {f : NONote} (h : Att (.low f)) (big : 8 ≤ wN eC f.1) (v : Valid P) (s : LogicUnity.Lanes.AstraA2.Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Relation.ReflTransGen Calc.Unary P Q) (t : TreeIn Q) (fl : FlatTape Q) : 6+wN eC f.1+16 ≤ 3*P.length := calls_third h big v s r c t fl

/-- **One call away the least number is exact**: at the rank `ε_(2m-1)`, `m > 0`, the valid tapes, stable without their last row, from which one call leads to a flat tape of the class
have at least `2m+5` rows, and one in `OrdZ` has exactly so many; the tape of the class it leads to has `4m+4`. -/
theorem lower_one {m : ℕ} (h : 0 < m) :
    (∃ P Q, OrdZ P ∧ Valid P ∧ LogicUnity.Lanes.AstraA2.Stable P ∧ HasRankRaw P (ε_ ((2*m-1 : ℕ):O)) ∧ P.length = 2*m+5 ∧ Calc.Unary P Q ∧ TreeIn Q ∧ FlatTape Q ∧ Q.length = 4*m+4) ∧
    ∀ P Q, Valid P → LogicUnity.Lanes.AstraA2.Stable P.dropLast → HasRankRaw P (ε_ ((2*m-1 : ℕ):O)) → Calc.Unary P Q → TreeIn Q → FlatTape Q → 2*m+5 ≤ P.length := one_exact h

end

end LogicUnity.CrossRepo.RoadCrossRoot.Main
