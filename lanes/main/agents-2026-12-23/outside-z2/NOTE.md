# Outside Lean projects on Z₂, the Bashicu matrices and Laver tables: build and reading (24 and 25 December 2026)

| Claim | Theorem | Judgement |
|---|---|---|
| The ordinal of Z₂ is the order type of BM4 (Goucher) | `Z2BM4.z2_eq_bm4` | holds as said; the step to the textbook definition of the ordinal is Kreisel's theorem, by hand |
| The ordinal of Π¹ₙ-CA₀ is the order type of the matrices with at most n+1 rows; ACA₀ at n = 0 (hzyhhzy) | `BMSBounds.pto_eq_rowLimit` | the same |
| Zermelo set theory with all true Π⁰₁ sentences does not prove that the first-row periods of the Laver tables are unbounded (hzyhhzy) | `Zerm.Z_truePiOne_not_proves` | holds as said |
| The iBLP diagrams up to I[0][3][0] are well-ordered (hzyhhzy) | `IBLP.WF030.iblp030`, `successor030` | holds for the system as defined there |
| Their order type below I[0][3][0] is the ordinal of Z₃ (hzyhhzy) | none | not established by this project: a paper only, which says so itself. Later found: zball-bz/IBLP-PTO-Lean, commit `22a16f5`, says that it has this in Lean (`lean/ZThree/Equality.lean`); not built by us (N:novelty) |

All four Lean parts compile, use only `propext`, `Classical.choice` and `Quot.sound`, and contain no `sorry`. The theorems have no hypotheses.

## 1. Projects, commits, licence

| | Goucher | hzyhhzy |
|---|---|---|
| Repository | github.com/apgoucher/z2_eq_bm4 | github.com/hzyhhzy/proof-theoretic-ordinal-results |
| Commit | `9bd7bb00bf9f6f191be45704c38b9f019278765c` (4 Dec 2026) | `dc3aa06557e77eb90bf8f961693a00182fc169a3` (12 Dec 2026); it pins Goucher at `fd800eccc0d345f9d23dddbe86781d92c0de86b0` |
| Lean, Mathlib | v4.33.0-rc1, `eba3d887fc52c98627f4b81507c0efc3096e91b9` | the same |
| Licence | none for the whole; Apache 2.0 for `Z2BM4/Source/Foundation` (from BMS-Well-Ordering-Lean) | none found |

So both may be cited, not copied. All other pinned packages equal those in Mathlib's own manifest. The toolchain archive from the
Lean release page has the SHA-256 that GitHub gives for it (`25e7b3e1…8210`).

## 2. Sandbox

On the T14, everything in `~/outside/`. `tools/box.sh` runs a command in `bwrap` with `--unshare-all`, `--die-with-parent`,
`--new-session`, `--clearenv`, no capabilities, no new user namespaces; `/usr`, the toolchain and the packages read-only; own `/tmp`;
an empty home. `tools/run.sh` puts it under `lean.slice` (19 GB for all, 12 GB for this run, nice 19), on mains only, with the
lock `lake.lock`; `tools/portions.sh` gives the lock free every 240 s. Mathlib's compiled files came from Mathlib's own cache tool, in a
second sandbox with network and without the projects' code.

Test from inside, before the first build (`logs/sandbox-test.log`, same result for both projects):

```
not visible: /home/other  .ssh  .elan  .config  storage  outside  /run  /sys  /root  /mnt  /var  /etc/passwd  /etc/resolv.conf
/home: box; own home: []      processes visible: 5      interfaces: lo      no new user namespaces
not reachable: 1.1.1.1:443  192.168.0.1:80  192.168.0.157:22  127.0.0.1:22  github.com:443
curl: (6) Could not resolve host: github.com
writable: /home/box  /tmp  /w/A       (second project: /w/B/bms-bounds)
read-only: / /usr /etc /tc /checks /home /w /dev/shm and the packages
```

**Lake was not used for the end result.** `lake build` failed at one point only: it wanted to write a hash file into the read-only package
`proofwidgets` (target `widgetPackageLock`). I wanted to run that target once in the sandbox with network; the permission check refused
this ("Undermining Oversight"). I did not run it. Instead `checks/direct.py` (ours) calls `lean` for each module in the order of the
imports, in the sandbox without network. The lakefiles set no Lean options, so the result is the same as far as the modules go; it is
not a run of the authors' own build command.

## 3. Goucher: built, axioms clean

- 217 of 217 modules compile, 108 s at five jobs, no warnings.
- `#print axioms Z2BM4.z2_eq_bm4`: `propext`, `Classical.choice`, `Quot.sound`.
- Text search: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, no option that switches a check off. The macros are
  local tactics; the notations are local.
- Kernel replay from nothing, Mathlib's part included (`leanchecker --fresh Z2BM4`): exit 0, 222 s.

**End theorem:** `Z2BM4.z2_eq_bm4 : z2Ordinal = bm4Ordinal`, both of type `Ordinal.{0}`, no hypotheses.

- `z2Ordinal` is the supremum of the order types of all `Presentation`s: a formula with two number variables, without set variables and
  without membership, whose relation on the standard ℕ is decidable (`ComputablePred`), transitive and total, together with a
  finite Hilbert derivation from `Z2` of "every non-empty set has a minimal element".
- `Z2` is a two-sorted theory with 0, S, +, · and ∈: Q-type axioms, extensionality, the single induction axiom for sets, and comprehension for
  **every** formula, with set quantifiers and with number and set parameters. This is the usual Z₂. The full model on ℕ satisfies
  it (proved there), so it is consistent.
- `bm4Ordinal` is the order type of the matrices generated from the seeds (0^h)(1^h) by expansion, ordered by "reachable by a non-empty chain of
  strict expansions". The definition of parent, ancestor, ascending element,
  expansion and seeds agrees with Hunter's Definition 1.1 (arXiv 2307.04606v3), compared line by line. Two values that I computed with it
  agree with BM4 by hand: (0,0)(1,1)(2,1)(1,1)[2] = (0,0)(1,1)(2,1)(1,0)(2,1)(3,1)(2,0)(3,1)(4,1), and
  (0,0,0)(1,1,1)(2,1,1)(1,1,1)[1] = (0,0,0)(1,1,1)(2,1,1)(1,1,0)(2,2,1)(3,2,1). That the order is a well-order is proved, not assumed.

**Difference from the textbook definition.** Z₂ has to prove only the minimum principle, for some arithmetic formula that defines the relation. That the
relation is linear and decidable is only true, not provable in Z₂. By Kreisel's theorem (true Σ¹₁ sentences do not change the ordinal of a
Π¹₁-sound theory above ACA₀) the supremum is the usual one. That step is by hand, not in Lean.

**Judgement: holds as said**, with that one step outside Lean.

## 4. hzyhhzy, proof-theoretic-ordinal-results: built, axioms clean

**End theorem:** `BMSBounds.pto_eq_rowLimit (n : ℕ) : pto n = rowLimit (n+1)`, no hypotheses. (The reflection principle `FixedReflection n`, a
hypothesis of some lemmas, is proved for every n ≥ 1 in `positive_reflection`.)

- `pto n`: as `z2Ordinal`, with a derivation from `theory n`: the same basic axioms, induction for sets, and comprehension for prenex formulas with at
  most n blocks of set quantifiers, the first universal, and an arithmetic matrix; parameters allowed. For n = 0 this is ACA₀, for n ≥ 1 Π¹ₙ-CA₀.
- `rowLimit h`: order type of the generated matrices with at most h rows, in the same order.
- The lower bound uses the freedom in the definition: its formulas contain true arithmetic guards that `theory n` need not prove. By Kreisel's theorem
  this does not change the supremum; the authors say so too, as a paper argument (`PROOF.md`). `primitivePto_eq_pto` shows in Lean only that
  one may ask for a primitive recursive relation.
- Its file `Upper/prepare.py` writes 35 further modules from Goucher's sources (no network, hashes checked); run in the sandbox.

- Build: 515 of 515 modules (217 of Goucher's at `fd800ecc`, 298 of its own with the 35 written ones), no warnings; 111 s and about 5 min, five jobs.
- Axioms of `pto_eq_rowLimit`, `primitivePto_eq_pto`, `aca_eq_epsilon`, `pi11_eq_two_rows`, `Segment.independent_all`: `propext`,
  `Classical.choice`, `Quot.sound`. No other axiom in any of the 362 axiom reports of the build.
- Text search as in section 3, also on the 35 written modules: nothing found; higher `maxHeartbeats` and `maxRecDepth` only.
- Kernel replay from nothing (`leanchecker --fresh Forest`, which holds `pto_eq_rowLimit` and all it needs): exit 0, 242 s. `Primitive` and
  `SeedIndependence` were not replayed. These two long replays ran under the memory limit but without the lock, so as not to hold up builds.

**Judgement: holds as said**, with the same step outside Lean (Kreisel) between this definition of the ordinal and the usual one.

## 5. hzyhhzy, laver-table-results: only `zermelo/lean` and `iblp/030/lean`

Commit `e293216d0d51591e1c216c9f0b91136f2c52d212` (23 Dec 2026), Lean v4.33.1 (archive SHA-256 `890afd18…f235`, as GitHub gives it), no Mathlib,
only `Std`. No licence for the whole (four subfolders that we did not use carry one): cite, do not copy. Same sandbox, writable only `/w/C`
(`logs/sandbox-test-C.log`). Their scripts `check.py` and `verify.py` were read (no network, they compile and replay) but not run; `checks/direct2.py`
does the same in portions.

### 5a. Zermelo: `Zerm.Z_truePiOne_not_proves`, `Zerm.standard_periods`

- `Z_truePiOne_not_proves : ¬ Proves SF.Axiom true SF.unbounded`, no hypotheses.
- `SF.Axiom`: extensionality, empty set, pairing, union, power set, infinity, foundation (every non-empty set has an ∈-minimal element) and separation for
  every formula of the pure language (=, ∈) with parameters. So Zermelo set theory with foundation, without choice and replacement. Nothing is missing.
- `Proves _ true`: finite classical natural deduction with equality, plus one rule: every bounded arithmetic formula (0, S, +, ∸, ·, ^, div,
  mod) that is true in ℕ for all values holds for all elements of ω. That is Z + all true Π⁰₁ sentences.
- `SF.unbounded` is a translation into the language of sets of "for every x there are m and a code t of a table on 2^m elements with the successor rule and
  left distributivity, whose row 1 has no 0 in the columns 1 to x". Quantifiers range over the least inductive set; the operations are defined by recursion
  as "belongs to every relation closed under the step".
- `standard_periods` says that the **arithmetic** sentence, before the translation, is true in ℕ if and only if for every x there is m and a Laver table on 2^m
  elements (defined by the two laws alone) in which every period of row 1 is above x. It does not speak of the translated sentence. For that
  there are the definitions, which I read, and `full_witness`: in the countermodel the translated sentence is equivalent to the arithmetic one in the model's own ω.
- The proof gives a model (`countermodel`, no calculus in the statement) of Z + true Π⁰₁ in which the sentence fails.

**Judgement: holds as said**, on the reading of the definitions. For us: this is much stronger than LU-A-T3 (PA does not prove it), and as described it does
not use Qi's bound. It says nothing on ZFC, and not whether the periods are unbounded.

### 5b. iBLP: `IBLP.WF030.iblp030` and `successor030`

- `iblp030`: the relation "key of x below key of y" is well-founded on the standard diagrams with key at most that of D = I[0][3][0]. `iblp030_strict`: the
  same for those strictly below D. `initialWellOrder030` and `successor030` add that both are strict well-orders and that the closed one is the open one
  with one point more. No hypotheses.
- A diagram is a list of rows (period, list of points, marks); `Standard X` means that X comes from one of the starting diagrams `entry (i+2)` by a finite sequence of
  the operation `op`; keys are compared lexicographically as lists of lists of numbers. `op` is a transcription of DEN2 from the web program "Notation Explorer Rewritten";
  that it agrees with DEN2 rests on the authors' reading and on a test of 1,172 outputs that I did not run.
- **Not in Lean:** that the order type below D is the ordinal of Z₃. The README says so itself (a paper of 65 pages in Chinese, "awaits independent review").

**Judgement:** well-order of this initial segment: holds as said, for the system as defined there. "Order type = |Z₃|": not established by the Lean code.

### 5c. Build and checks

- iBLP: 2 modules, 48 s. Zermelo: 109 modules (51 own, 58 from `finite-order/lean` and `laver_table_lower_bounds/lean`), 48 s. No warnings.
- Axioms of all theorems named in 5a and 5b: `propext`, `Classical.choice`, `Quot.sound`.
- Kernel replay from nothing, with everything imported (`leanchecker --fresh`): `Successor` (with `IBLP030`) 114 s with waiting, `ZConclusion` 112 s; both exit 0.
- Text search as in section 3: nothing found in the files used.

## 6. How the results fit, and what is of use here

- The two results on ordinals use one definition of presentation, one coding of the matrices and one order; the second project imports the first. Together:
  |ACA₀| = ε₀ = 1 row, |Π¹ₙ-CA₀| = n+1 rows for every n, and |Z₂| = all matrices, strictly increasing in n (`pto_strictMono`, `fragment_lt_full_bms`).
  The value for two rows agrees with the known one, ψ₀(Ω_ω) for Π¹₁-CA₀ (known from the literature, not proved there).
- Citable for I-1 and I-2, with "Lean, built and replayed by us as stated in this note": the calibration by rows. So the question "patterns of order n against
  matrices of n rows" (`literature-problems/NOTE.md`, section 2) now has a fixed second side: a map between patterns of order n and matrices with h
  rows, in either direction, gives a comparison with Π¹ₕ₋₁-CA₀. Whether there is such a map I have not examined.
- `Segment.independent_all`: the minimum principle for the matrices below (0^{n+2})(1^{n+2}), in the coding given there, is independent of Π¹ₙ-CA₀.
- The Zermelo result bears on `CONJECTURES.md`, LU-A-T3, and on nos. 1 and 4 of `literature-problems/NOTE.md`. If the periods of all Laver
  algebras tended to infinity provably in PA (Conjecture 1 of Aguilera and Iannella as printed), PA would prove that the first-row periods of the tables of size 2^m
  are unbounded; now not even Z with all true Π⁰₁ sentences proves that. That argument (restrict to sizes 2^m) is by hand. It replaces the use of
  Qi's bound there. For "A_∞ is free" one needs in addition that its equivalence with unbounded periods is provable in Z (Dougherty and Jech; not looked up).
- None of this may be copied: no licence covers the parts named. Adam P. Goucher and hzyhhzy are to be cited with the commit; both projects say that a language model did
  much of the work.

## 7. What was not checked

- The proofs themselves were not read, only the statements and the definitions they rest on. For the proofs we rely on Lean's kernel.
- Kreisel's step from this definition of the ordinal to the usual one (sections 3 and 4): by hand, from the literature.
- The checker is the kernel of the same toolchain, not an independent one. The compiled Mathlib files are those of Mathlib's own cache.
- The authors' own build commands (`lake build`, `check.py`, `verify.py`) were not run, see section 2.
- Of the other files in `laver-table-results` (large cardinals, q(5), Z₂, Busy Beaver) nothing was built. The proof of 5a was looked at only in outline.
- iBLP against DEN2, and the paper on Z₃.

Everything is still in `~/outside/` on the T14 (sources, compiled files, logs, scripts); it can be deleted as a whole.
