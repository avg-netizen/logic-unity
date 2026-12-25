# Outside Lean projects on Z₂ and the Bashicu matrices: build and reading (24 December 2026)

Work in progress. State of each part is given; what is not listed as done is not done.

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
- Kernel replay: not done yet.

**End theorem:** `Z2BM4.z2_eq_bm4 : z2Ordinal = bm4Ordinal`, both of type `Ordinal.{0}`, no hypotheses.

- `z2Ordinal` is the supremum of the order types of all `Presentation`s: a formula with two number variables, without set variables and
  without membership, whose relation on the standard ℕ is decidable (`ComputablePred`), transitive and total, together with a
  finite Hilbert derivation from `Z2` of "every non-empty set has a minimal element".
- `Z2` is a two-sorted theory with 0, S, +, · and ∈: Q-type axioms, extensionality, the single induction axiom for sets, and comprehension for
  **every** formula, with set quantifiers and with number and set parameters. This is the usual Z₂. The full model on ℕ satisfies
  it (proved there), so it is consistent.
- `bm4Ordinal` is the order type of the matrices generated from the seeds (0^h)(1^h) by expansion, ordered by "reachable by a non-empty chain of
  strict expansions". The definition of the expansion agrees with Hunter's Definition 1.1 as I know it. Two values that I computed with it
  agree with BM4 by hand: (0,0)(1,1)(2,1)(1,1)[2] = (0,0)(1,1)(2,1)(1,0)(2,1)(3,1)(2,0)(3,1)(4,1), and
  (0,0,0)(1,1,1)(2,1,1)(1,1,1)[1] = (0,0,0)(1,1,1)(2,1,1)(1,1,0)(2,2,1)(3,2,1). That the order is a well-order is proved, not assumed.

**Difference from the textbook definition.** Z₂ has to prove only the minimum principle, for some arithmetic formula that defines the relation. That the
relation is linear and decidable is only true, not provable in Z₂. By Kreisel's theorem (true Σ¹₁ sentences do not change the ordinal of a
Π¹₁-sound theory above ACA₀) the supremum is the usual one. That step is by hand, not in Lean.

**Judgement: holds as said**, with that one step outside Lean.

## 4. hzyhhzy: read, build running

**End theorem:** `BMSBounds.pto_eq_rowLimit (n : ℕ) : pto n = rowLimit (n+1)`, no hypotheses. (The reflection principle `FixedReflection n`, a
hypothesis of some lemmas, is proved for every n ≥ 1 in `positive_reflection`.)

- `pto n`: as `z2Ordinal`, with a derivation from `theory n`: the same basic axioms, induction for sets, and comprehension for prenex formulas with at
  most n blocks of set quantifiers, the first universal, and an arithmetic matrix; parameters allowed. For n = 0 this is ACA₀, for n ≥ 1 Π¹ₙ-CA₀.
- `rowLimit h`: order type of the generated matrices with at most h rows, in the same order.
- The lower bound uses the freedom in the definition: its formulas contain true arithmetic guards that `theory n` need not prove. By Kreisel's theorem
  this does not change the supremum; the authors say so too, as a paper argument (`PROOF.md`). `primitivePto_eq_pto` shows in Lean only that
  one may ask for a primitive recursive relation.
- Its file `Upper/prepare.py` writes 35 further modules from Goucher's sources (no network, hashes checked); run in the sandbox.

Build, axioms and replay: open.
