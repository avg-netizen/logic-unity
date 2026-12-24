# weak-base-page: the page on RCA₀, results of 24 December, and one reading from start to end

24 December 2026, Claude (Opus 5.6), subagent. Page: `lanes/main/weak-base/EXPOSITION.md`, version of efa441c. The page is not changed. All texts, old and new: `scratch/texts.md`; the page with all of them put in: `scratch/preview.md`; `python3 scratch/texts.py apply` would put them in (each old text is checked to occur exactly once).

## 0. Weak or missing
1. The reader is a session of the same model as the authors, and wrote some of the results (PAT on codes) and read others before (`Kpi`, `Gts`).
2. In this lane I compared the new sentences with the statements printed by Lean. The older rows of the tables I read, but did not compare again with Lean; `page-read` did that this morning.
3. `RoadWeakBasePit*` has † on the page until `read-3` reports. I read the statements of `PitCov` and `PitSen` only.
4. The page gets longer, 9,736 to about 10,250 words.

## 1. Errors on the page
| Text | What was wrong |
|---|---|
| 1 | "except the last three rows": there are four rows on other bases |
| 2 | "at present there is none" (without a second reader): `flm_pi2_prv`, `flmPi2_shape` have none. The list of files with printed statements left out all names from `Kpi*` and `Pit*` |
| 3, 3b, 3c | "proved on the usual numbers, in Lean, not in RCA₀" and "a bound for the codes is needed": overtaken. Π¹₁-CA₀ derives the finite form (`pi1_flm`, was not on the page); the bound is an explicit function already in RCA₀ (`Pit.le_cap`) |
| 4 | "one implication is proved", then three follow; "canonical codes" where the page says "canonical tapes" |
| 5 | `covc_gf_prv`, `covc_between`: the reader `reader-1` was not named |

## 2. Used without explanation, or said twice
Θ, `ResC m`, "mark", WO(…), Π¹₁-CA₀ (used in section 2, explained in section 6), "covering principle"; "legal source", used before it was explained. ACA₀ was explained twice. The older theorem on bases with one more condition (`RoadWeakBaseBas*`) is contained in the rows for every base and goes out. Texts 6 to 11.

## 3. What was missing
| Result | On the page before | Text |
|---|---|---|
| `nd_u2_prv`, the system with variables for sets | no | 15, 15b, 16 |
| `nd_pa_prv`, the usual arithmetic from the tapes directly | no, only from ε₀ | 15 |
| Implications from Π¹₁-CA₀ | in section 6, in one sentence | 12, 13 |
| Finite form with a bounded part | as a point under "What is not claimed" | 17, 17b |
| The two sentences on arithmetic with a bounded part | no | 17b |
| Finite form with k + i rows (`Fnl*`) | complete | none |
| Search on base steps | no | 14 |
| The results on arithmetic in section 0, and in section 7 | no | 19, 20 |

I went through the groups of modules `RoadWeakBase*` added since 23 December, 22:00, by name. The other groups that the page does not name (`Clo`, `Clt`, `Nam`, `Fin`, `Tap`, `Skl`, `For`, `Fos`, `Rst`, `Lgs`, `Lok`, `Soc`) carry proofs or definitions behind rows that are there, or comparisons with ℕ. I did not open them all.

## 4. Names
`scratch/Names.lean` prints for each name in `names.txt` (all of the new page) every constant of the project that ends with it, with statement and axioms: `Names.log`, exit 0, no axiom beyond propext, Classical.choice, Quot.sound. Not found: `resC_zero`, `woc_zero`; they are in a scratch file, and the page says so. For short names such as `step` the log lists several constants; the right one is in the namespace named on the page. All folders and modules that the page names exist.
