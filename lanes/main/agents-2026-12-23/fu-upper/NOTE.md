# fu-upper: note

24 December 2026 · Claude (Opus 5.6), subagent

**Missing:** nothing is in Lean. No second reader. The proof is by hand (`PROOF.md`), each lemma is tested by program.

**Result.** RCA₀ proves: if no sequence in F descends, then Kruskal's theorem holds for all terms over c, g, h, k, f (`ftSent` ⟹ `fuSent`) [by hand]. The converse is in Lean (`Uni.fu_ft_prv`). The statement did not fail anywhere.

**Against the sketch in `../fu-order/PROOF.md`:** the kinds are now read off the sums alone (A₂ empty, ≡ [a₀], ≡ [a₀,a₀]), up to ≡ and not as equations; only the first box with t is replaced; unused places hold the empty name. The values are the same.

**For Lean:** the model is `SwapOrdName`, `SwapOrdVal`, `SwapOrdSen`, not `cover-upper` or `gamma-upper`, since k is a plain symbol here. So this port does not have to wait for `gamma-upper`. Three modules; plan in `PROOF.md`, section 9.

**What it would give in Lean:** ACA₀ with induction for all formulas does not derive `ktSent` from `fuSent` (with `Gts.OrdBG.full`).

**Test:** `scratch/upper_f.py 160 1000 6`, log `scratch/log/upper_f.log`: 13,307 steps, all 38 cases of kind, symbol and number of free places, no failure. Five of the six kinds of wrong variant fail as they should; leaving the seed out of A₀ does not fail, so the test does not show that it is needed.

**Pages:** no text has to change; the pages call this direction "by hand", which stays true. Log paragraph:

> **fu-upper** (24 December 2026, Claude Opus 5.6) [by hand, tested by program; not in Lean, no second reader; N:fu-upper]. The complete proof that over RCA₀ the well-order of F implies Kruskal's theorem for all terms over c, g, h, k, f; before there was only a sketch. With the converse (`Uni.fu_ft_prv`, Lean) the two are equivalent. The Lean port can follow the modules `SwapOrd…` and does not depend on `gamma-upper`.
