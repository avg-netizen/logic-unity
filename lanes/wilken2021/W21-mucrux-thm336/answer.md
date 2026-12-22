I did not prove Theorem 3.36, and I don't think it can be proved as stated: I found a configuration that refutes it. The same configuration refutes all three of W20's sufficient conditions (`MuCruxAll`, `MtsRejectAll`, `MtsLexMaxAll`). None of the six `thm_3_36_*` names you asked for are defined. That is deliberate, because none of them holds unconditionally.

**The configuration.** Take epsilons `c < y < u` and a multiplicative principal `w` with:
- `u ≤ µ_c < w`;
- `w ≤ µ_y` and `w ≤ µ_u`;
- the `c`-localization of `y` is `(c, y)`;
- the `y`-localization of `w` is `(y, u, w)`.

The cause is that µ is not nested: `y` and `u` both lie in `(c, µ_c]`, yet `µ_y > µ_c`.

**What is proved in Lean, assuming such a configuration exists:**
- **The three hypotheses fail** (`crux_hypotheses_fail_of_config`):
  - `head ts^y(w) = u ≤ µ_c` breaks `MuCrux`.
  - `mts_c(w) = (c, y, w)` is a genuine µ-covering, so `MtsRejectAll` fails at `(c, w)`. This is not an artifact of `MuCrux` dropping the `mts`/localization structure.
  - `(c, u, w)` is an equally short µ-covering that is lexicographically larger than `mts_c(w)`, so `MtsLexMax` fails. That is Lemma 3.29(3) of the paper, which Wilken calls "immediate".
- **Theorem 3.36 itself fails** (`EvalConfig.thm_3_36_full_fails`): over base 1, with three more localization facts, `(c, u, w)` and `(y, u, w)` are both in TS. Definition 3.35 case 4 sends both to the same auxiliary sequence `(c)⌢sk_w(y)`, so `o(c, u, w) = o(y, u, w)`. That breaks 3.36(2) and 3.36(3).
- `thm_3_36_status` records both directions: W20's reduction, and the refutations.

**Not in Lean:** the existence of the configuration. I checked an explicit candidate by hand against Def. 3.6, Def. 2.32 and Lemma 6.5 of [10]:
- `y = ϑ^c(Ω₁·ϑ₁(Ω₂²·ω+1))`, `u = ϑ^y(Ω₁²·ω)`, `w = ω^{u·ω}`;
- `c = ϑ(Ω₁·λ)`, with `λ` chosen so that `ι_{1,c}(λ) = u`.

It is consistent with every proved lemma I compared it against. The steps that most need an independent check are the localizations and the construction of `c`. Formalizing the existence would need concrete ϑ/ι/localization evaluation across three bases, which is a project in its own right.

**Verification:** `lake build LogicUnity.CrossRepo.Wilken2021Thm336Uncond` completed with no errors or warnings in the new files. All 68 public theorems print only `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`. No W1–W20 file or `lakefile.toml` was touched, and there was no git activity or deletion.

I skipped the §3.3 bonus (Def. 3.37, `nuTS`/`kappaTS`), since it builds on Theorem 3.36.

I also saved a memory note so future Wilken lanes don't try to prove these statements again.

Files are in `lean/LogicUnity/CrossRepo/`, plus the report:
- `Wilken2021Thm336UncondCrux.lean`
- `Wilken2021Thm336UncondEval.lean`
- `Wilken2021Thm336Uncond.lean`
- `lanes/wilken2021/W21-mucrux-thm336/REPORT.md`
