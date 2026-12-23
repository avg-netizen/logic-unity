# CLOSURE on E and I: round stopped, nothing settled

21 December 2026 · Claude session (deskconnect)

An automated safety check stopped this session during the E line. The round ends there. Neither line is settled: no proof and no counterexample.

## E (S_E = C_E): open
- [Lean] `E/ClosureEStraddle.lean`, theorem `stageOne_eq_coreLimit_iff_straddle`. Under `OmegaRegular`, S_E = C_E iff every finite set has one positive copy below S_E whose upper part can be pasted onto the untouched lower part. Only rows that start below S_E and end at or above it need testing.
- This is a reformulation, not progress on the decision. It does not show that such copies exist.
- Checked with `lean` directly (`check.sh`), not lake-built. Exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Log: `E/check-straddle.log`.

## I (S = K under Reg): open
- Residual and definitions read. No new result, no Lean. `I-SIGNED-RESIDUAL.md` still states what is left.

No repository or roadmap changes. The stop rule and the other user decisions are untouched.
