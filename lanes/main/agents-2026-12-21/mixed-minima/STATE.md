# MIXED-MINIMA: the full state

This text comes from ROADMAP.md at commit be03e77 (23 December 2026), where it was one row of a table; it was moved here on the same day and cut into items at its full stops and semicolons. ROADMAP.md keeps a short form. Paths start at the root of the repository. Bold that opens in one item may close in a later one.

## Target and state

- Under `Leveled`, does every recognized Mixed tape have a pointwise-least admitted dyadic chart? The known counterexample is not a Mixed tape at any base [lane, `Parser.lean`].
- **State 2026-12-21 [Lean], not settled** (`RoadMixedMinimaStem`, `RoadMixedMinimaParser`; note `lanes/main/agents-2026-12-21/mixed-minima/NOTE.md`): every Mixed tape is `stem ++ U` with U linked, and its charts restricted to the first five addresses are admitted charts of the three-row `stem` (`stem_of_chart`, no totality needed), and under `Leveled` all of these occur (`chart_iff`);
- the local test on five addresses is the same for both tapes (`prefix_iff`, no totality needed);
- a least chart of any Mixed tape restricts to a least chart of the stem and begins `[0,1,2,4,t]` with `Triple 2 4 t` and `256 ≤ t` (`least_prefix`, `linked_least`, `triple_256`);
- the generator orbit is never the least chart (`gain_limit_not_orbit`);
- the stem has a least chart iff some t with `Triple 2 4 t` is below the fifth address of every admitted stem chart (`stem_least_iff`).
- **Residual:** with τ the least t such that `Triple 2 4 t`, no `Triple 2 z t` with z ≥ 5 ends below τ.
- A counterexample leaves every recognized Mixed tape without a least chart at once.
- It is the anchor-2 case of the triple arithmetic;
- A-R1802–1829 cover anchors 0 and 1.
- **Residual 1 answered 2026-12-21 by another Claude session [Lean: filed by the main thread as `RoadMixedMinimaAnchor`, `RoadMixedMinimaLeftover` and built at 18:57 CST, 6151 jobs, standard axioms]** (notes in `_Inbox/gemini/claude/logic-unity-claude-desk-2026-12-21/` and `-b/`): every admitted chart of the stem has fifth address ≥ 256 (`chart_all`), and `Triple 2 4 256 → Least stem [0,1,2,4,256]`;
- with Dougherty's value j₍₇₎(κ₂) = γ₂₅₆ [source] the stem has the least chart [0,1,2,4,256].
- **Open: Residual 2**, addresses 5 onward.
- **The cited value is now a theorem, 20:00 CST [Lean]** (`RoadStem256Base`, `RoadStem256Levels`, `RoadStem256`; note `lanes/main/agents-2026-12-21/mixed-minima/round2/NOTE.md`): `Triple 2 4 256` (`triple_two_four`), 256 least (`tau`), and **the stem has the pointwise-least chart [0,1,2,4,256] with no hypothesis** (`stem_least`);
- Dougherty's j(7)(κ₂) = j(12)(κ₃) = j(13)(κ₃) = γ₂₅₆ (`left_powers`) and the orbits 1, 4, 16, 256 and 2, 4, 256 at height 257.
- No table of height 257 is evaluated: a general step lemma (`stage`) reads periods from above, starting from the jump 1 ↦ 16 ↦ 256 of 2¹⁶ − 2 and applied thirteen times.
- Under `Leveled`, any least chart of a legal Mixed tape must begin [0,1,2,4,256] (`mixed_fifth`).
- **Residual 2 (addresses 5 onward), not settled [Lean, `RoadMixedMinimaResidualColumns`, filed unchanged from the inbox and built 22 December, 6155 jobs]:** every admitted chart of the eight-row gain limit lies at or above `floorChart` = [0, 1, 2, 4, 256, 2^(2^2059), tower(C2 8), tower(C2 16), tower(C2 32), tower(C2 128)], and if `floorChart` is admitted it is the least chart (`gain_floor`, `gain_least_of_admitted`).
- Whether it is admitted needs four values (U1–U4), the first being a word 4 ↦ 256 ↦ 2^(2^2059);
- that is Dougherty's expected value, proved by him only one level down and stated by him not to generalize [source: Dougherty II §8].
- **Blocked on that open optimality question;
- park until a new method for exact critical values appears** (the `stage` lemma of `RoadStem256` reaches 256, not this level)

**Correction, 24 December 2026 [Lean, `RoadMixedLeastSix`; `agents-2026-12-23/least-six/NOTE.md`]:** `floorChart` is a lower bound for every admitted chart of the eight-row gain limit, but it is not admitted itself (`floor_not_admitted`: the seventh address is at least tower(C2 16), `gain_seven`). So the hypothesis of `gain_least_of_admitted` is false, and "the least chart if it is admitted" says nothing. Whether the tape has a least chart stays open.
