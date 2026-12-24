# Names for `OrdE`

24 December 2026, agent D (Opus 5.6). Claim `*claude-opus56-names-orde*`. Scoped trial on part of blocked row 1; no safeguard stop.

## What is missing

* **`Names OrdE` ↔ `NamesC` is not proved.** What is proved is `Names OrdE ↔ NamesC ∧ JumpP` (section 2). `JumpP` is a statement on names of ordinals only: a program for certain steps to larger epsilon numbers. Whether `NamesC` alone gives it is open here. I found neither a proof nor a reason against it.
* The same for A's class: `Names OrdJ ↔ NamesC ∧ NextP`, with `NextP` the first of these steps, the next epsilon number.
* `NextP` is known on part of the names only (section 4). For the other steps of `JumpP` nothing is known without a hypothesis, not even from a complete table of blocks.
* `NamesC` is open and stays a hypothesis. Nothing here is about blocks for the epsilon numbers from φ(ω,0) on and below C.
* The programs go through all finite derivations and are not meant to be run.
* No second reader yet.

**On whom it rests.** That `NamesC` gives product and power on names has one step by Gemini (`GeminiCrossRootNamesBridge`; see N:names-c-to-a). `next_known`, `next_of_table` and `ordJ_of_table` use `GeminiCrossRootEpsLevel` (checked, N:integrate-gemini-1). The closed forms of section 1 use no result of Gemini's directly.

## 1. Which ordinals the closing rows give

T is a word of steps, F its effect on ranks, x ≥ ω. Always one of three forms, read off T [Lean: `cap_law`, `lap_law`]:

| T contains | sup_n F^n(x), one closing row |
|---|---|
| products only | max(x, D) · Y^ω |
| powers, no self-power and no closing over one | max(x, D) ^ (Z^ω) |
| a self-power, or a closing row over one | ε_(ix(max(x, D)) + a) |

* Y is the product of the factors and Z the product of the exponents of T. D is the largest of the ordinals that a closing row inside T compares with; in the second and third row also factors and exponents count.
* ix(x) is the least c with x < ε_c. So the third form with a = 0 is the next epsilon number above x.
* a is 0 or ω^(ω·k+n), with k and n read off the nesting of the closing rows in T: each further closing row raises n by one.
* **`lap`** (two closing rows): the same three forms with ω^ω in place of ω; in the third form k goes up by one and n becomes 0. Over a plain self-power this is k = 1, n = 0.

So the effect of every word is a composition of five simple steps: self-power, product, power, maximum with a constant, and x ↦ ε_(ix(x)+a). The same holds after closing, so nested closings need nothing new.

## 2. From names of x and T to a name of the result

`JumpP`: one computable function takes a name of x ≥ ω and k, n, and gives a name of ε_(ix(x) + a), a as above.

**`Names OrdE ↔ NamesC ∧ JumpP`** [Lean: `ordE_iff`]. Under both, the program for `OrdE` never gives a wrong name on any tape (`right_ordE`).

* The first two forms need only `NamesC`.
* The third form needs `JumpP`, and it cannot be avoided: from names for `OrdE` one gets `JumpP`. Take a block of `OrdC` with rank ω^(log x), put the word for k, n behind it, and read the name of the tape.
* `JumpP` follows from `NamesC` and a program for c ↦ ε_c on names (`jump_of_eps`, `ordE_of_eps`).

**Is the ε-jump in the cone needed?** Not for the equivalence. It is needed for the only way I have to get the next epsilon number without a hypothesis (section 4): the program for names on `OrdK` reads the block with the jump, and that tape must be reached by calls from some T_n.

**Why `NamesC` does not give it at once.** Given a name of x, a search can find names of epsilon numbers above x. To answer, it must also know that no epsilon number lies between. A tape of `OrdC` with the jump as last step would show this, but such tapes are in `OrdC` only for some blocks (`eightT` is a block with a jump and lies outside, `far_in`). This paragraph is by hand and is no proof that `NamesC` is too weak.

## 3. Taking a block apart

Done [Lean: `right_DE`]. Words are objects of their own beside the blocks, given by their rows at one place; the "name" of a word is its list of simple steps with names. There are nine ways to build a block or a word, and each has the condition `OpOk`: `right_blkA` (leaves), `op_app`, `op_back`, `op_selfW`, `op_coef` (product and power), `op_catW`, `op_capW`, `op_lapW`. Since the parts of a word are words, this uses `OpOk.cls` on blocks and words together and not `names_with_iff`. The test `orde-test` is not used.

## 4. The smaller class, and what is known of the next epsilon number

* **`Names OrdJ ↔ NamesC ∧ NextP`** [Lean: `ordJ_iff`], by `names_with`.
* **From a table** [`next_table`]: a computable table of blocks for epsilon numbers whose jumps are in the cone gives a program for the next epsilon number. It is never wrong. It answers if the last epsilon number up to x is in the table. No hypothesis on names.
* **Known part** [`next_known`]: it answers whenever the last epsilon number up to x is below φ(ω,0) or at least C.
* **One hypothesis for all** [`next_of_table`, `ordJ_of_table`]: the table that would give `NamesC` (`namesC_of_phiOm_gap`) also gives `NextP`, and so names for `OrdJ`. For `OrdE` I have no such statement.

## 5. Texts for the pages

`OPEN-TARGETS.md`, section 5, row `OrdE`. Old: "the next epsilon number among them (`ordE_iff`)."
New: "the next epsilon number among them (`ordE_iff`); a program for c ↦ ε_c on names would be enough for these steps (`jump_of_eps`). For the class `OrdJ` between `OrdB` and `OrdE` only the next epsilon number is needed (`ordJ_iff`); it is known if the last epsilon number up to the given ordinal is below φ(ω,0) or at least C (`next_known`)."

`STATE.md`, line on tapes outside `OrdA`. Old: "contains `OrdB` and `farQ` and has a test too, but no names: `ordB_sub`, `known_in`, `ordE_test`, no second reader yet)"
New: "contains `OrdB` and `farQ` and has a test too: `ordB_sub`, `known_in`, `ordE_test`; it has names if and only if `OrdC` has and a program does the epsilon steps on names: `ordE_iff`; no second reader yet)"

`RoadRootCrossRoot.lean`, after the line for `RoadCrossRootNamesOrdELaw`:
`import LogicUnity.CrossRepo.RoadCrossRootNamesOrdE`
`import LogicUnity.CrossRepo.RoadCrossRootNamesOrdEJump`

## 6. Checks

Modules `RoadCrossRootNamesOrdELaw`, `RoadCrossRootNamesOrdE`, `RoadCrossRootNamesOrdEJump`. Official builds completed (6606, 6654, 6665 jobs, exit 0); `leanchecker` exit 0 on all three (`scratch/replay2.log`; `replay.log` is a failed start with wrong module names). The printed audits show only `propext`, `Classical.choice`, `Quot.sound`.
