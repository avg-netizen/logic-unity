# Second reader: the bridge to Wilken's functions, and `wilken-svo`

Read: the definitions behind `Agreement` and `CompleteBelow`, the reports A-R1177, 1203, 1395 and 1290, the paper (G. Wilken, *Pure Σ₂-elementarity beyond the core*, arXiv 1710.01870v5, local text: Definitions 2.17 to 2.45, 3.3 to 3.44, 3.54 to 3.80), and D's `wilken-svo` (c80d2a4). My program `scratch/w21.py` is written from the paper, not from the Lean files.

## 1. Errors and what is missing

**No error in the statement of `complete_below_svo`, and none found in the definitions it uses.** To correct in the texts (sent to D):

1. N:wilken-svo, section 2: "ν and μ are its ≤₂-minimal points" is too wide. Only the ≤₂-minimal *multiples of κ_x* count (`NuSet`). ε₀+1 is ≤₂-minimal in the component of ε₀ and is not a ν-point. N:wilken-scope is right.
2. N:wilken-svo, section 5: the clause of Lemma 3.80(7b) is about the depth of tracking chains. κ, μ, ν and the wall do not use it.
3. ROADMAP-DETAILS, WILKEN-BRIDGE: "the points ν, their number μ". μ is the index of the last one; the order type is μ+1.
4. A-R1395 uses the chain ((υ₁,1)). The clause already fails at ((ε₀,1)), the ordinal ε₀·2 (section 3).

Missing or not checked:
- That the printed and the repaired evaluation function o are equal below the BHO is a hand proof with computation; only its deciding step is in Lean (section 4).
- I did not read the proofs of the older modules or of D's three modules line by line, only their statements and the assembly.
- The native side has no program. At small ordinals it rests on the Lean theorem, on Proposition 1.1 of the paper and on a hand check at ω.
- Above 1^∞ I compared only the printed text of the definitions, no values.

## 2. The definitions

| Lean | Says | Same as N:wilken-scope and the paper? |
|---|---|---|
| `presents (· ≤ 2) false R` | a ≤_k b iff a ≤ b and both initial segments satisfy the same formulas with at most k blocks of quantifiers, parameters below a, in ≤, ≤₁, ≤₂ (k = 1, 2) | yes, definition of R₂ in section 1 of the paper |
| `lhVal`, `kappaVal` | `lhVal ξ`: the ξ-th least maximum of a pattern; `kappaVal`: the least point below it in ≤₁. `kappaVal_spec`: this is the ξ-th ≤₁-minimal point and the last point of its component | yes |
| `NuSet`, `nuVal`, `muVal` | ≤₂-minimal multiples of κ_α in the component, their enumeration, the index of the last | yes |
| `muBase`, `lambdaOp`, `rhoOp`, `chi`, `iotaT`, `zetaDeg`, `bar`, `loc` | Definitions 3.6, 2.45, 3.11, 3.3, 2.42, 2.34, 2.32 | yes |
| `tsExt`, `IsLamRS`, `IsLamTS` | Definitions 3.16 to 3.24 | yes |
| `evalO` of W25 | Definition 3.35 with another covering in Definition 3.34 | **changed on purpose**, section 3 |
| `kappaCut`, `localKappaPrincipal`, `nuPrincipal` | Definition 3.37 | yes |
| `body`, `fullNu` | Definitions 3.43, 3.44. In clause 5 of dp the whole logarithm is evaluated at once; clauses 2 and 3 give the same value | yes |
| patch W84/W98 | an earlier import used the wrong branch at arguments above 1^∞ (A-R1290) | after the patch as printed; **below 1^∞ the patch does nothing** [Lean, `global_idle`] |

Outside their domain the functions have junk values: above A on the native side; for uncountable arguments and for indices above μ on the other side. No index of the theorem is there.

`Agreement` and `CompleteBelow` say what N:wilken-scope says. At an index that is not an epsilon number `CompleteBelow` speaks of κ and the wall only.

## 3. The three reports [computation, own program]

All three are right about the printed text.

- **Lemma 3.29(3)** (A-R1177, 1203). With D_i = Ω_i²·ω, K = ϑ₁(D₂+1), Λ = ϑ₁(D₂+ϑ₁(ϑ₂(D₃+1))): c = ϑ₀(Λ), y = ϑ^c(K), u = ϑ^y(D₁), w = ω^(u·ω). Then c < y < u < w, μ_c = u, μ_y > w, μ_u = w. The coverings from c to w are (c,y,u,w), (c,y,w), (c,u,w). Definition 3.28 gives (c,y,w); the lexicographically greatest is (c,u,w). The printed lemma also has a misprint: it says min-cov from α to α.
- **Theorem 3.36(2), (3)** (A-R1203). (c,u,w) and (y,u,w) are tracking sequences, the first smaller. The printed o gives both the same value, so ts(o(y,u,w)) = (c,u,w). With the lexicographically greatest covering the values differ and ts returns both sequences.
- **Lemma 3.80(7b)** (A-R1395). Take α = ((ε₀,1)), the chain of ε₀·2. By Definition 3.64, case 2.1, it is its own maximal extension; it has no critical pair, because χ(1) = 0. The lemma says dp = 0. Definition 3.79 gives dp = ε₀, and ε₀·2 + ε₀ = ε₀·3 is the next ν-point, as part (1) of the same lemma says. The other statement of (7b), the value of o(me(α)), holds here.

The point c lies above the BHO. A limited search (1108 epsilon numbers c with names of size at most 6) found no smaller example.

These are remarks on formulas of the paper. The proofs of its Theorem 4.2 were not examined.

## 4. Below the BHO the repair has no effect

*Claim.* For indices below the BHO, κ, μ, ν and the wall are the same with the printed and with the repaired function o.

*Proof.* [hand, except where marked]
1. For an epsilon number a < BHO, μ_a is below the next epsilon number [Lean, `muBase_one_lt_nextEps_of_lt_towerID_one`]. So a reference sequence has at most one member.
2. If no epsilon number lies in (a, μ_a], the only covering from a to b > a is (a,b), and only if b ≤ μ_a [Lean, `one_cover`].
3. The two versions of o differ only in the covering used in Definition 3.34, when γ < β. This call comes from case 4 of Definition 3.35, from a block with at least two members. By 1 it is the last block, (…,γ,β₁), so β₁ ≤ μ_γ. By 2 both versions take (γ,β₁) [Lean for this step: `same_cover`, `same_h`].
4. The next call has again at most two members, below the BHO in the first place. Induction along the recursion. ∎

*Computation.* The two versions gave the same κ and wall on all 1911 ordinals below 1^∞ with names of size at most 6 (levels up to ϑ₃), and the same wall and last ν-point on 3000 random lists of coordinates below SVO.

So D's theorem also holds for the printed functions, with the grade of this section. To have it in Lean, one has to carry "at most two members, the first below the BHO" through the recursion.

## 5. Values

From the program; for indices below SVO the native side has the same values by `complete_below_svo`.

| a | κ | μ | last ν-point | wall |
|---|---|---|---|---|
| 0, 1 | 0, 1 | – | – | 0, 1 |
| ω | ω | – | – | ω+1 |
| ω+1 | ω+2 | – | – | ω+2 |
| ε₀ | ε₀ | ω | ε₀·ω | ε₀·(ω+1) |
| ε₀·2 | ε₀·(ω+2) | – | – | ε₀·(ω·2+1) |
| ε_ω | ε_ω | ω | ε_ω·ω | ε_ω·(ω+1)+1 |
| φ(2,0) | φ(2,0) | ω² | φ(2,0)·ω² | φ(2,0)·(ω²+2) |
| Γ₀ | Γ₀ | Γ₀·ω | Γ₀²·ω | Γ₀²·(ω+1)+Γ₀ |
| BHO = b (not covered by the theorem) | b | ε_(b+1) | ε_(b+1) | ε_(b+1)·(ω+1) |

- The paper gives in its prose values for ε₀, ε_ω, φ(2,0), φ(ω,0), φ(ε₀,0), Γ₀ and the BHO, and examples for localization and for ᾱ. The program agrees with all that I compared.
- Below ε₀ the paper's Proposition 1.1 gives the last point by another formula (for R₁, which agrees with R₂ there). No difference at 20298 indices.
- Hand check at ω: a finite set below ω+1 is copied below ω by sending ω to a large number, because no n < ω has n ≤₁ ω; so ω ≤₁ ω+1. The pair ω ≤₁ ω+1 has no copy below ω, so ω ≤₁ ω+2 fails.
- On the 1911 ordinals: κ is increasing, κ_(x+1) = wall(x)+1, o(ts a) = a.

## 6. `wilken-svo`

- *Hypothesis.* Only `presents (· ≤ 2) false R`; the canonical presentation satisfies it. The range x < SVO lies below A and below 1^∞.
- *Edge cases.* 0, 1 and sums are covered: `assemble` proves κ and the wall for all x from the epsilon numbers. Lists with one or two coordinates before the index go through the older step, lists with three or more through the new one; the cases are complete.
- *k = 1* is allowed (`KP : 0 < k`), and φ(1,0,0,0,0) is an instance in D's file.
- *Section 3 of the note.* The formulas for the exponent of μ and for the wall agree with my program on 3000 random lists: 2236 with at least three coordinates, 1560 with a limit in the last coordinate, 158 where the enumeration is moved by one.
- *With the patch removed:* `svo_unpatched` in `scratch/Idle.lean` states κ and the wall with the unpatched recursion [Lean].

## 7. Checks

`Idle.lean`, `OneCover.lean`: single-file checks against the official build, no `sorry`, only propext, Classical.choice, Quot.sound. They are scratch files, not modules.
Programs: `w21.py` (definitions), `small.py` (values), `reports.py` (section 3), `sweep.py 6`, `formulas.py`, `search.py 6`, `prop11.py`, each with its log.
My first version of the base change in `w21.py` was wrong when a coefficient is not below the base; assertions stopped it at three terms, and all logs are from the corrected version.

## 8. Suggested texts

- ROADMAP-DETAILS, WILKEN-BRIDGE: "the points ν, their number μ" → "the points ν, the index μ of the last of them".
- Same place: "[Lean, no second reader; N:wilken-svo]" → "[Lean; second reader N:audit-wilken, statement and definitions]. Below the Bachmann–Howard ordinal the repaired functions are the printed ones [hand and computation, one step in Lean]".
- ROADMAP, row WILKEN-BRIDGE: "is proved in Lean, no second reader (N:wilken-svo)" → "is proved in Lean (N:wilken-svo; second reader N:audit-wilken)".
