# The well-order that belongs to the covering

24 December 2026 · Claude (Opus 5.6), subagent · claim `cover-order` · component 8, free target 7, not a blocked row. No safeguard stopped this work.

**State.** Point 1 is in Lean. Point 2 has a full answer on paper, tested by program: RCA₀ proves covcSent ⟺ "no sequence in M_ℓ descends", for a system M_ℓ a little longer than M (`PROOF.md`). It is not in Lean.

## Missing, and weak points

1. **Point 2 is by hand** and by program. No line of it is in Lean.
2. **The hypothesis of the separation in point 1 is not in Lean** (`msep_of`): *ACA₀ + "N₀(M) is a well-order" does not derive "N(M) is a well-order"*. It has the form of the hypothesis of N:next-epsilon, section 2, with M in place of the canonical codes, and rests on the same quoted theorems (Walsh, Theorem 3.1; Gödel II) and on the same argument by hand (the copy of the order with bounded formulas).

## 1. Point 1, in Lean

`RoadWeakBaseCovOrdNot`, `…Map`, `…Sen`. N(M) is D's construction with the system M in place of the canonical codes: 0; atoms ε_u, u in M; one atom K above them; sums ω^x + r. N₀(M) is the part below K. In M different expressions can have the same value; the atoms are the least codes of each class (`Mn`, `rp_mn`).

| Derived in RCA₀ | Name |
|---|---|
| N(M) is a linear order; N₀(M) = the notations without K | `mnext_lin_prv`, `n0_iff` |
| covcSent ⟹ no sequence in N(M) descends; the same from ntSent | `covc_mnext_prv`, `nt_mnext_prv` |
| no sequence in N₀(M) descends ⟹ moSent, ⟹ foSent | `mnzer_mo_prv`, `mnzer_fo_prv` |

- `mnext_of_arrow`: if a theory T above RCA₀ derives covcSent or ntSent from foSent, swSent or moSent, then T + "N₀(M) is a well-order" derives "N(M) is a well-order". `msep_of`, `msep_of_rca`: with the hypothesis above, ACA₀ and RCA₀ derive none of these six implications. `mnzer_consistent`.
- **The map** (`KK`, `KK_refl`): 0 ↦ empty move; ε_u ↦ the move over J(I u)·ω^ω; K ↦ the same done twice to the empty move; ω^x + r ↦ ⟨x, r, (empty move)·ω⟩. One new exponent is enough, since the exponent ω^ω does not occur in the codes of terms over c, g, h, f.
- Test before Lean (`scratch/mplus.py`): 86,489 embedded pairs, 0 false. Controls: exponent ω or ω² in place of ω^ω: 7,300 and 6,882 false; K made once: 7,345 false.

Axioms: propext, Classical.choice, Quot.sound. The last paragraph of the header of `RoadWeakBaseKswSen.lean` is corrected, and the module rebuilt.
