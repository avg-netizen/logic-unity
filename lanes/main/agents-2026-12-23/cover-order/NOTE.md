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

Official build of the three modules: exit 0; kernel replay (leanchecker) of each: exit 0.

## 2. Point 2, on paper (`PROOF.md`)

**RCA₀ proves: covcSent ⟺ no sequence in M_ℓ descends.** M_ℓ is M with the expressions ⟨2;0,q;s⟩, q ≤ ℓ, in place of ⟨2;0,0;s⟩; ℓ = ⟨0;0,Ω;[]⟩ is the expression that stands for φ(ω,0). As a reading, not used in the proof: the type is φ(1,1,φ(ω,0)+1,0).

The questions of the order:
- **Which order do the labels form?** Not the pairs (exponent, tail) as a product. A factor ω^(ω^b) is a symbol k_b with one place. k_b x goes into k_b' X if b ≤ b' (exponents as binary trees) and either tail and x go in at the root, or both go in at one place inside X. A long tail can therefore be supplied by a sum inside the argument.
- **Their largest order type** is φ(ω,0), the λ of D's sketch, from both sides (PROOF 3 and 5). The tails add nothing: when k_b x is excluded, the arguments left over have no box h with two free places, so their value has a lower stage (PROOF 4, "The point"). The raise g counts as one label above all others. So the type is at λ+1, inside D's interval from λ to λ·ω+1.
- **A theorem with the labels as a parameter:** PROOF 4 uses of the labels only that E is a ranked set in the sense of PROOF 3. I have not stated or tested it for other label sets.

| Test | Result |
|---|---|
| `lowmap.py` (1): exponents for the expressions below ℓ | 56,026 embedded pairs, 0 false; control 729 false |
| `lowmap.py` (2): M_ℓ into canonical sources | 3,595 sources, all canonical; 35,378 embedded pairs, 0 false; control 8,527 false |
| `parse.py`: canonical trees are terms over c, n, g, h, f, k_b | 6,000 trees, no exception |
| `labrank.py`: labels ranked below ℓ | 6,792 steps, all down; 145,698 trees coded, none lost |
| `labdeep.py`: label sets with up to 4 different values among the depths | 903 cuts and 1,600 quotients, all down; members of the cuts as in Lemma 3 (108,360 checked); 421,223 pairs in the order of codes, all ≤ |
| `upper.py`: values of names | 778 steps, all down, all values in M_ℓ; 40,131 allowed terms, none lost (`upper_seeds.log`). Controls: 40 and 51 lost. **27 of the 80 seeds with canonical codes were cut off** at 90 s and are not in these numbers; all 160 others finished |

One attempt failed on the way: with the natural product as the value of a product of label sets, values can rise. PROOF 3 uses φ₀ of the sum.

## 3. Lean for point 2: not begun

I judged it out of reach in the time left (from 19:15 to 21:30), so I did not start. A plan, in the order of use:
1. *Lower side, covcSent ⟹ no descent in M_ℓ.* (a) Binary trees K(P,b) as trees of Σ, the order of PROOF 2, Lemmas 7 and 8. (b) The word of ω^(ω^(ω^(a+1))) and its tree: `pwW` gives the word, `sA` the tree; so far only the words 0 1 and 0 1 2 are worked out (`rd01`, `rd02`). (c) `J` and `Z_both` with κ_a, Lemma 9. (d) The system M_ℓ and Lemma 10, after `RoadWeakBaseSwapOrdNot`.
2. *Upper side.* Names with label boxes: `RoadWeakBaseSwapOrdName` and `…Val`, and before them the ranked sets of PROOF 3, which have no model in Lean yet. This is the longer half.

## 4. Files

- Lean: `RoadWeakBaseCovOrdNot`, `…Map`, `…Sen`; header of `RoadWeakBaseKswSen`.
- `PROOF.md`; `scratch/`: the programs above with logs, `mplus.py` for point 1.
- `texts.py`: four proposed texts for the pages; the default run only checks that each old text occurs exactly once.

