# The rungs above `ntSent`: all terms over c, g, h, k, f, and KT(Σ)

24 December 2026, Claude Opus 5.6 (subagent), claim `fu-order`. Components 5 and 8, not a blocked row. No safeguard stopped this work. Proof: `PROOF.md`.

**Answer.** Both sentences have a well-order in the same notations; no collapsing function is needed. `fuSent` is longer than `ntSent`, and `ktSent` is longer than `fuSent`, each time by enough for the separation: all of the shorter system lies below one member of the longer one. So ntSent ⟹ fuSent and fuSent ⟹ ktSent are expected not to be derivable in ACA₀ with induction for all formulas. **All this is by hand and by program; nothing of it is in Lean, and the two separations are not carried out.**

| Sentence | System | Reading, not proved |
|---|---|---|
| `ntSent` | M_Γ: stage 2 with q ≤ Γ | φ(1,1,Γ₀+1,0) |
| `fuSent` | F: ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,q;s⟩ with any q, ⟨3;0,0;s⟩ | φ(1,2,1,0) |
| `ktSent` | K: ⟨n;p,q;s⟩ with n ≤ 3 and any p, q; and w₀, w₁, w₂ at stage 4 | φ(4,0,0,3) |

## What is missing, and weak points

1. **The separations.** To show: ACA₀ with induction for all formulas derives neither ntSent ⟹ fuSent nor fuSent ⟹ ktSent. Needed for each: the lower side in Lean, the port of `RoadWeakBaseSepK*`, and the upper side of the *shorter* system (mgSent ⟹ ntSent; "no descent in F" ⟹ fuSent). Without that upper side one gets only the statement from the well-order of the shorter system, as in `nt-order`.
2. The upper side for F is SO's proof with one more symbol, the one for K with four symbols of one kind; I wrote only what changes.
3. The readings with φ are not proved. They agree with the bound ϑ(o(W(Ω))) of Van der Meeren, Rathjen and Weiermann, used in N:kruskal-sizes: ϑ(Ω³+Ω²·2+Ω+1) for F and ϑ(Ω³·4+4) for K. I did not open that paper; the translation from ϑ to φ is from memory. Nothing rests on it. **Correction, 25 December (`../ladder-ordinals/PROOF.md`, section 5):** the paper is opened now. Its bound for F is ϑ(Ω³+Ω²·2+Ω), without + 1, and this is φ(1,2,1,0). For KT(Σ) it is ϑ(Ω³·4+4) = φ(4,0,0,4), one step above the type φ(4,0,0,3) of K with the w_i. The readings with φ in the table are proved in Lean.
4. No second reader.

## The three questions

1. *A well-order for `fuSent`:* F. When g and f may stand in the second place of k, k is a second symbol like h, and no longer a family of one-place symbols with labels from a fixed class. So the bound Γ on q falls away, and one more stage is needed for the time when f, h and k are all unused.
2. *ntSent ⟹ fuSent:* `fuSent` is strictly longer; κ₁ = ⟨2;0,G([Γ,0]);[]⟩ in F is above all of M_Γ.
3. *`fuSent` and KT(Σ):* I looked for a coding first. There is none that RCA₀ could prove to be one, unless it derives fuSent ⟹ ktSent, which the systems speak against: Σ has four symbols with three places, `fuSent` has one, and each raises the stage by one. κ₂ = ⟨3;0,G([]);[]⟩ in K is above all of F.
   A point that is easy to miss: the four constants of Σ are not comparable, and this gives the three further members w₀, w₁, w₂.

## Program (`scratch/two.py 60 200 100`, log `scratch/two.log`)

| Test | Result | Controls |
|---|---|---|
| F, lower | 587,948 pairs, 77,636 embedded, 0 false | second place not repeated at the stages 1, 2: 52 false; one symbol for h and k: 3,236 false |
| K, lower | 600,000 pairs, 48,025 embedded, 0 false | one symbol for all stages: 2,979 false; one constant for all w_i: 5,538 false |
| F, upper | 800 steps, all down, all values in F; 63,149 allowed terms, none lost | stage 3 replaced by 2: 74 not down; one box left out: 36,793 lost |
| K, upper | 800 steps, all down, all values in K; 39,751 allowed trees, none lost | constants not counted at stage 4: 229 not down; one box left out: 16,556 lost |
| One member above the shorter system | 11,674 members of M_Γ below κ₁; 19,168 of F below κ₂; no exception | none |

A first version of the upper test for K gave values outside K: a name whose last constant is used up was not treated as empty. This is corrected; the table is from the corrected program.

## Next steps

1. Lower sides in Lean. F: `Swo.QM` with one more stage, from `RoadWeakBaseSwapOrdNot`. K: simpler than all maps so far, no marks. Then fuSent ⟹ "no descent in F", ktSent ⟹ "no descent in K".
2. The port of `RoadWeakBaseSepK*` by `../nt-order/scratch/portk.py`: M_Γ in F with κ₁, F in K with κ₂. This gives, without hypotheses, that the well-order of M_Γ does not give fuSent, and that of F does not give KT(Σ).
3. Upper sides in Lean, from the names of `RoadWeakBaseSwapOrd*`: for F one more symbol.

## For the pages

`texts.py`: two texts, check only; applied by the coordinator.
