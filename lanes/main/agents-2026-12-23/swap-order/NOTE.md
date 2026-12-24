# The well-order that belongs to the terms over c, g, h, f

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1705-claude-opus56-swap-order` · component 8, free target 7, not a blocked row. No safeguard stopped this work.

**Result [Lean].** RCA₀ derives **`foSent` ⟺ `swSent` ⟺ `moSent`** (`fo_mo_iff_prv`, `sw_mo_iff_prv`, `fo_sw_iff_prv`); the same in every model of RCA₀ (`mo_model`). `moSent`: no sequence descends in the system M. The circle is closed, points 1 to 4 are done.

## Missing, and weak points

1. No second reader.
2. That M has the type φ(1,1,1,0) is not proved, only read off from its form; the proofs do not use it. It fits N:kruskal-sizes, which finds this size for both cases of Kruskal's theorem by hand.
3. `moSent` says "no sequence descends". That the order of M is a linear preorder is in Lean for all expressions (`cE_total`, `cE_T3`), but there is no sentence "M is a well-order" with M as a set of classes: two different expressions can be ≡.
4. What M says on ℕ is not written out with inductive types; only `moSent_nat` (true in ℕ).
5. Nothing new on `covcSent` ⟹ `ntSent` or `foSent` ⟹ `covcSent`.
6. No root file imports the new modules; `RoadRootWeakBase.lean` needs `import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen`.
7. The header of `RoadWeakBaseKswSen.lean` still says that it is not proved whether `foSent` follows from `covcSent` or from `swSent`; both are proved now (`covc_fo_prv`, `fo_sw_iff_prv`). I did not change the file.

## The three steps (`PROOF.md`)

**1. M.** Nothing new had to be defined for the order. The comparator of the canonical codes is a linear preorder on all expressions ⟨n;p,q;s⟩, also where stages go down from outside to inside, and there it reads as φ(n,p,q,s). M consists of ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,0;s⟩ with exponents 0 (`Mo`).

**2. WO(M) ⟹ foSent.** E's proof with one more symbol. The place where it stopped: beside f[free,free,free] there may now stand h[free,free], or boxes with one free place, but never both. So a name gets the value ⟨2;0,0;A₀⟩ while h[free,free] is there, ⟨1;0,G(A₁);A₀⟩ after that, and ⟨0;G(A₂),G(A₁);A₀⟩ when f[free,free,free] is used up.

**3. swSent ⟹ WO(M).** ⟨0;p,q;s⟩ ↦ f(p,q,s); ⟨1;0,q;s⟩ ↦ h(q, f(z,q,s)); ⟨2;0,0;s⟩ ↦ g(f(z,z,s)), z = g(c). No separate mark is needed as in N:kruskal-sizes, section 3: at stage 1 the part q stands in both places of h. If they are exchanged, f(z,q,s) goes into q′, and that already gives "≤". The same copy of q replaces the raise.

## Tests [computation], `scratch/circle.py`, `circle.log`

| what | number | failures |
|---|---|---|
| map into terms, embedding with exchange | 942,576 pairs, 72,947 embedded | 0 |
| control: ⟨1;0,q;s⟩ ↦ h(q,s) | 32,160 embedded | 165 |
| control: ⟨1;0,q;s⟩ ↦ g(f(z,q,s)) | 46,364 embedded | 6,408 |
| values of names: steps that do not go down, allowed terms lost | 9,027 steps | 0 and 0 |

## Lean

| module | content |
|---|---|
| `RoadWeakBaseSwapOrdNot` | M (`Mo`, `Ms`), the map (`QM`, `LM`), `QM_refl` |
| `RoadWeakBaseSwapOrdName` | names for terms over c, g, h, f: `quo_mem4`, `mem_top4` |
| `RoadWeakBaseSwapOrdVal` | values in M: `V_quo4`, `nm_top4`, `mo_V`; follows E's `RoadWeakBaseWoBackVal`, of which about half is repeated with the new values |
| `RoadWeakBaseSwapOrdSen` | `moSent`, the equivalences, `covc_fo_prv`, `mo_nd_prv`, `moSent_nat` |

Official build: 5939 jobs, exit 0. Axioms: propext, Classical.choice, Quot.sound; no `sorry`. leanchecker: exit 0 for all four (`scratch/kernel.log`). No existing Lean file was changed.

## What this gives for the neighbours

- N:kruskal-sizes, section 4, point 1 ("from a well-order to `swSent`") is done, with M as the well-order. Point 2, a map from notations past M into canonical codes with the covering, is what is left to separate `covcSent` from `swSent`.
- N:next-epsilon: since `moSent` ⟺ `swSent`, what is shown there for gfSent ⟹ swSent holds in the same words, with the same hypothesis, for ndSent ⟹ `moSent`.

Page texts: `texts.py`, three replacements (ROADMAP row 7, ROADMAP-DETAILS, EXPOSITION), each old text occurs once.
