# finite-equivalence: the finite form for terms, for descents of canonical codes, and for tapes

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1701-claude-opus56-finite-equivalence.md` · component 5. No safeguard stopped this work.

**Answer.** With the bound k + i in all three: RCA₀ derives

> `flmArSent` ⟹ `fndSent` ⟺ `ftmSent`.

`fndSent` is the new third statement: for every k there is n such that no sequence of n canonical codes descends in which the code number i has at most k + i rows. No family of bounds is needed. The values do grow faster than linearly, but slowly enough to be slowed down.

## Missing

1. **No converse from terms to tapes** (`ftmSent ⟹ flmArSent`), neither proved nor refuted. The unbounded covering of recognized tapes is equivalent to a larger case of Kruskal's theorem, `ntSent`, and `gfSent` does not give that one over RCA₀ (N:kruskal-sizes, with quoted theorems). That this carries over to the finite forms is only expected.
2. **Only the bound k + i for the terms.** For codes the faster bound 2^(k^(i+1)) follows from k + i (`fnd_fast`). For terms with that faster bound the size of the values is a power of 2 higher than the slowing down allows; not done.
3. No bound for n, and no comparison of the functions k ↦ n.
4. That the values can really be as large as the bound in section 2 is not proved; the lemma is an upper bound.
5. The original papers of Friedman/Simpson (1985) and Smith (1985) were not opened; section 4 quotes them from two papers by Lee.
6. `RoadRootWeakBase.lean` does not import the new modules; I changed no existing file.

## 1. The theorems [Lean]

| Name | Statement |
|---|---|
| `Feq.ftm_fnd_iff_prv` | RCA₀ derives `ftmSent ⟺ fndSent` |
| `Feq.flm_fnd_prv`, `Feq.flm_ftm_prv` | RCA₀ derives `flmArSent ⟹ fndSent` and `flmArSent ⟹ ftmSent` |
| `Feq.fnd_u2_prv` | RCA₀ derives: `fndSent` implies that the usual system with set variables does not derive ⊥ |
| `Feq.tru_fndSent`, `Feq.ar_fnd`, `Feq.ar_all` | what `fndSent` says in a model of RCA₀; no set variable occurs in it, nor in the equivalence and the first two implications |
| `Feq.fndSent_nat` | it is true on ℕ |
| `Feq.ftm_iff_fnd`, `Feq.fnd_of_flm`, `Feq.fnd_fast` | the same in every model of RCA₀; the faster bound for codes |

Modules `RoadWeakBaseFiniteEq{Slow,Rows,Size,Name,Main,Arith,Sen}.lean`. Build: `scratch/build.log`. Axioms: propext, Classical.choice, Quot.sound (`scratch/ax.log`).

`fndSent` needs "U is a canonical code" and "U is below V" without a set variable. These two formulas are in `RoadWeakBaseFiniteEqArith` (`dCodA`, `dcLtA`) and can be used elsewhere.

## 2. The growth

It is not a transcription of `gf_nd_iff_prv`; the sizes had to be bounded in three places [Lean]. sy = symbols of a term, ro = rows of an expression (a canonical code has 3 more), G(n) = 2^(4n²).

- **From rows to symbols:** the term of an expression with n rows has at most G(n) symbols (`sy_le`).
- **From symbols to rows:** an expression whose term has n symbols has at most G(n) rows (`ro_le`).
- **The value of a bad sequence:** a quotient by t multiplies the weight of a name by at most 2^(4·sy t) (`nw_quo`), and the term of the value has at most as many symbols as the weight (`si_V`). So for t₀, …, tᵢ with at most k + j symbols in t_j the value has at most 2^(4(k+i)(i+1)) · const symbols (`vals`).

All of these are below 2^(k'^(i+1)) for a suitable k' (`G_hh`).

**Slowing down** (`slow`). Let f be a size with f(X(a,P,Q)) ≤ f(a) + C(1 + P + Q), where X(a,P,Q) is an expression compared first by a, then by P, then by Q. Then a descent with f ≤ 2^(k^(i+1)) at the place i gives a descent with f ≤ K + t at the place t, and K does not depend on the length. Both sizes have this property (`si_adds`, `ro_adds`).

- `ftmSent ⟹ fndSent`: slowed down once, for symbols; then the map Q (`QQ_refl`).
- `fndSent ⟹ ftmSent`: slowed down twice, first for symbols, then for rows.

## 3. Tapes and terms

A covered pair of recognized tapes excludes a descent between the two (`cov_clash`), so the finite form of covering gives `fndSent` with the same n, without any slowing down. The way to `ftmSent` then goes through section 2. The other direction would have to find a covered pair, not only a pair in the right order; see "Missing", 1.

## 4. What is known

- **[source, read]** G. Lee, *Friedman-Weiermann style independence results beyond Peano arithmetic*, J. Korean Math. Soc. 51 (2014), 383–402, https://koreascience.kr/article/JAKO201408739559990.pdf . SWO(B, ≤, f): "For any k there exists an n such that for any finite sequence β₀, …, βₙ from B satisfying the condition that ‖βᵢ‖ ≤ k + f(i) for any i ≤ n there are indices ℓ, m such that ℓ < m ≤ n and β_ℓ ≤ β_m." SWP is the same for a well-partial-order Q whose maximal order type is the ordinal of T. Theorem 2.1, there ascribed to Friedman and Smith: "In ACA₀, the following are equivalent: (1) SWO(B, ≤, id), (2) SWP(Q, ⪯, id), (3) 1-consistency of T …, and (4) Π⁰₂-soundness of ACA₀ + {WO(β) : β ∈ B}".
- **[source, read]** G. Lee and H.-S. Na, *A note on Kruskal's theorem*, 논리연구 15-3 (2012), 307–321, https://koreascience.kr/article/JAKO201213660554311.pdf . The same as Theorem 3, and as Theorem 10 (Weiermann 2003) a threshold for trees with the bound k + r·log i.
- **[second-hand, from these two]** S. G. Simpson, *Nonprovability of certain combinatorial properties of finite trees*, and R. L. Smith, *The consistency strengths of some finite forms of the Higman and Kruskal theorems*, both in *Harvey Friedman's research on the foundations of mathematics*, North-Holland 1985, 87–117 and 119–136; A. Weiermann, *An application of graphical enumeration to PA*, J. Symbolic Logic 68 (2003), 5–16.

**Not new:** the kind of statement, and that the finite form for a well-partial-order and the one for its ordinal notations are equivalent over ACA₀ (Theorem 2.1 quoted above). I have not checked whether that theorem applies as it stands to our terms and codes; it needs the exact order type.
**Here:** the equivalence for these terms and these codes, with a direct proof in RCA₀ that does not go through the consistency of a system, checked in Lean; and the implication from tapes.

## 5. One sentence for the pages

"RCA₀ derives that the finite form for terms with at most k + i symbols is equivalent to the statement that for every k there is n such that no n canonical codes, the i-th with at most k + i rows, descend; both follow from the finite form for tapes."

Texts: `texts.py` (keys `target`, `short`).
