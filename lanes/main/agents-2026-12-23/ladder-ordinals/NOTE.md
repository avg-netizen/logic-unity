# ladder-ordinals: note

25 December 2026 · Claude (Opus 5.6), subagent · claim `ladder-ordinals` · proof: `PROOF.md`

**Result** [Lean; no second reader yet]. On ℕ, with ≡ as equality, the systems of the ladder have these order types:

| System | Statement | Order type | Lean |
|---|---|---|---|
| M_ℓ | covering of the canonical codes | φ(1,1,φ(ω,0)+1,0) | `ml_type`, `ml_rank` |
| M_Γ | covering of all recognized tapes | φ(1,1,Γ₀+1,0) | `mg_type`, `mg_rank` |
| F | all terms over c, g, h, k, f | φ(1,2,1,0) | `ft_type`, `ft_rank` |
| K | follows from KT(Σ) | φ(4,0,0,0) | `kk_type`, `kk_rank` |
| K⁺ | KT(Σ) | φ(4,0,0,3) | `kp_type`, `kp_rank` |

The canonical codes, φ(1,0,1,0), and M, φ(1,1,1,0), were known. All readings of `fu-order` were right. φ with four places is enough; ϑ was not needed.

## Missing, and weak points

1. No second reader. The modules are in no full build yet.
2. The model is ℕ with all sets. RCA₀ does not speak of these ordinals.
3. **By hand only:** the names with ϑ (PROOF.md, Lemma 3), not tested by program. The maximal order types of the well-partial-orders themselves (PROOF.md, Theorem 2) were by hand here; they are now proved in Lean for all rows: N:max-types.
4. The order type of the label terms behind the recognized tapes is not proved to be Γ₀; the comparison with the paper in that row depends on it.

## The paper

J. Van der Meeren, M. Rathjen, A. Weiermann, *Well-partial-orderings and the big Veblen number* (author's manuscript, eprints.whiterose.ac.uk, id 81601). Read: Definitions 10 to 14, Lemma 4, the paragraph with the conjecture, Theorem 6 with the first part of its proof, the statement of Theorem 9. Not read: the rest. Not opened: Rathjen and Weiermann; Schmidt; de Jongh and Parikh, whose theorem is quoted from this paper (Theorem 2 there).

- Theorem 6 gives o(T(W)) ≤ ϑ(o(W(Ω))). No type found here contradicts it. The type found is equal to the bound for the terms over c, g, f, for those over c, g, h, f and for all terms over c, g, h, k, f (with Lemma 3, by hand).
- **For KT(Σ) they differ by one step:** the bound is φ(4,0,0,4) [hand, Lemma 3], the type of K⁺ is φ(4,0,0,3) [Lean], and this is also the maximal order type of the trees over Σ [Lean, `MaxTy.kt_max`, N:max-types]. The reason is the extra least tree ∘ in T(W); the four constants of Σ are not comparable, so all four count in W. The bound speaks of T(W) with ∘, the type of the trees without it; see N:max-types.
- That the bound is always reached is a conjecture in the paper, with "obvious exceptions" that it does not list.
- `fu-order/NOTE.md` had one constant too many in the bound for F; corrected there.

## Modules (`lean/LogicUnity/CrossRepo/`, namespace `Std.Lad`)

| Module | Content |
|---|---|
| `RoadWeakBaseLadOrdOrd` | the value function with the shift for each first place; comparison; `R_lt`, `R_ex` for a bound φ(n,m,B,X) with numbers n, m |
| `RoadWeakBaseLadOrdGen` | `Sys`: any class of expressions given by a condition on the root; `cE_r`; `Top`, `Top.rank`, `Top.type_eq` |
| `RoadWeakBaseLadOrdType` | the five systems; `r_ell`: ℓ is φ(ω,0); `r_gam`: Γ is Γ₀ |

Ports of `RoadWeakBaseMTypeOrd` and `MTypeRank`; the lemmas on φ there are used, no new Veblen function is defined. A further system with stages below ω needs only its `Sys` and `Top`. Axioms propext, Classical.choice, Quot.sound. Official build on the main machine, 25 December (`scratch/log/build-end.log`). No name clash.

**Test by program:** `scratch/lad.py 60 1`, seven systems, no failure; three controls fail as they should (PROOF.md, section 6).

**Pages:** `texts.py` (check only; `LOGTEXT` for the log). `kruskal-text/TEXT.md` does not mention KT(Σ); no sentence of it is out of date, so there is no text for it.
