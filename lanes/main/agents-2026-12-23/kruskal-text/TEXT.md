# Two cases of Kruskal's theorem, two well-orders, and a finite form

24 December 2026 · Claude (Opus 5.6), subagent · For a logician who does not know this project. Draft for the project's user, who decides whether it goes out; it has not been sent to anyone.

## What is missing

1. **No person outside the project has read the proofs or the definitions.** The authors and readers of the results in the table of section 4 are sessions of one language model, Claude (Opus 5.6); some older modules that nine of the proofs use come from other models (section 4). For section 1 a second session compared the unprovability statements with their definitions; for most of section 2 this has not been done yet (table in section 4).
2. The exact strength of the finite statement (F) over RCA₀ is proved only as a scheme, one sentence for each formula θ (section 5), and no second session has read it.
3. That φ(1,0,1,0) is the ordinal ϑ(Ω³+Ω) of the literature is shown by hand only.
4. Several original papers were not opened (list at the end of section 4).

**Grades.** [Lean]: proved in Lean 4. [hand]: proof on paper, by us. [source]: quoted from a paper that one of our agents has opened. [memory]: quoted without opening a source.

**Terms.** T₁ is the set of closed terms over a constant c, a symbol g with one place and a symbol f with three places. T₂ has in addition a symbol h with two places. A term s is *embedded* in t if s is embedded in an argument of t, or if s and t begin with the same symbol and the arguments of s are embedded in those of t place by place; c is embedded in c.

**Systems.** RCA₀ and ACA₀ are the usual systems. Peano arithmetic is written in 0, 1, +, ·, <, with induction for every formula without set variables. "The system derives A" means: there is a derivation of A from finitely many axioms in a calculus of natural deduction for classical logic, which is defined in Lean and proved complete there [Lean]. Lean proves that the derivation exists; no derivation is written out.

## 1. The finite statement

> **(F)** For every k there is n such that among any n terms t₀, …, tₙ₋₁ of T₁, where tᵢ has at most k + i symbols, an earlier one is embedded in a later one.

(F) is a sentence of arithmetic, without set variables [Lean].

- **(F) is true** [Lean]. The proof is by compactness from Kruskal's theorem and gives no bound for n. Π¹₁-CA₀ derives (F) [Lean].
- **Neither Peano arithmetic nor ACA₀ derives (F)** [Lean], and ACA₀ with induction for all formulas does not derive it either [Lean]. For Peano arithmetic and ACA₀ the same is proved for the terms over c and f alone [Lean].
- **Over RCA₀, (F) gives freedom from contradiction.** RCA₀ derives: if (F), then the system with set variables, comprehension for formulas without set quantifiers and induction for all formulas has no derivation of ⊥ [Lean].
- **Over RCA₀, (F) gives truth of simple theorems.** Let θ have bounded quantifiers only and no set variables. RCA₀ derives: if (F), and if ∃x θ has a derivation in PAT, then ∃x θ [Lean]. PAT is a coded sequent calculus for Peano arithmetic; RCA₀ derives that it is consistent if and only if the usual coded Peano arithmetic is [Lean]. This is one theorem for each θ, not one sentence for all θ.

**What was known.** (F) is a special case of a finite form of Kruskal's theorem due to Friedman: Gallier's survey, Theorem 5.1, has it for trees with labels from any finite set and the larger bound k(m+1) for the tree number m [source]. The survey says that the form for all finite trees is not provable in ATR₀ [source]. For notations of the ordinal of a theory T, and for well-partial-orders of the same size, G. Lee (2014), Theorem 2.1, ascribes to Friedman and Smith: over ACA₀ such finite statements are equivalent to the 1-consistency of T [source]. For Peano arithmetic alone fewer symbols are enough: according to A. Freund (arXiv 2109.06258) a finite form for binary trees, by Friedman, is not provable there [source].

**What is added here.** The implications are derived in RCA₀, for these few symbols, by a direct proof, and they and the unprovability are checked by machine. The kind of statement and the reason for its unprovability are not new.

## 2. The infinite form and two systems of notations

> **(K₁)** For every infinite sequence t₀, t₁, … in T₁ there are i < j such that tᵢ is embedded in tⱼ. **(K₂)**: the same for T₂.

**Expressions.** An *expression* is 0, or ⟨n; p, q; s⟩ with a natural number n, the *stage*, expressions p, q, and a *sum* s. A sum is a finite list of pairs (a, e), where a is an expression and e a notation below ε₀ in Cantor normal form. Read (a, e) as a·ω^e, the list as a sum, and ⟨n; p, q; s⟩ as φ(n, p, q, s) with a Veblen function of four places. This reading is only a help; the order is defined without it.

**The order**, by recursion on the size.
- *Pairs:* first compare the expressions, then the exponents. *Sums:* lexicographically; the empty sum is least.
- 0 is the least expression.
- Let u = ⟨n; p, q; s⟩ and v = ⟨n′; p′, q′; s′⟩. Look for the first of the four places where u and v differ (parts that are ≡ count as equal), and call u the one that is smaller there. If there is no such place, u ≡ v.
  - If this is the fourth place, then u < v.
  - Otherwise compare the entries of u to the right of this place with v itself, from left to right. *Entry p:* if p < v, go on; if not, u > v. *Entry q:* if q < v, go on; if q > v, then u > v; if q ≡ v, then u ≡ v for empty s, and u > v otherwise. *Entry s:* the result for u and v is the result for s and the sum with the one pair (v, 0).

For example, for a sorted sum s, ⟨0; p, q; s⟩ < ⟨1; 0, 0; ∅⟩ exactly if p, q and all expressions in s are < ⟨1; 0, 0; ∅⟩. RCA₀ proves that ≤ is transitive and that any two expressions are comparable [Lean; hand: `finite-paper/PROOF.md`, section 8]. Different expressions can be ≡.

A sum is *sorted* if no pair in it is smaller than the next one. In N₁ and N₂ all sums are sorted.

- **N₁**: the expressions in which stages never fall from outside to inside: if ⟨n; p, q; s⟩ occurs in the expression, then everything that occurs in p, q or s is 0 or has a stage ≥ n.
- **N₂**: 0, ⟨0; p, q; s⟩, ⟨1; 0, q; s⟩ and ⟨2; 0, 0; s⟩, with p, q and the expressions in s again from N₂, and all exponents 0. Here stages may fall.

**Theorem.** RCA₀ derives:
1. **(K₁) ⟺ no infinite sequence in N₁ descends** [Lean];
2. **(K₂) ⟺ no infinite sequence in N₂ descends** [Lean]. It is the same if embeddings may exchange the two places of h [Lean].

The meaning of the right side of 1 on ℕ is proved in Lean for an inductive type of expressions and for the order given by the clauses above; the clauses determine the order [Lean].

*Tables.* Some results below speak of finite tables of numbers instead of expressions. Over ℕ, each expression u of N₁ has a table; the tables of u and v are equal exactly if u ≡ v, and the table of u comes before that of v exactly if u < v; every table is that of an expression [Lean]. RCA₀ derives: no infinite sequence of tables descends if and only if no infinite sequence in N₁ does [Lean]. For the tables it derives also that the order is linear; so (K₁) says that they are a well-order [Lean].

**Sizes.** The order type of N₁, with ≡ as equality, is the least ξ with φ(1,0,0,ξ) = ξ [Lean, for the order given by the clauses above], that is φ(1,0,1,0) [Lean] = ϑ(Ω³+Ω) [hand]. This agrees with the upper bound ϑ(Ω³+Ω) for the terms in T₁ that follows from Theorem 6 of Van der Meeren, Rathjen and Weiermann, "Well-partial-orderings and the big Veblen number" [source]. The order type of N₂, with ≡ as equality, is φ(1,1,1,0), the least ξ with φ(1,1,0,ξ) = ξ [Lean, for the expressions coded as numbers, with the order that (K₂) ⟺ "no descent in N₂" uses]. The *maximal order type* of a well-partial-order is the greatest order type of a linear order that extends it. For the terms in T₁ with embedding it is φ(1,0,1,0) as well, so the upper bound just named is reached [Lean; that ϑ(Ω³+Ω) is φ(1,0,1,0): hand]. For the terms in T₂ it is φ(1,1,1,0), also if embeddings may exchange the two places of h [Lean]. No second session has read this.

**Provability.** Neither ACA₀, nor ACA₀ with induction for all formulas, derives that no sequence of tables descends [Lean]. So neither derives that no sequence in N₁ descends, nor (K₁), by the equivalences, nor (K₂), because RCA₀ derives (K₂) ⟹ (K₁) [Lean]. Π¹₁-CA₀ derives both [Lean].

**A finite form for N₁.** RCA₀ derives: (F) holds if and only if for every k there is n such that no n of the tables descend where the table number i has at most k + i rows [Lean].

**The two cases are different: ACA₀ does not derive (K₁) ⟹ (K₂)** [Lean]. No theorem is quoted for this. Let E be the nested Cantor normal forms, that is, sums of powers of ω, over 0, one ε-number ε_u for each u in N₁ (the same one for u ≡ v), and one further ε-number K above them. Let E₀ be the part of E without K. (In Lean the tables stand in place of the expressions of N₁.)
- RCA₀ derives: if (K₂), then E is a well-order; and if E₀ is a well-order, then (K₁) [Lean]. So if ACA₀ derived (K₁) ⟹ (K₂), then ACA₀ + "E₀ is a well-order" would derive "E is a well-order" [Lean].
- Let P be Peano arithmetic with transfinite induction along E₀ for all its formulas. Each sentence without set variables that ACA₀ + "E₀ is a well-order" derives is derivable in P [Lean].
- Let P* be the coded sequent calculus PAT with a rule for transfinite induction along E₀. RCA₀ derives: if E is a well-order, then P* has no derivation of the empty sequent [Lean]. This is Gentzen's reduction, with notations in E: a derivation of the empty sequent would give a descending sequence in E.
- By Gödel's second theorem, with all its conditions proved in Lean for P and P*, P does not derive that P* has no derivation of the empty sequent [Lean]. So ACA₀ + "E₀ is a well-order" does not derive "E is a well-order".

**The same holds for ACA₀ with induction for all formulas** [Lean]. The argument with E does not carry over, since there "E is a well-order" follows from "E₀ is a well-order" [hand]. In its place, let Q be this system with transfinite induction along the tables for all formulas, also those with set variables, and let Q* be the coded sequent calculus with set variables and a rule for this induction.
- Q derives that no sequence of tables descends, so it derives (K₁) [Lean].
- RCA₀ derives: if no sequence in N₂ descends, then Q* has no derivation of the empty sequent [Lean]. The tables go into N₂ below one expression, with the order kept, and the notations of the derivations are taken above it.
- By Gödel's second theorem, with its conditions proved in Lean for Q and Q*, Q does not derive that Q* has no derivation of the empty sequent [Lean]. So Q does not derive (K₂), and ACA₀ with induction for all formulas does not derive (K₁) ⟹ (K₂).

A theorem of J. Walsh, "Reflection ranks via infinitary derivations" (arXiv 2107.03521), Theorem 3.1, gives the same separation, together with Gödel's second theorem for ACA₀ + "E₀ is a well-order" [source; that it applies to an isomorphic copy of E: hand]. The proof in Lean does not use it.

**What was known.** That a case of Kruskal's theorem is equivalent over RCA₀ to a well-order is a known kind of result: for binary trees and ε₀ see Freund, Remark 6.10, where it is ascribed to de Jongh [source]; for trees with labels in a well-partial-order see Buriola and Weiermann, arXiv 2511.11196, Theorem 3.1 [source]. We have not found the two equivalences above, or their separation, stated in this form. The search was short.

## 3. Ideas of the proofs

**From notations to terms** ((K₁) ⟹ no descent in N₁) [Lean; hand: `finite-paper/PROOF.md`, sections 10 and 11]. Each expression u gets a term Qᵢ(u), where i is the stage of the expression around it, at the start 0:

- Qᵢ(0) = g(c), and Qᵢ⟨n; p, q; s⟩ = g…g f(Qₙ(p), Qₙ(q), Sₙ(s)), with n − i symbols g;
- Sₙ(∅) = c; if s begins with (a, e) and r is the rest, Sₙ(s) = f(Qₙ(a), E(e), Sₙ(r));
- E(0) = c; E(ω^e·(k+1) + r) = f(k as a term over c and f, E(e), E(r)).

The law is: *if Qᵢ(u) is embedded in Qⱼ(v) and i ≤ j, then u ≤ v.* A descending sequence would therefore give a sequence of terms without i < j as in (K₁). Two things make the law work. The symbol f stands both for expressions and for pairs in a sum; the two cannot be confused, because g occurs in every Qᵢ(u) and in no E(e). And stages are counted from the stage around; if they were counted from 0, the law would be false. The proof is one induction on v, together with the same statement for sums. When Qᵢ(u) goes into an argument of Qⱼ(v), one needs that the parts of v are not above v. When the arguments are embedded one by one, one needs that the order is monotone in each place.

For N₂ the map is ⟨0; p, q; s⟩ ↦ f(p, q, s), ⟨1; 0, q; s⟩ ↦ h(q, f(z, q, s)) and ⟨2; 0, 0; s⟩ ↦ g(f(z, z, s)), with z = g(c) for 0 and the images of p, q, s in their places [Lean]. The first place of h repeats q; that is why an exchange of the places does no harm.

**From bad sequences to notations** (no descent in N₁ ⟹ (K₁)) [Lean]. Let t₀, t₁, … be *bad*: no earlier term is embedded in a later one. After t₀, …, tₙ only certain terms are still allowed. We describe a set of terms by a finite *name* W: a list of boxes g[p] and f[p, q, r], where each place is *free* or holds another name. A term g(x) is allowed by W if x is allowed by p for some box g[p], and similarly for f; a free place allows what W allows; c is always allowed. All terms have the name {g[free], f[free, free, free]}.

*Step.* If t is allowed by W and t ≠ c, take the first box that allows t and replace it by new boxes, one for each argument of t: in this place the name is replaced by its own step for that argument (if the place is free, by the step of W for it); for the argument c there is no new box. Every term that W allows and in which t is not embedded is still allowed afterwards. *Value.* Each name W after the first one gets an expression V(W) in N₁. It is made from the values of the names inside, box by box; boxes with more free places stand further to the left in ⟨0; p, q; s⟩, and while f[free, free, free] is still there, all stages are raised by one. *Descent.* A step makes the value smaller: a box is replaced by finitely many boxes with smaller values, or by boxes with fewer free places. So a bad sequence gives a descending one. All maps are primitive recursive and all inductions are for Π⁰₁ formulas, so RCA₀ is enough.

For T₂ there are boxes h[p, q] too, and a name can contain f[free, free, free] beside h[free, free]. The values of stages 2, 1, 0 in N₂ are for the three cases that then arise [Lean]. The map is, as far as we can tell, the one behind Theorem 2.2 of Rathjen and Weiermann, which we know only from the paper by Van der Meeren, Rathjen and Weiermann. We do not claim it as new.

**The reduction for arithmetic** ((F) ⟹ consistency) [Lean]. This is Gentzen's argument with sizes. Suppose there is a derivation of a contradiction. Read it as a finite tree of closed sequents and give it a notation below ε₀. If the end sequent is empty, a reduction step gives another such tree with a smaller notation. So one gets a₀ > a₁ > a₂ > …, and for some k the notation aᵢ has at most 2^(k^(i+1)) letters. That is too much for the bound k + i in (F). So the descent is slowed down: aᵢ is replaced by many notations ω²·aᵢ + ω·p + q, in which q and then p are counted down until there is room for aᵢ₊₁. For some K the member number t of the new sequence has at most K + t letters. Written as terms, its members form an infinite bad sequence within the bound of (F), against (F).

For truth of ∃x θ one starts with a derivation of ∃x θ, supposes that it is false, and shows that the reduction always leads to a sequent of false formulas; so it never stops. For the system with set variables the scheme is the same, with larger notations; those below Γ₀ are enough.

*From here to unprovability:* if Peano arithmetic derived (F), it would derive its own consistency, against Gödel's second theorem. For Peano arithmetic, and for the coded system used for ACA₀ with full induction, this theorem with all its conditions is proved in Lean. For ACA₀ one uses in addition that ACA₀ derives no more sentences without set variables than Peano arithmetic does [Lean].

## 4. What is checked, and how to check it

All names are in the Lean namespace `LogicUnity.CrossRepo.WeakBase`, except the last one.

| Statement | Lean name | Second reading of the statement |
|---|---|---|
| (F) is `ftmSent`; its meaning on ℕ; it is true | `Ftm.ftm_std`, `Ftm.ftm_nat` | yes |
| Peano arithmetic and ACA₀ do not derive (F) | `Unprov.finite_unprov` | yes |
| nor does ACA₀ with induction for all formulas | `Gts.Unp.sox_finite` | yes |
| RCA₀: (F) ⟹ consistency with set variables; for the usual Peano arithmetic c and f are enough | `Ftm.ftm_u2_prv`, `Ftm.ftc_pa_prv` | none found in our notes |
| RCA₀: (F) ⟹ (∃x θ derivable ⟹ ∃x θ) | `Sound.ftm_sound` | no |
| PAT and the usual Peano arithmetic | `Unprov.pa_pat_iff_prv` | no |
| RCA₀: (F) ⟺ the finite form for the tables | `Feq.ftm_fnd_iff_prv` | no |
| RCA₀ + (F) has the same theorems as RCA₀ + "what T₀ derives of the form ∃x θ is true", for each θ (section 5) | `Rac.Tib.strength` | no |
| (K₁) is `gfSent`; its meaning on ℕ | `Uni.gf_std` | yes |
| RCA₀: (K₁) ⟺ no descent in N₁ | `Uni.gf_ne_iff_prv` | no |
| The meaning of "no descent in N₁" on ℕ; the clauses of the order | `Std.ne_std`, `Std.cmp_ord`, `Std.ord_unique` | no |
| RCA₀: no descent of tables ⟺ no descent in N₁; (K₁) ⟺ the tables are a well-order | `Uni.nd_ne_iff_prv`, `Uni.gf_cod_iff_prv` | no |
| ACA₀, also with full induction, does not derive "no descent of tables" | `Unprov.eps_unprov`, `Gts.Unp.sox_nd` | yes |
| Π¹₁-CA₀ derives (F), (K₁), (K₂), no descent of tables and none in N₂; ACA₀ none of them | `Unprov.between` | no |
| RCA₀: (K₂) ⟺ no descent in N₂; the same with exchange in h | `Uni.fo_mo_iff_prv`, `Uni.sw_mo_iff_prv` | no |
| ACA₀ does not derive (K₁) ⟹ (K₂) | `SepG.sep` | no |
| nor does ACA₀ with induction for all formulas; Q derives "no descent of tables" and not "no descent in N₂" | `Gts.SepFG.full`, `Gts.SepFG.tco_mo` | no |
| RCA₀: no descent in N₂ ⟹ Q* has no derivation of the empty sequent; Q does not derive this conclusion | `Gts.SepF.con_of_mo`, `Gts.SepFG.tco_con` | no |
| ACA₀ with induction for all formulas does not derive (F) ⟹ the same finite form for the terms of (K₂); RCA₀ derives the converse | `FinSep.finite_sep`, `FinSep.fou_ftm_prv` | no |
| ACA₀ + "E₀ is a well-order" does not derive "E is a well-order" | `SepG.next_not` | no |
| RCA₀: E is a well-order ⟹ P* has no derivation of the empty sequent; P does not derive this conclusion | `Sep.con_of_next`, `SepG.tlx_con` | no |
| The two laws of section 3: notations to terms, for N₁ and N₂ | `WoK.QQ_refl`, `Swo.QM_refl` | no |
| The two lemmas on names: allowed terms, descent | `Wob.quo_mem`, `Wob.V_quo` | no |
| Completeness of the calculus | `Syn.prv_iff` | yes |
| Order type of N₁, with ≡ as equality; N₁ and the tables are isomorphic | `Std.expr_type`, `Std.expr_rank`; `Std.iso` | no |
| Order type of the tables | `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.qi_type` | none found in our notes |
| Order type of N₂, with ≡ as equality; the names φ(1,0,1,0) and φ(1,1,1,0) | `Std.Mt.mo_type`, `Std.Mt.mo_rank`; `Std.Mt.xi_eq`, `Std.Mt.mu_fix` | no |
| Maximal order types of the terms in T₁ and in T₂, for T₂ also with exchange in h; the definition | `MaxTy.gf_max`; `MaxTy.fo_max`, `MaxTy.sw_max`; `MaxTy.MaxType` | no |

**Older parts by other models.** By a trace of the constants that the proofs use, nine theorems of the table rest in part on modules that the project ascribes to other language models: `Ftm.ftm_nat` (truth of (F)), `SepG.sep` (the separation) and `Gts.SepFG.full`, `Gts.SepFG.tco_mo`, `Gts.SepFG.tco_con` (the same with full induction) on the same two such modules, `Unprov.between` on one, `qi_type`, and `Std.expr_type` and `MaxTy.gf_max`, which use it, on at least thirty. The type of N₂ and the maximal order type for T₂ are not in this count; the function φ with several places, which it uses, is defined in such a module (`Lanes.AstraA6.FiniteVeblenCoordinates`). It is the only function with the usual clauses: φ(0,…,0,x) = ω^x, and for a > 0, x ↦ φ(P,a,0,…,0,x) enumerates the common fixed points of y ↦ φ(P,b,y,0,…,0) for b < a [Lean: `Std.Mt.phi_V`, `Std.Mt.phi_unique`; no second session has read this; that these are the clauses of the literature: memory]. Lean checks these proofs like all others.

**By hand:** φ(1,0,1,0) = ϑ(Ω³+Ω); that Walsh's theorem gives the separation too. **Quoted:** everything under "What was known", and Walsh's theorem. No statement in the table depends on a quoted theorem.

**How to check.** The repository is private; one needs a copy of it. Lean 4.32.0-rc1 with mathlib; in the folder `lean`:

1. `lake build LogicUnity.CrossRepo.RoadRootWeakBase LogicUnity.CrossRepo.RoadWeakBaseSepGSep LogicUnity.CrossRepo.RoadWeakBaseSepFGEnd LogicUnity.CrossRepo.RoadWeakBaseExprCodType LogicUnity.CrossRepo.RoadWeakBaseMTypePhi LogicUnity.CrossRepo.RoadWeakBaseTibCAca LogicUnity.CrossRepo.RoadWeakBaseFinSepMain`
2. A file that imports these seven modules, with `#print axioms` for each name of the table. On 24 December this was run against the existing build for all names of the table (for the two of the last module, `FinSep.finite_sep` and `FinSep.fou_ftm_prv`, in a second run): each uses only propext, Classical.choice and Quot.sound, the three usual axioms.
3. Lean does not check that the sentences say what this text says. For that, read the definitions: formulas and axiom systems in `RoadWeakBaseSynDef.lean`, the calculus in `RoadWeakBaseDrvDef.lean`, Peano arithmetic (`PAx`) in `RoadWeakBaseUnprovCons.lean`, (F) in `RoadWeakBaseFiniteTerms.lean`, N₁ and its order in `RoadWeakBaseExprCodStd.lean` (`Ok`, `IsOrd`), N₂ (`Mo`) in `RoadWeakBaseSwapOrdNot.lean`, and the theorems `…_std`, `tru_…`, which restate a sentence in ordinary terms.

One direction of the theorem for N₁, from (K₁) to the well-order, has a complete proof on paper that does not mention Lean: `finite-paper/PROOF.md`. It defines the order as here (its section 2), and also the tables. Its section 18 has instructions for an independent reader. Such a reading has not taken place.

**Sources opened:** Gallier, "What's so special about Kruskal's theorem and the ordinal Γ₀?"; G. Lee, J. Korean Math. Soc. 51 (2014), 383–402; Freund, arXiv 2109.06258; Van der Meeren, Rathjen, Weiermann (as above); Buriola, Weiermann, arXiv 2511.11196; Walsh, arXiv 2107.03521. Opened means: the quoted places were read, not always the whole paper. **Not opened:** Friedman's own texts; Simpson 1985; Smith 1985; Friedman and Simpson 1985; Rathjen and Weiermann; Schmidt; the works that Walsh cites for his proof.

## 5. What is not claimed

- **No priority.** Neither the kind of statement, nor the unprovability, nor the maps are claimed as new.
- **What the exact strength does not say.** Let T₀ be ACA₀ together with, for each table c of section 2, the axiom "no sequence of tables below c descends". For each θ(x, y) with bounded quantifiers take the sentence: for every y, if T₀ derives ∃x θ(x, y) for the numeral of y, then ∃x θ(x, y) is true. RCA₀ with (F) and RCA₀ with all these sentences derive the same theorems [Lean, no second reader: `Rac.Tib.strength`, module `RoadWeakBaseTibCAca`]; the same with induction for all formulas in T₀. This is what one expects from Lee's Theorem 2.1, whose conditions we checked only partly and do not use. It is a scheme, not one sentence. T₀ is a calculus on codes: Lean proves in RCA₀ that it derives what ACA₀ derives [`Gts.Unp.dv_of_prv₀`]; that it derives nothing beyond ACA₀ and the new axioms is read off its rules. The axioms are stated for tables; for N₁ itself this was not written out. T₀ does not derive (F), also with induction for all formulas; here its axioms are taken for the tables c of ℕ [Lean, no second reader: `Exact.ndx_finite`, `Exact.aca_nd_finite`, module `RoadWeakBaseTibCGod`].
- **Not that Π¹₁-CA₀ is needed.** The strongest system below it for which we know that (F) is not derivable is ACA₀ with induction for all formulas and transfinite induction, for all formulas, along each fixed table of section 2 [Lean, no second reader: `Ras.Tib.tdx_finite`, module `RoadWeakBaseTibSAll`, not in the table].
- **No bound** for n in (F), and nothing on how fast n grows with k.
- **Not the fewest symbols, not the smallest bound.** For the terms over c and f alone nothing is said about ACA₀ with induction for all formulas.
- **The unprovability is proved in Lean,** with its usual means, not in RCA₀.
- **The separation is for Q**, so for ACA₀ with induction for all formulas and the systems it contains. Π¹₁-CA₀ derives both cases; nothing is said about systems between Q and it.
- **Only these symbols.** Nothing is said here about Kruskal's theorem for other finite lists of symbols, or for all finite trees.
