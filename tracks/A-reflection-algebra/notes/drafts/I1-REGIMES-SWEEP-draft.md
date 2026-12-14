# Regimes sweep aimed at Candidate A's five blocks — draft

2026-12-14 · Claude subagent (sweep, paper only). Nothing in this note is proved. Each idea is a
lemma, construction or test **inside Candidate A**. None of them translates existing work into a
new formalism. Source tags: **READ** = text opened this session (local file or web page, with
the place given); **SNIPPET** = abstract or search summary only; **RECALLED** = from memory, not
checked. **CONJECTURE** marks speculation.

## Block 5 / 2 — rank existence without the overlap (highest leverage)

**5a. Termination by a Kruskal-type embedding along the bad spine.**
*Sources.* Laver's proof that positive braids are well-ordered: the Subword Property (β ≤ β′
whenever a word for β is a subword of one for β′) plus Higman's lemma. It is in ZFC, it is
"ineffective" (gives no order type), and it postdates the I3 era. Laver's Conjecture 2.8 (open
for length ≥3) is a cognate well-foundedness question. All of this is in Dehornoy, *Laver's
results and low-dimensional topology*, AML 55 (2016) §2 (READ, ar5iv 1401.3302, Cor. 2.4, 2.6,
Conj. 2.8). Dershowitz-style termination: a relation with no step P →⁺ Q where P embeds in Q
terminates, by Kruskal (RECALLED). Freund–Rathjen–Weiermann, Adv. Math. 400 (2022): over
RCA₀+CAC the uniform Kruskal theorem ⟺ Π¹₁-CA₀ ⟺ the minimal-bad-sequence lemma (SNIPPET).
Friedman's gap-condition Kruskal is unprovable in Π¹₁-CA₀ (Simpson 1985, Thm 5.14) (SNIPPET).
*Application.* `I1-FIRST-BAD-PERMANENT-FRAMES.md` already makes failure a Nash-Williams-shaped
object: one deterministic spine whose frames grow by prefix. A-R993 / the WQO draft refute
*rank monotonicity* under `Covers`. Laver's argument needs only the weaker subword property:
**if P →⁺ Q is a raw call chain, then P does not embed in Q**. A WQO ⊴ with that property
gives rank existence outright, in ZFC, with no reflection facts at all.
*Test.* Use the existing call-graph enumerators (`i1_wqo_coverings.py`). For each candidate ⊴,
search for pairs P →⁺ Q with P ⊴ Q. The candidates: Higman on row words with (step, width)
labels; planar Kruskal on an ownership/copy forest of the tape; Kruskal with gap labels by
step. Run it separately on the spine's last rows, since frames embed trivially by prefix.
*Calibration check.* If r(p_BO)=ψ(Ω_ω), only gap-type embeddings (labels unbounded) can work up
to p_BO. Past p_BO, Carlson's double-Kruskal class is the next candidate: it is independent of
Π¹₁-CA₀ (Carlson, *Analysis of a double Kruskal theorem*, arXiv 1603.01900, abstract READ
locally).

**5b. Upper bound through a notation embedding (the A-R992 template).**
A-R992's `acc_notation_of_acc_calls` transfers accessibility from any call-descending map into a
notation. ZFC proves WO of every standard notation below |ZFC| (RECALLED). So *any* explicit
call-descending map into Buchholz ψ(Ω_ω) notation, and later into Rathjen-style Π_n-reflection
notation, settles block 5 positively for that fragment. Wilken's heuristic is that R_n patterns
suffice for Π_m-reflection (Wilken 2021 intro, READ locally, l.104). *Test:* extend
`forest_ranked_iff` from ONote to a Lean ψ(Ω_n) notation on the BO stages.

**5c. Where the canonical diagram lives (CONJECTURE).** Between countable capped views a
fact is the existence of an elementary embedding, which is absolute (Gitman–Schindler §3,
READ). For computable structures this is Σ¹₁ in general (RECALLED). The diagram up to δ is
then an iterated-Σ¹₁ recursion, so D|δ for recursive δ is plausibly computable from the
δ-th hyperjump. That puts G32/G34 condensation at recursive heights in the Π¹₁-TR/KPi range,
far below ZFC. *Test:* are the game ranks on [0,ρ·ω] finite (the Mostowski–Tarski games have
finitely many rounds)? If they are, D|ρω is arithmetical; follow the complexity wave by wave.

*Assessment for block 5.* There is no lower bound beyond L(1). The LD precedents favour
ZFC-provability: free-LD acyclicity was first proved from I3 and then without it, and the
braid well-order was proved by WQO. An independence from ZFC would need Candidate A's
ordinal to be ≥|ZFC|, and nothing points that way. The large-cardinal route is plausibly a
proof artifact.

## Block 1 — the canonical suitable overlap

**1a. Stratify the canonical diagram by Σ_n-elementarity (CONJECTURE).**
*Sources.* Wilken, *Pure Σ₂-elementarity beyond the core*, APAL 172 (2021) (READ locally):
- Prop. 1.6, the finite-set criteria: <1 from isomorphisms h: X∪Ỹ ≅ X∪Y; <2 adds one-step
  extension of h;
- Lemma 1.7, copies Ỹ⊆α of Y cofinally, fixing X and keeping ≤1-links;
- Thm 1.8, the maximal <2-chain (υ_ι)_{ι∈I} through all ordinals, provable in KP-style
  arithmetic.

*Application.* In G31 §2, Reflect pulls back a *finite existential* statement (Σ₁), and Pointer
reads one row atom. Full first-order elementarity is used only to make the diagram canonical.
The first waves get their gap ρ=ω^ω from Mostowski–Tarski congruence mod ω^k **for all k**.
A diagram whose rows are witnessed by Σ_k-maps has smaller gaps and weaker mask invariance.
There, the moving finite maps come from Lemma 1.7 copies, and long <2-chains exist without
large cardinals.
*Test.* (i) Audit `ImageSys.ofSingleInterp` and the Pointer step for the formula complexity
actually used. The risk is the capped-view relativization, since Carlson's Σ_n has no bounded
quantifiers. (ii) Recompute the first waves with Σ₁/Σ₂ maps and see whether the gap drops
below ω^ω.

**1b. Periodicity, and the first "<2-pair" analogue.** R1 is periodic in multiples of ε₀, and
R2's least <2-pair is ε₀·ω <2 ε₀·(ω+1), one period past the ω-th (Wilken 2021 l.92–95, READ).
The first waves are periodic with period ρ·2 up to ρ·ω (`I1-CANONICAL-FINITE-WAVES.md`).
*Test.* Extend the exact computation to [ρω, ρω·3] and test the translation x↦x (x<ρω),
ρω+η↦ρω·2+η as a five-entry fact a=ρω, e=ρω·2, c=ρω·3. Either it succeeds, or the first
counting sentence that kills it locates the obstruction. G32's x↦x+τ control does not apply,
because periodicity is specific to D. Sanity bound: `rank_lt_top` (A-R989) forces any
certificate of P to lie above rank(P), so a small overlap can certify only small tapes
(e.g. the rank-5 Clean probe).

**1c. Coherence = indiscernibility.** Carlson 2009 §3 (READ locally) builds R2 over EM base
structures generated by indiscernibles; Lemma 3.4(5) says a Σ₁ step α→α+1 forces α to be
indecomposable. Gitman–Schindler Thms 4.15–4.20 (READ, pdf lines 881–960): virtual
rank-into-rank cardinals are virtually n-huge* for all n, sit between ω-iterable and
ω+1-iterable, are limits below κ(ω), occur in L, and include every Silver indiscernible.
*Application.* G38 says a bootstrap needs coherent reflections. An *infinite* canonical
T-clique with coherence is EM-blueprint-like, i.e. sharp-like (CONJECTURE). *Test:* does an
infinite canonical clique yield a well-founded remarkable blueprint for D? If it does, the
clique is the wrong ZFC target, and the finite-orbit translated tail (G32) is the right one.

## Block 2 — core and categoricity

**2a. Categoricity for sound systems, not largest ones.** Carlson, *Categoricity for patterns
of order 2* (2011) (READ locally). Take any B with:
- (a) soundness: B|α ≼ B|β whenever α ≤k β;
- (b) nested partial orders;
- (c) respecting: α ≤_{k−1} β ≤_{k−1} γ ∧ α ≤k γ ⇒ α ≤k β;
- (d) arithmetic part R|λ.

Then core(B) is an initial segment of core(R2). B need not be maximal or even well-ordered.
*Application.* A-R991's "no largest system" is not the obstruction Carlson faced. Lemma target:
call a **sound Sys** one where every fact is witnessed by an elementary pinned map of *that
Sys's own* capped views, plus a respecting axiom, plus finite orbits of every length. Every
sound Sys should then have the same least realizations as the canonical diagram. A-R991's
`denseSys` over ℚ is a non-sound negative control.
*Test.* On [0,ρω], enumerate the sound subsystems and check that the first-wave solver's
least realizations are invariant.

**2b. Is the core an initial segment?** Carlson 2009 Thm 14.14 says the core is the least κ
with κ ≤1 ∞, and §14 says it is generated by fair sequences of generating rules (READ). In the
first waves, least realizations use only ρ·n+k, and ω never occurs, so the pure-order "core"
is **not** an initial segment. This is a measurable symptom of the pure-order obstruction.
*Test.* Close realizations under Cantor-normal-form summands (Carlson's closed substructures)
and compute the analogue of "least κ with κ ≤_∞ ∞" for D.

**2c. Compensation (CONJECTURE).** Pure R2 and arithmetic R1⁺ both have core 1^∞ = |Π¹₁-CA₀|
(Wilken 2018 abstract; 2021 l.308–316, READ). Wilken reports Carlson's conjecture that this
compensation holds at all orders. Qi's r(p_BO)=ψ(Ω_ω) is the same ordinal.
*Test (falsifiable).* Locate L(1) and gain 2 in Wilken's ϑ-notation (Wilken 2007, 2018
isomorphisms). Both must lie below 1^∞.

## Block 3 — comparison beyond L(1)

**3a. Dilators and ptykes.** Freund, *Π¹₁-comprehension as a well-ordering principle*: Π¹₁-CA₀
⟺ every dilator has a well-founded Bachmann–Howard fixed point (abstract READ, arXiv
1809.06759; the base theory was not checked). It comes with a computable notation ϑ(T)
(arXiv 1809.06774, SNIPPET).
*Application.* A-R985's "closed" ordinals (fixed by D_δ for all δ below) and OM look like
fixed points of collapses. If each DeepItems constructor's value map is a dilator (natural in
its ordinal parameters, with finite supports), then comparison reduces to Girard normal forms
(RECALLED) and ϑ(T) supplies the comparator.
*Test.* In Lean, check naturality of `Term.eval` under strictly increasing maps of parameters.
OM quantifies over i<ω^ω^x. If naturality fails exactly there, OM is a ptyx-type operator, and
that is the type to build beyond L(1).

## Block 4 — the Laver F bridge

**4a. A scale mismatch, so Candidate A is probably the wrong vehicle for F.** Dougherty–Jech:
ρ_n(1)→∞ at most inverse-Ackermann fast, so divergence is not PRA-provable, and "nothing" is
known for PA or ZFC. Drápal did three steps of a combinatorial program and abandoned it
(Dehornoy 2016 §1, READ). Meanwhile rank existence exceeds ATR₀ (A-R992). A rank-calibrated
f→F bridge would overshoot by many orders of strength. The bridge must go through
critical-point counting (G36), not through ranks.
**4b. Virtual I3 does not rescue the import.** Virtual j:V_λ→V_λ is consistent with V=L
(GS Thm 4.18, READ), so G36's Scott argument still denies ground application graphs. Record
this as a negative calibration.

## Where Candidate A looks like the wrong vehicle

- F lower bounds (4a).
- Infinite coherent cliques, which are sharp-like (1c).
- Pure-order categoricity. Carlson needs an arithmetic base (d) and respecting (c), and
  Wilken notes that the pure R2 core is irregular even in Carlson's own setting (2021
  l.312–315).

## Ranking

1. 5a, Kruskal/Higman termination.
2. 2a, sound-system categoricity.
3. 1a, Σ_n-stratified diagram.
4. 3a, dilator naturality of `Term.eval`.
5. 1b, the periodicity translation test.
6. 5b, notation embedding.
7. 2c, compensation.
8. 5c, diagram complexity.
9. 2b, core as an initial segment.
10. 1c, coherence as indiscernibility.
11. 4a/4b, the Laver F notes.
