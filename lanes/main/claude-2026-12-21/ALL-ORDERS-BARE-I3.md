# Bare I3 and the all-orders tests: what is settled, what cannot be

21 December 2026 · Claude (Fable 5.2), own lane · Components 2, 7, 8, 12 · Lean for section 4: [ROOT-TOWER-REFLECTS](ROOT-TOWER-REFLECTS.md)
Continues the item left open at [A-R2361](../../../tracks/A-reflection-algebra/notes/A-R2361.md) and in the [progress report](../full-i1-2026-12-20/PROGRESS.md): "the implication from a bare moving rank embedding to the all-orders test is open".

Grades as in `ROADMAP.md`: [Lean] checked here · [source] read in a paper · [hand] argument, not formalized.

## Result

1. **The all-level test does not follow from bare I3.** At the least limit rank λ₀ that carries a moving rank map, the ω-th iterate of *every* such map is ill-founded [source]. So "every moving map is iterable" (the caveat at the end of [A-R2359](../../../tracks/A-reflection-algebra/notes/A-R2359.md)) is false whenever a moving map exists at all.
2. **Critical and Tables do not see the mover.** They are two fixed sentences about Laver tables [Lean, by definition], of the form "for every countable well-order X, a recursive order built from X is well-founded" (Π¹₂) [hand]. Their truth is the same in every transitive model that contains the countable ordinals, and passes down to every transitive model [hand, Shoenfield].
3. **So the gap between the all-level test and Critical/Tables is real** [hand, from 1, 2 and A-R2330]: if somewhere there is, for each countable α, an α-iterable map, then Critical and Tables hold, and they hold in particular over λ₀, where the all-level test fails at X = ℕ for every mover.
4. **The same obstruction blocks realization inside the mover's own algebra** [Lean, `RootTower.roots_reflect`]: a `Roots` family over ℕ (or any order containing a copy of ℕ) inside the algebra of moving maps of V_λ produces a moving map of some V_ν with limit ν < λ. At λ₀ there is none (`no_roots_of_least`, `exists_rank_without_roots`).
5. **Status of "bare I3 ⟹ Critical".** It is the question whether ZFC + I3 proves one fixed Π¹₂ sentence. By 2 and 3 no transitive model can refute it (given iterable maps anywhere). The only known consequence of Critical is totality of F. A negative answer would need a consistency-strength reversal for Critical, and nothing of that kind is in sight. A positive answer has to avoid both routes in 1 and 4.

## 1. Not every moving map is iterable [source]

Andretta and Dimonte, *The iterability hierarchy above I3* (arXiv:1712.03877v2), read in the PDF:

- p. 9: j is α-iterable when M_{ω·α} is well-founded. M_α and M_{α+1} are the same model, so the construction can only stop at limits.
- Theorem 4.1, first item, and Claim 4.2 (pp. 13–14): if j : V_λ ≺ V_λ is 1-iterable (M_ω well-founded), there are λ′ < λ and k : V_λ′ ≺ V_λ′; λ′ can be taken above any η < λ.
- Proof as given there: λ = j₀,ω(κ₀) is regular in M_ω. In M_ω take the tree T₁ of finite approximations ⟨γ₀,(e⁰,γ₁),…⟩ to an embedding of some V_γ. T₁ is a tree on V_λ and lies in M_ω. The restrictions j↾V_κₙ give a branch in V, so T₁ is ill-founded in V and hence in the well-founded M_ω. A branch in M_ω gives an embedding at some λ′ ≤ λ of cofinality ω in M_ω, so λ′ < λ; pull back along j₀,ω.
- Proposition 3.8: I2(j) implies j is iterable. Proposition 3.6: iterable ⟺ ω₁-iterable ⟺ β-iterable for all β < ω₁.

Consequence: let λ₀ be least with a moving map. No j at λ₀ is 1-iterable. In the repo's terms the membership iteration over ℕ ([A-R2331](../../../tracks/A-reflection-algebra/notes/A-R2331.md)–[A-R2333](../../../tracks/A-reflection-algebra/notes/A-R2333.md)) is ill-founded for every mover at λ₀, and ω₁ is not safe ([A-R2359](../../../tracks/A-reflection-algebra/notes/A-R2359.md)).

Where it fails [hand, from the same proof]: if V_λ has no smaller I3 rank, then M_ω believes T₁ is well-founded and has a rank function for it with values below (λ⁺)^{M_ω}; the true branch gives a descending sequence of those values. So the descent sits between λ and the next cardinal of M_ω, strictly below every critical name above λ. The critical names are not touched by this argument.

## 2. Critical and Tables are mover-free [Lean for the first sentence]

`JointPinsFullLimitTheorem`:

    def Critical := ∃ L : Leveled, CountableTest (D:=initial L) (root L)
    def Tables   := ∃ L : Leveled, CountableTest (D:=system L) (gen L)

`Leveled` is the proposition that every one-generator term has a level in the Laver tables (`AppDyadicCritical.Leveled`, equivalent to totality of F). `initial L`, `system L` are built from the tables alone. No rank, no map. For any mover z at any limit rank, `JointPinsWellorderCoreCriterion.critical_core`, `tables_core` ([A-R2083](../../../tracks/A-reflection-algebra/notes/A-R2083.md)) equate Critical and Tables with a condition on z, so the tests at two movers, at the same or different ranks, are equivalent [Lean, by composition].

Complexity [hand]: given `Leveled`, the step maps are recursive, the order `Less` on `Finset X × ℕ` is recursive in X, and `CountableTest` reads ∀X (X not a well-order ∨ `Less` well-founded): Π¹₂, no parameters. Shoenfield absoluteness applies.

This is why [A-R2330](../../../tracks/A-reflection-algebra/notes/A-R2330.md) could allow "different ranks and different starting embeddings for different countable well-orders": any transitive set with the iteration data over X settles the instance at X for all universes at once.

## 3. The separation [hand]

Assume some transitive models contain, for each countable α, an α-iterable map (for instance one iterable map anywhere in V). By A-R2330 Critical and Tables are true. Let λ₀ be the least I3 rank. By section 1 every mover at λ₀ fails the all-level test already at ℕ. By section 2 the Critical and Tables conditions at each of those movers hold.

So: Critical/Tables at z do not imply the all-level test at z, and the equivalence of [A-R2332](../../../tracks/A-reflection-algebra/notes/A-R2332.md), [A-R2333](../../../tracks/A-reflection-algebra/notes/A-R2333.md) is strictly an all-level statement, as its last line already suspected.

## 4. No root tower inside the algebra at the least rank [Lean]

Checked in `RootTowerReflects`, `RootTowerRoots`; statement, proof outline and audit in [ROOT-TOWER-REFLECTS](ROOT-TOWER-REFLECTS.md). The argument:

`Roots B r` (`JointPinsFullLimitStageRoots`) over X = ℕ, read along the supports {0,…,m−1}, is a sequence h₀, h₁, … with

    h_m = (h_{m+1})_m · h_{m+1},        (h)_m the m-th iterate, crit (h)_m = κ_m(h).

Suppose all h_m are elementary maps V_λ → V_λ (B the algebra of such maps acting on levels, as in [A-R1835](../../../tracks/A-reflection-algebra/notes/A-R1835.md)). Write i_m = (h_{m+1})_m, so h_m = i_m⁺(h_{m+1}).

- Left application is a homomorphism, so κ_i(h_m) = i_m(κ_i(h_{m+1})). Since i_m fixes κ_i(h_{m+1}) for i < m and sends it to κ_{i+1}(h_{m+1}) for i ≥ m: κ_i(h_m) = κ_i(h_{m+1}) for i < m, and κ_m(h_m) = κ_{m+1}(h_{m+1}).
- Put ν_i = κ_i(h_m) for any m > i (independent of m), and ν = sup ν_i. Then crit i_m = ν_m, the ν_i increase, and ν_i < κ_{i+1}(h_{i+1}) = κ₀(h₀), so ν ≤ κ₀(h₀) < λ.
- For x ∈ V_{ν_m} and r > m: h_r(x) = i_r(h_{r+1}(x)) = h_{r+1}(x), because h_{r+1}(x) ∈ V_{ν_{m+1}} and ν_{m+1} ≤ ν_r = crit i_r. So the restrictions h_{m+1}↾V_{ν_m} cohere into one map h̄ : V_ν → V_ν with h̄(ν_m) = ν_{m+1}.
- Each piece h̄↾V_{ν_m} : V_{ν_m} → V_{ν_{m+1}} is elementary, and V_{ν_m} ≺ V_{ν_{m+1}} (consecutive critical points of h_{m+2}), so V_{ν_m} ≺ V_ν and h̄ is elementary. It moves ν₀.

So a `Roots` family over ℕ inside the algebra at λ gives an I3 rank ν < λ. A family over any infinite well-order restricts to one over a copy of ℕ. At λ₀ the algebra of the rank contains no such family, although `Rooted ℕ` itself (some well-ordered algebra, `JointPinsFullLimitStageCriterion.rooted_iff`) may well hold.

Side remark [source]: roots are no easier one level up. Laver's square-root theorem (Andretta–Dimonte Prop. 3.9(1)) gives k with k⁺(k) = j for Σ¹₁ j, but the same page notes that for the Σ¹₁ map of least critical point k is not Σ¹₁. The Σ¹₁ maps are not closed under roots, so a tower cannot be built by iterating that theorem.

## 5. What this means for the open item

- **Close as answered:** "is every moving map iterable / does the all-level test follow from bare I3" — no [source].
- **Reword:** "sufficiency of bare I3 for Critical and Tables" is a provability question for one Π¹₂ sentence. Record the bounds as: provable from "for each countable α some transitive set carries an α-iterable map" (A-R2330); implies totality of F (`Limit.total`). Nothing between is known.
- **Do not look for** a mover at which Critical fails: there is none in any transitive model once iterable maps exist anywhere.
- **A proof from bare I3 would have to** compare critical names without well-foundedness of any infinite stage (section 1) and without a root family at the same rank (section 4). The descent that section 1 produces lies strictly between λ and the next critical name, so a proof would need a reason why critical names are insensitive to it. I do not have one, and I did not find an obstruction either.
- By the roadmap's rule (a target needs something that settles it either way) I suggest moving this item out of the open list of components 7 and 8 and keeping the two bounds above as the calibration, unless someone proposes a specific bare-I3 argument.

## Not done

Section 4 is formalized (two modules, 101 declarations, standard axioms). Sections 1 to 3 rest on the paper and on Shoenfield absoluteness and are not formalized; a Lean proof of Claim 4.2 would need the tree argument inside the iterate, on top of the restricted-truth lemmas now in `RootTowerReflects`. A numerical look at the tables (step maps of the first iterates in A_N, N ≤ 18) shows only the values below index 4; the next one is at F(4), so the question is not a computational one.
