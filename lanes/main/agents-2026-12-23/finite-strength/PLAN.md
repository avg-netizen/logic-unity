# finite-strength: plan [hand, after reading; nothing proved yet]

**Answer to the question in point 2: a parameter in the old proof is enough, no new pass.** `Gtz.step` is already stated for an arbitrary end sequent (`In T X`), and `Fnf.step_wg` for any premise m ≤ (R+2)^D. Only `step_empty` and `seq_wg` use the empty sequent and the premise 0.

**Path.** Let Fa be a set of closed formulas ("false") such that no true literal is in it; for a conjunction or ∀ P in Fa some part `Sub P m` is in Fa, with m at most the largest number in P, or 1; for a disjunction or ∃ P in Fa each part is in Fa. If all formulas of the end sequent are in Fa and the rank bound is 0, then the last rule is no axiom and no cut (`step`), and some premise ch m T again has only formulas in Fa. The notations descend; so no descent, no such derivation.

**The set for ∃x θ, θ bounded.** Truth T(P) by recursion on the rank `rk P` (`rec_call`, `rk_sub`): for ∃ and ∀ only parts m ≤ mc P (largest constant in P) are asked. `Bq`: each ∃ in P is guarded (first part x + Sz = t, t without the bound variables). For such P: T(Sub P m) gives m ≤ mc P. If ∃x θ has no true instance, then Fa = {P : Bq P, not T P} with ∃x θ has the properties.

**Sizes.** m ≤ mc(ev ρ Y) ≤ (R+2)^D, where D is d₀ plus all end sequents of derivations ≤ d₀. `lD (ch m T) ≤ d₀` from `step_wg` with a larger R. Then as `seq_wg`, `pat_of_fin`.

**Then** for each bounded formula θ of `Fml`: T(ev 0 (gc c θ)) iff θ holds (outer induction), with the codes `gc`, `nm` of `RoadWeakBaseUnprovCode`.
