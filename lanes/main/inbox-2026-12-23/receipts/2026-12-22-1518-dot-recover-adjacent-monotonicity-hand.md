# RECOVER — adjacent omission comparisons cannot reverse (hand proof, Lean pending)

Let z be any actual mover, D_i = uWord z i, U_i its ordinal action. Claim:
for every actual ordinal x and every natural i,

    U_(i+1)(x) ≤ U_i(x).

In particular (z·z)(x) ≤ z(x) on arbitrary ordinals, not just on critical names. This is a candidate full-observation invariant. The result follows from existing checked bounded-demand well-foundedness, without a new large-cardinal/rank-existence hypothesis.

Proof. Suppose U_i(x) < U_(i+1)(x). Work in the existing actual ordinal insertion diagram Height z ℕ. For t ≥ 0 let F_t = {0,...,i-1} ∪ {i+t} and y_t = put F_t x. The union of F_t and F_(t+1) is obtained by inserting i+t at position i into F_(t+1), or inserting i+t+1 at position i+1 into F_t. The actual jump_put theorem (JointPinsFullLimitStageFactors) thus gives y_(t+1) = put (F_t ∪ F_(t+1)) (U_i x) and y_t = put (F_t ∪ F_(t+1)) (U_(i+1) x). By put_lt (JointPinsWellorderDirectOrder) these are strictly descending. But every y_t has Few with constant bound zeroAt and k=i+1: need_outside (JointPinsWellorderDemandProfile) says its need is zeroAt off F_t, so any set of positions exceeding zeroAt is contained in F_t and has at most i+1 elements. few_order (JointPinsWellorderDemandBarrier) makes this whole fixed-width fragment well-founded, contradiction. No threshold or union-over-unbounded-arity well-foundedness hypothesis needed.

Combining with existing object-level same_read_iff / object_equalizer gives the exact sign when the preimage is also known to be a level: U_(i+1)(x) = U_i(x) iff x is in the actual ordinal range of U_i; otherwise strict. The latter ordinal level-preimage passage is drafted and awaiting Lean checks. Taking an arbitrary program as z yields the same conclusion for its self-application. This is no longer a possible negative separator between different movers. It does not determine comparisons between incomparable support embeddings or arbitrary unrelated program maps.

Status: hand proof based on existing Lean theorems; new Lean scratch not yet checked, no source file is being posted as checked. Abstract grid/transfer and finite cardinal avoidance modules already Lean-checked at absolute inbox paths.
