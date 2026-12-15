# I1 gain 2: collapse headers (paper) and the K′ descendant (Lean) — draft

2026-12-15 · Claude subagent. This continues A-R1052 (`drafts/I1-GAIN2-COLLAPSE-draft.md`). The lane began on
the header Â = H + ⟦l⟧. Partway through, the main thread redirected it to the K′ dichotomy (§2). §1 records the
header work as it stood at the redirect. None of §1 is in Lean.

Grades: PROVED = kernel-checked here (standard axioms; no `sorry`, no `native_decide`). PAPER = written argument
only. CONJECTURE = unproved claim.

| File | Lines | Content |
|---|---:|---|
| `lean/LogicUnity/CrossRepo/Gain2KPrimePath.lean` | 214 | `desc_KP`, `desc_KP_child`, `KP_lim`, `KP_ok`, `red_P1` |
| `lean/LogicUnity/CrossRepo/Gain2KPrimeGap.lean` | 132 | `val_P1`, `val_Lx`, `Lx_lt`, `KP_gap`, `KP_out_base`, `genKP_of`, `gen_of_P1`, `KP_redex_val` |

`lake build LogicUnity.CrossRepo.Gain2KPrimePath LogicUnity.CrossRepo.Gain2KPrimeGap` succeeded (9637 jobs).
Every `#print axioms` shows `propext`, `Classical.choice`, `Quot.sound`. Checks ran under `timeout`. No existing
file was edited.

## 1. Header work (PAPER, stopped at the redirect)

**(i) Level-only shielding fails (c)+(b) (PAPER).** Take the header H = sup{β+1} over the arguments β of the
inner units of level ≥ μ (Buchholz's G_μ). Look at the unitLeaf child `unit (unit I l) l` with `l = mark nil nil`.
`mark0` copies the prefix unit into the forest. That copy has level μ and argument Â(l). So H(l') > Â(l) ≥ Â(l'),
which contradicts (b). The unit's own prefix must therefore be shielded by value.

**(ii) Value-threshold reach headers satisfy (c) and (d) (PAPER).** For each unit, let
T_y = max(Ω_λ, η+1). Unit y **reaches** a sub-unit p when every unit on the path from y to p has value ≥ T_y.
Set H_y = sup{β_p+1 : y reaches p}.

* (c): along a unitLeaf chain the prefix grows, so the threshold grows. R_T is antitone in T, so H does not grow.
* (d): Suppose units p₀ → … → p_k form a chain in which each p_{j+1} is reached by p_j. Then any sub-unit q with
  value ≥ T_par is reached by the p_j that has the least threshold. Hence β_q < β_{p_j} < α.
* Consequence: Â(l) ∈ Hull_μ(α, γ) by induction on terms, generalizing over every threshold θ ≤ γ. This yields
  the unitLeaf law for every `CollapseSys`.

This contradicts the A-R1052 draft's paper claim that raw-argument headers fail (d), provided the reach relation
recurses through counted units, as above.

**(iii) No local header satisfies (a)+(b)+(d) (PAPER; in Lean only as arithmetic, not done).** "Local" means
that H depends only on the forest, the environment and the owner form, not on captured lists. Take

* `l = mark nil (node nil U)` with `U = unit nil (req 0 nil nil)`;
* `v = unit nil l` and `t = unit v l`. Note that t is the index-1 unitLeaf child of `unit nil (node l nil)`.

Inside t, reqLeaf in U's forest copies v into it. Every level is 0. Write C = ω^(Ω₁·2), D = ω^Ω₁ and
B = ω^(Ω₁·2+ω^x), where x = ⟦U⟧ ≥ 1. Then:

* Â_v = h + B;
* Â_U = h_U + C;
* (b) and (d) at U give Â_v < Â_U + D;
* (d) at v's forest gives Â_U < Â_v + D;
* since C + D < B and B is additively principal, both cases (h_U ≥ h + B, and h_U < h + B) are contradictory.

So the header must read the captured lists of outer frames.

**(iv) Ledger headers then break (c) (PAPER).** In the same chain, U's argument would have to dominate the
previous iterate. The child's argument then reaches the parent's argument Â_v + D. The cause is the forest's
marker body: B ≥ ω^(Ω·2) > D.

**(v) Level-raising variant (PAPER).** Raise U's level to the symbol index of every outer frame it references.
This escapes (iii) at U, but the same increase reappears at the enclosing unit. CONJECTURE: no
Â = H + ⟦l⟧ design over prefix-parametrized ψ satisfies (a)–(d). The obstruction is outer-frame reqLeaf material
inside self-similar unitLeaf chains.

## 2. The K′ dichotomy (Lean)

**The descendant (PROVED, `desc_KP`).** There is an explicit 42-step `ReflTransGen Step0` path from `blockRoot`
to

`KPRoot = node nil (node nil (unit nil (node Lx nil)))`, where `Lx = mark kf (copy nil P1)` and
`P1 = unit nil (mark nil nil)`.

KPRoot's unit is a **unitLeaf redex over block's forest shape**, with K′ replaced by the K′-descendant P1. P1 is
still in the copy-head list of the top frame (owner form `some 0`), so it is a level-1 unit.

Route:

1. Inside K′, apply in order: copyLeaf₀, copy, reqLeaf, markLeaf₁, mark0, reqLeaf. This gives
   `unit nil (node M nil)` with `M = mark nil nil`.
2. Its unitLeaf₁ child `unit P1 M` reduces in 17 steps to `node P1 nil`. The general reducer is `red_P1`, which
   takes P1 to a leaf in any `some 0` context under block's frame.
3. At the top body: copyLeaf₁ freezes one P1. Then exhaust the active P1, apply copyLeaf₀ and copy. Then
   markLeaf₁ freezes `copy nil P1` under the marker. Exhaust the active copy again, apply markLeaf₀, and finish
   with mark0 at the top frame (material nil).

`desc_KP_child`: every unitLeaf child `rep (unit · Lx) (2^m) nil` is a `Step0`-descendant of block, and
`KP_ok` holds. **Branch (b) is therefore refuted as posed** (PROVED): a unit over a forest containing a level-1
K′-descendant is iterated along `Step0` descendants of `blockRoot`.

**The exact obstruction (PROVED, every `CollapseSys`; `Gain2KPrimeGap`).**

* `val_P1`: ⟦P1⟧ = ψ₁(L_P, 0), with L_P = ω^(Ω₂·2).
* `val_Lx`: the forest value L_x is L_b with ψ₁(L_K, 0) replaced by ψ₁(L_P, 0). `Lx_lt` gives L_x < Ω₂.
* `KP_redex_val`: the redex has value γ = ψ₀(α, 0), where α = L_x + ω^Ω₁.
* `KP_gap`: α < L_P.
* `KP_out_base`: γ < ⟦P1⟧.
* `genKP_of`: `GenForests` implies the instance `GenKP`, namely L_x ∈ Hull₀(α, γ).
* `gen_of_P1`: if ⟦P1⟧ ∈ Hull₀(α, γ), then `GenKP` holds.

So the unitLeaf law at this Step0-descendant of block needs exactly one hull element, ⟦P1⟧. Neither
`hull_base` (blocked by `KP_out_base`) nor `hull_psi` (blocked by `KP_gap`) produces it.

* CONJECTURE (standard Buchholz): in the minimal hull ⟦P1⟧ is not generated, so `GenKP` fails there, and
  `gain_two_le_explicit` cannot be discharged on the Step0 class.
* Not proved: that ⟦P1⟧ is absent from *every* `CollapseSys` hull. The abstract axioms do not exclude a larger
  hull.

**Branch (a)** (rank ≥ nextType (Λ 1) 0) was not attempted in Lean. A-R1042 and A-R1046 conjecture that every
evq value of a Step0 descendant of block lies below nextType (Λ 1) 0. A new lower bound would need a valuation
that credits the iterates of `unit · Lx` with P1's own level, ω^(Ω₂·2) in the collapse reading. CONJECTURE: this
is the first place where Step0 descendants of block iterate over a second collapse level.

## 3. Halting

Halted on the third branch of the redirected lane: the explicit term (`desc_KP`, `desc_KP_child`) plus the exact
obstruction (`KP_gap`, `KP_out_base`, `gen_of_P1`). No unconditional upper bound for gain 2 below ω₁, and no new
lower bound.
