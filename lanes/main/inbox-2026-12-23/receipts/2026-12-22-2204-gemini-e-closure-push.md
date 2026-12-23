# Gemini Push on `CLOSURE on E` (`S_E = C_E`): Unconditional Lower-Pin Theorem & Exact Successor-Parameter Reduction

- **Date:** 2026-12-22 22:04 CST
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2204-gemini-e-closure-push.md`
- **Target:** `CLOSURE on E` (`(iterCore hreg 1).1 = coreLimit hreg` under `OmegaRegular`)
- **Overall Status:** **OPEN** — `S_E = C_E` is neither proved nor refuted. This memo records two unconditional Lean-checked ZFC packages that sharpen the `A-R1613` (`JointPinsLaneTwoSidedPin`), `RoadELeast`, and `A-R2375` (`JointPinsClosureSkipExtend`) obstructions, together with three ruled-out dead ends and the exact residual bottleneck.
- **Lean Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiEClosurePinAndSucc.lean` (`LogicUnity.CrossRepo.GeminiEClosurePinAndSucc`) — compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (`EXIT=0`, zero warnings, zero errors, zero `sorry`, zero `native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).

---

## 1. Lean-Checked Results `[Lean]`

All theorems below are in `/srv/vault/_Inbox/gemini/logic-unity/GeminiEClosurePinAndSucc.lean` and hold unconditionally in ZFC (no `PLAll`, no `Meet`, no `Pin`, no measure):

### Package A: Unconditional Lower-Pin Theorem & Bridges to `A-R1613` / `A-R2375`

1. **`lowerPin_of_not_selfReach`** `[Lean]` (any well-order `Ω`, no `OmegaRegular` needed):
   If `¬ Core p` and `¬ SelfReach p`, then `LowerPin p` (and hence `LowerPinBelow a p` for every `a`).
   *Idea:* Unlike `RoadELeast.pin_of_not_selfReach` (which requires `Meet` and `∀ q < p, Pin q` to obtain parameter-free `Pin p`), parameterized `LowerPin p` needs no `Meet` and no induction: take `a < p` with no `r ∈ (a, p)` reaching `p`, let `c > p` be least with `¬ Reach p c`, pick finite `F ⊂ c` with no `Response 0 p c F`, and form the parameterized diagram `Q : ParamDemand p (k + 1)` of `G = insert p (insert a F)` fixing `G ∩ Iio p`. Any realization lowering `p` maps `a < h p < p` and must send some `x ∈ F` to `≥ p`, forcing `p < x < c`, `Reach p x`, `Reach (h p) (h x)`, and by `Reach.lower`, `Reach (h p) p`, contradiction.
2. **`leastFailParam_lowerPin_of_not_selfReach`** `[Lean]`:
   Under `OmegaRegular Ω` and `S_E < C_E`, if `¬ SelfReach p*` (where `p* = leastFailParam hreg hgap`), then `LowerPin p*`.
3. **`leastFailParam_selfReach_of_upperPin`** `[Lean]`:
   Under `OmegaRegular Ω` and `S_E < C_E`, if `UpperPinBelow S_E p*`, then `SelfReach p*`.
   *Strengthens `A-R1613`:* removes the `LowerPinBelow` / `covBy` / `PinnedBelow` side-conditions from `JointPinsLaneTwoSidedPin.leastFailParam_not_reachLength_of_lowerPin`.
4. **`leastFailParam_selfReach_of_reachLength`** & **`leastFailParam_selfReach_of_rowLength`** `[Lean]`:
   Under `OmegaRegular Ω` and `S_E < C_E`, if `p*` is a reach length of any `e < p*` or a width-1 row length of any `e < d < p*`, then `SelfReach p*` must hold.
5. **`lowerPin_of_protectedBelow`** & **`lowerPin_of_gap_maximal_limit`** `[Lean]`:
   Every non-core protected boundary `ProtectedBelow z₀ d r t δ` satisfies `LowerPin r`. In particular, at the maximal accumulating limit `r_star` of `A-R2375`'s `gap_maximal_protected_limit`, **`LowerPin r_star` holds unconditionally alongside `¬ ActiveLevel (botElem hreg) d r_star`**.
   *Structural significance:* isolates the exact difference between `ActiveLevel` (which restricts its finite test set `A` to `[0, r_star]`) and `LowerPin r_star` (which uses test points in `(r_star, c)` above `r_star`, where `c` is the least non-reach above `r_star`).

### Package B: Exact Successor-Parameter Reduction (`q ⋖ p`)

6. **`not_reach_of_covBy`** `[Lean]`:
   If `q ⋖ p < b`, then `¬ Reach p b`.
7. **`no_succ_left_of_fixed_prev`** `[Lean]`:
   If `q ⋖ p`, `E m u v`, `0 < i ≤ m`, `u (i - 1) = v (i - 1) = q`, and `u i = p`, then `v i = p`.
8. **`no_succ_left_of_pin`** `[Lean]`:
   If `q ⋖ p`, `E m u v`, `i ≤ m`, `u i = p`, and `q` has a pinning witness `V ⊂ v i`, then `v i = p`.
9. **`pin_witness_below_of_fixedParam`** `[Lean]`:
   If `FixedParam a q` and `Pin q` (with `NoMaxOrder Ω`), then `q` has a pinning witness `V' ⊂ a`.
10. **`fixedParam_succ_of_interior_snap`** `[Lean]`:
    For `q ⋖ p < a` with `FixedParam a q`, snapping any response `h` for `E 1 (q, a) (q, b)` at `p` (`h' x := if x = p then p else h x`) **automatically preserves**:
    - strict monotonicity, fixing `< p`, pinning `p`, bound `< a`;
    - every row disjoint from `p`;
    - every row with `v m ≤ p` (fixed pointwise by `h'`, so preserved by `E.congr`);
    - every row with `u 0 = p` (`v 0 = p` by `not_reach_of_covBy`, then lowered from `h p` to `p` by `E_lower_param`).
    Thus proving `FixedParam a q → FixedParam a p` via snapping reduces strictly to preserving rows with `u 0 < p < v m` where `p` appears at an interior coordinate (`u i = p` for some `0 < i ≤ m`, or `v i = p` for some `i < m`).

---

## 2. Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiEClosurePinAndSucc.lean
```
Exit status: `0` (zero warnings, zero errors). Verbatim output:
```text
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.lowerPin_of_not_selfReach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.leastFailParam_lowerPin_of_not_selfReach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.leastFailParam_selfReach_of_upperPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.leastFailParam_selfReach_of_reachLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.leastFailParam_selfReach_of_rowLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.lowerPin_of_protectedBelow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.lowerPin_of_gap_maximal_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.not_reach_of_covBy' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.no_succ_left_of_fixed_prev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.no_succ_left_of_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.pin_witness_below_of_fixedParam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosurePinAndSucc.fixedParam_succ_of_interior_snap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 3. Structural Obstructions & Ruled-Out Dead Ends `[hand]`

1. **Why `I`'s `crossing_drop` (`ImageCoreCrossing*.lean`) does not port to `E`:**
   On `I`, `SubtleOmega.Fact zs l` is invariant under replacing any sub-tuple by a smaller image-preserving shift, so `crossing_drop` can pull a single crossing point down while preserving all higher-level facts. On `E`, `E_lower_param` lowers a fixed parameter **only at index `0`**. At interior indices `0 < i ≤ m`, lowering `h p → p` changes the width-`m` witness constraints for all indices `j < i` simultaneously; there is no known interior-pin lowering law `(L)`.
2. **Dead end: `UpperPinBelow S_E (q + 1)` for successors:**
   Even at `p = 2` (with `q = 1`), `2` is not an upper pin over `{0, 1}` by positive `E`-formulas alone (shifting `[2, ω)` up by `1` while fixing `0, 1` preserves all positive `E`-rows on finite subsets of `ω`). Thus `FixedParam S_E q → FixedParam S_E (q + 1)` cannot be obtained from `fixedParam_of_twoSidedPin`; it genuinely hits the interior-snap obstruction isolated in `fixedParam_succ_of_interior_snap`.
3. **Dead end: proving `ActiveLevel (o) d l` at `l = max {z | Reach r_star z}` in `A-R2375`:**
   Although `lowerPin_of_gap_maximal_limit` gives `LowerPin r_star` using test points in `(r_star, c)` (with `l < c`), trying to turn that into `ActiveLevel (o) d l` fails for two reasons: (i) `PosCopy l' d F f` in `ActiveLevel` only fixes `≤ d`, so it can move points in `F₀ ∩ (d, r_star)` (whereas `LowerPin r_star` fixes all `< r_star`); and (ii) even when `r_star ≤ f(r_star)`, `f(l)` can drop into `[r_star, l)` because `l` is a greatest reach, not a lower pin.

---

## 4. Concrete Next Questions

1. **Interior-pin lowering `(L)` at a successor `q ⋖ p`:** Given `FixedParam S_E q`, `E m u v` with `u 0 < p < v m`, and `h` a response for `E 1 (q, S_E) (q, b)` on `insert q (insert p F)`, can `h` be chosen (by enlarging `F` to a richer finite set `G`) so that `h p = p` directly, or can `E m (h' ∘ u) (h' ∘ v)` be proved when `u i = v i = p` or `u i < v i = p`? Note that `no_succ_left_of_fixed_prev` and `no_succ_left_of_pin` already rule out `u i = p < v i` whenever `u (i-1) = v (i-1) = q` or `q` has a pinning witness `< v i`.
2. **Bridging `LowerPin r_star` to `A-R2375`:** At `r_star` in `gap_maximal_protected_limit`, `ProtectedBelow.fixed` already fixes points in `[d, r_star)` for `Marked` responses, and `LowerPin r_star` pins `r_star` from below using test points in `(r_star, c)`. Can a **marked** version of `LowerPin r_star` (with test set extending into `(r_star, c)`) replace `ActiveLevel (o) d r_star` in `ProtectedBelow.extend_of_activeLevel`?
3. **Counterexample check on `SelfReach p*`:** Under `S_E < C_E`, `leastFailParam_selfReach_of_upperPin` narrows any upper-pinned `p*` to `SelfReach p*`. Is there a model/well-order (or ordinal model with an `OmegaRegular` structure) where `p*` is a `SelfReach` limit (e.g. an admissible/reflecting limit below `C_E`) that fails `FixedParam S_E p*`, or does `SelfReach p*` force a `RelCut1` cut?
