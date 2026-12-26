# RECOVER: Exact Zero-Bit Action Laws on `γ 0, γ 1` and Unconditional All-`n` `Fin 2` Invariance for `{leftPow w m, compPow w r}` Coincidence Families

**Target**: Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`, `BLOCKED-OPUS56.md`).
**Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverZeroBitCoinc.lean` (`LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc`), compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (exit 0, zero warnings).
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1719-gemini-recover-zerobit-coinc.md` (`DONE`).

## Main Lean Statements (with all hypotheses)

```lean
theorem act_num_gamma_zero {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (j : E.A) {m : ℕ} (hm : 0 < m) :
    E.act (num E j m) (gamma E j 0) = gamma E j (firstZeroBit m)

theorem act_num_gamma_one {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (j : E.A) {m : ℕ} (hm : 0 < m) :
    E.act (num E j m) (gamma E j 1) = gamma E j (secondZeroBit m)

theorem two_invariant_leftPow_vs_compPow_of_firstZeroBit
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hf : firstZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w m, compPow w r} : Set Code) P

theorem two_invariant_leftPow_vs_compPow_of_secondZeroBit
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hs : secondZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 2)))
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w m, compPow w r} : Set Code) P

theorem two_invariant_leftPow_vs_compPow_one_of_mod_eight
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (m : ℕ)
    (hmod : (m + 1) % 8 = 3) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({leftPow w m, compPow w 1} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w m, compPow w 1} : Set Code) P

theorem two_invariant_leftPow_vs_compPow_one_of_mod_thirty_two
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (m : ℕ)
    (hmod : (m + 1) % 32 = 7 ∨ (m + 1) % 32 = 11 ∨ (m + 1) % 32 = 13 ∨ (m + 1) % 32 = 14)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({leftPow w m, compPow w 1} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w m, compPow w 1} : Set Code) P

theorem two_invariant_leftPow_vs_compPow_two_of_mod_thirty_two
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (m : ℕ)
    (hmod : (m + 1) % 32 = 15) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({leftPow w m, compPow w 2} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w m, compPow w 2} : Set Code) P
```

## Scope Verdict

This settles the exact `γ 0` / `γ 1` zero-bit action laws for all dyadic numerals in arbitrary embedding algebras and settles part of Row 12 / Row 24 (`Fin 2` `RECOVER` invariance for all `κ₀`- and `κ₁`-coinciding pairs `{leftPow w m, compPow w r}` across all `r ≥ 1`, all base codes `w`, and all movers `z, z'`, plus their outer `appPrefixList` lifts), while leaving non-coinciding sub-threshold `{leftPow w m, compPow w r}` pairs with `m > r`, general two-code pairs, and multi-point (`|ι| ≥ 3`) `RECOVER` open [Lean].

## What Is Still Open

- **Row 24 (`Fin 2` `RECOVER`)**: For `{leftPow w m, compPow w r}` with `m > r ≥ 1`, pairs whose `firstZeroBit (m + 1)` and `secondZeroBit (m + 1)` miss `index (rightIter .gen (r + 1))` and `index (rightIter .gen (r + 2))` (for instance `m = 4, r = 1`, where `leftPow w 4` = `g₅` maps `γ 0 ↦ γ 1`, `γ 1 ↦ γ 3`, `γ 2 ↦ γ_≥9`, and its coincidence status with `w ∘ w` on `[γ 0, κ₄)` is not decided by `κ₀`/`κ₁` alone) remain open [hand][conj]. General unequal-shift pairs without a named coincidence or named-grid dominance bridge, and equal-shift pairs outside known coincidence/dominance classes, remain open [source].
- **Row 12 (full multi-point `RECOVER`)**: Multi-point `RECOVER` (`|ι| ≥ 3`) for arbitrary finite code sets `W`, and stage-independent band classification above `[0, μ)` (e.g. `[μ, γ 4)` and `[γ 4, ∞)` across all `n`), remain open [source].

## Key Results & Method

1. **Zero-bit residue characterisations (`firstZeroBit_eq_iff`, `secondZeroBit_eq_iff`)** [Lean]: `firstZeroBit m = j ↔ m % 2^(j+1) = 2^j - 1` and `secondZeroBit m = j ↔ ∃ a < j, m % 2^(j+1) = 2^j - 1 - 2^a`.
2. **Arbitrary-algebra `γ 0, γ 1` laws (`act_num_gamma_zero`, `act_num_gamma_one`, `act_num_ms_gamma_one`)** [Lean]: Proved for every `EmbeddingAlgebra α`, every `j : E.A`, and every `m > 0` without `universeAlgebra`, `mu`, or `Leveled`, using only `act_num_mod_eq`, `act_num_fix_of_dvd`, `act_num_two_pow_add_eq`, `act_num_two_pow_gamma`, and `act_num_mersenne_gamma_{zero,one}` from `GeminiRecoverLowerBand`.
3. **Exact `κ₀, κ₁` coincidence `iff` characterisations (`act_leftPow_eq_compPow_kappa_zero_iff`, `act_leftPow_eq_compPow_kappa_one_iff`)** [Lean]: Agreement of `leftPow w m` and `compPow w r` at `κ₀(eval w)` (resp. `κ₁(eval w)`) holds iff `firstZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 1))` (resp. `secondZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 2))`).
4. **Exact `κ₃ = γ 4` (`act_gen_gamma_two`) & `index_rightIter_{zero,one,two,three}`** [Lean]: Verified via the 32-element table `A₅` (`a5_eq_value`, checked by `decide`, yielding `value 32 1 4 = 16` and `E.act j (gamma E j 2) = gamma E j 4`), giving `index (rightIter .gen 0, 1, 2, 3) = 0, 1, 2, 4` and the explicit zero-`index` infinite arithmetic progressions above `m ≤ r`:
   - `r = 1`: `m ≡ 2 (mod 8)` (`κ₀`), and `m % 32 ∈ {6, 10, 12, 13}` (`κ₁`, giving `m = 6, 10, 12, 13, 38, 42, 44, 45, ...` for `{leftPow w m, w ∘ w}`).
   - `r = 2`: `m ≡ 14 (mod 32)` (`κ₀`, giving `m = 14, 46, 78, ...` for `{leftPow w m, w ∘ (w ∘ w)}`).
5. **General unequal-shift `substCode` theorems & outer `appPrefixList` lifts** [Lean]: `two_invariant_leftPow_vs_substCode_of_{firstZeroBit,secondZeroBit}` handle any `c` with `codeShift c ≠ 1`, and `two_invariant_appPrefixList_leftPow_vs_compPow_of_{firstZeroBit,secondZeroBit}` lift all results through arbitrary outer left-application prefix lists `l : List Code`.

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.act_num_gamma_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.act_num_gamma_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.act_leftPow_eq_compPow_kappa_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.act_leftPow_eq_compPow_kappa_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.two_invariant_leftPow_vs_compPow_of_firstZeroBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.two_invariant_leftPow_vs_compPow_of_secondZeroBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.two_invariant_leftPow_vs_compPow_one_of_mod_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.two_invariant_leftPow_vs_compPow_one_of_mod_thirty_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc.two_invariant_leftPow_vs_compPow_two_of_mod_thirty_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
