# Row 12 (RECOVER): Stage-9 `[mu z, γ 2)` Rigidity and General Period-Doubling Signature Lift

**Module**: `LogicUnity.CrossRepo.GeminiRecoverMuBandNine` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMuBandNine.lean`)  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-2133-gemini-recover-mu-band-nine.md` (`Status: DONE`)  
**Check command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMuBandNine.lean` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements (All Hypotheses)

```lean
theorem sig_succ_eq_liftSig {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {n : ℕ} {x : Set.Iio o} (hx : x < gamma (universeAlgebra ho) z n)
    (hdead : ∀ a : Letters n, gamma (universeAlgebra ho) z n ≤ output z n a x →
      gamma (universeAlgebra ho) z (n + 1) ≤ output z n a x) :
    sig z (n + 1) x = liftSig n (sig z n x)

theorem sig9_R4 {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (universeAlgebra ho) z 2) :
    sig z 9 x = sigOfRank 9 rk9_R4

theorem r4BandAtlas_nine_eq_singleton {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    R4BandAtlas z 9 = {sigOfRank 9 rk9_R4}

theorem r4BandAtlas_nine_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R4BandAtlas z 9 = R4BandAtlas z' 9

theorem separating_not_mem_r4_nine {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 9 x ∉ Atlas z' 9) :
    ¬ (mu z ≤ x ∧ x < gamma (universeAlgebra ho) z 2)
```

## Scope Verdict

This settles **part of Row 12 (`RECOVER`)**: it proves the general all-`n` period-doubling signature-lift law (`sig_succ_eq_liftSig`, `sig_succ_eq_sigOfRank_liftRank`) and settles mover- and rank-independence of the stage-9 (`n = 9`) orbit atlas on the band `[mu z, γ 2)` (`R4BandAtlas z 9`), while leaving the remaining stage-9 bands `[γ 2, γ 4)` and all higher stages `n ≥ 10` open. [Lean]

## What Is Still Open

1. **Stage `n = 9`, band `[γ 2, γ 4)`**: With `[0, μ)` (`LowerBand`), `[μ, γ 2)` (this module), and `[γ 4, o)` (`FifthBandNine`) settled at stage 9, any stage-9 separating point `x` (`sig z 9 x ∉ Atlas z' 9`) is forced into `[γ 2, γ 4)` (the sub-bands `[γ 2, σ)`, `[σ, γ 3)`, `[γ 3, γ 4)`). [Lean][source]
2. **Stage `n = 10` on `[μ, γ 2)`**: Pure period-doubling from `n = 9` to `n = 10` **breaks** at numeral `255`, because in `A_{11}` one has `255(γ 2) = γ 10` (`255` is the unique `m ∈ {1..511}` with `m(γ 2) = γ 10` in `A_{11}`), so `255` becomes live at `n = 10` on `[μ, γ 2)` (`γ 9 < 255(mu z) < γ 10`). [computation]
3. **Full Row 12 (`RECOVER`)**: Finding a separating stage `n` and point `x` distinguishing different strong movers or limit ranks (or proving full atlas rigidity across all `n` and all bands) remains open. [source]

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.sig_succ_eq_liftSig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.sig_succ_eq_sigOfRank_liftRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.dead_mu_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.sig9_R4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.r4BandAtlas_nine_eq_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.r4BandAtlas_nine_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandNine.separating_not_mem_r4_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture & Double-Checked Values

- **All-`n` Period-Doubling Signature-Lift Law**: Using `act_num_two_pow_add_eq` and `act_num_two_pow_add_ge` from `GeminiRecoverMuBandEight`, for any `x < γ n`, if every stage-`n` dead numeral `a` (`γ n ≤ a(x)`) already satisfies `γ (n + 1) ≤ a(x)`, then `sig z (n + 1) x = liftSig n (sig z n x)` with exact period-`2^n` doubling (`liftRank n rk`). [Lean]
- **Pure-Kernel `A_8` (`1..255`) and `A_9` (`6..512`) Verification**: Binary-tree tables `a8Tbl` and `a9LowTbl` are certified against `RealizeAbstractTables.value` purely in the Lean kernel (`by decide`, zero `native_decide`), extended to `6..512` via `value_half_row` and `value_upper_half`; all key entries (`T9[6][2]=504`, `T9[6][4]=512`, `T9[7][1]=8`, `T9[7][4]=512`, `T9[14][2]=240`, `T9[14][8]=512`, `T9[12][4]=464`, `T9[12][1]=13`, `T9[8][8]=496`, `T9[63][2]=128`, `T9[64*k][64]=64*(k+1)`) were independently verified by Python simulation of `A_8`/`A_9` and by the Lean kernel. [Lean][computation]
- **Stage-9 Dead-Numeral Bounds (`dead_mu_nine_lower`)**: All 136 stage-8 dead numerals `m ∈ {1..256}` satisfy `γ 9 ≤ (num m)(mu z)`: base cases `{5,6,7,9,10,11,13}` via `act_num_mu_gt_of_lt_crit_image`, `m ∈ {17..64}` via `16k + r` composition and `γ 7 = 63(γ 1) < 63(mu z) ≤ 14(mu z)`, and `m ∈ {65..256}` via `h = num z 64` (showing `γ 9 ≤ 64(63(mu z))` and `γ 9 ≤ 128(63(mu z))`), `192(γ 7) ≥ γ 9`, and `A_9(s, r) = s + r` for `s ∈ {64, 128, 192}`, `1 ≤ r ≤ 63`. Applying `sig_succ_eq_sigOfRank_liftRank` yields `sig9_R4` (240 live numerals in 9 strict levels, 272 dead numerals `≥ γ 9`). [Lean]
- **Cross-check on `n = 10` failure**: Independent Python computation of `A_{11}` confirms `255` is the sole `m ∈ {1..511}` hitting `γ 10` at `γ 2`, pinpointing the exact first breakdown of period-doubling on `[μ, γ 2)` at stage 10. [computation]
