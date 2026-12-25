# Row 15 (`CROSS-ROOT`, `third-one-call`): Closing the `L = 15` Exception (`L ≥ 14` Unconditional)

## Main Theorem Statements [Lean]

File: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallFifteen.lean`
Module: `LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen`

```lean
theorem third_one_call_ge_14 {f : NONote} (h : Att (.low f)) (big : 8 ≤ wN eC f.1)
    {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) :
    6 + wN eC f.1 + 16 ≤ 3 * P.length

theorem treeIn_low_call_six {f : NONote} {P Q : Pat} (t : TreeIn Q) (l10 : 10 ≤ Q.length)
    (v : Valid P) (u : Calc.Unary P Q) (r : HasRankRaw P (ε_ f.repr)) :
    Q.length + 6 ≤ 2 * P.length

theorem treeIn_low_no_high_six {f : NONote} {Q : Pat} (t : TreeIn Q)
    (rQ : HasRankRaw Q (ε_ f.repr)) :
    ∀ q ∈ Q.drop 3, q.1.length = 6 → q.2 = 3 → q.1.headD 0 < 3
```

## Scope Verdict

This **settles the claimed question completely** (`L = 15` one-call exception of `GeminiCrossRootThirdCallExact.third_one_call_ge_14_ne_15`), closing one-call `ThirdOn` for every `L = 6 + wN eC f.1 ≥ 14` with zero exceptions, and **settles part of Row 15 (`third-one-call`)** without claiming full resolution of Row 15 [Lean].

## What Is Still Open

1. **One-call `ThirdOn` for small lengths `L ≤ 13` (`wN eC f.1 ≤ 7`)**: `third_one_call_ge_14` requires `8 ≤ wN eC f.1` (`L ≥ 14`) because `3 * (L + 6) ≥ 2 * (L + 16)` holds iff `L ≥ 14`; at `L ≤ 13`, `Q.length + 6 ≤ 2 * P.length` alone is weaker than `L + 16 ≤ 3 * P.length`, so a separate case check or tighter bound on `P.length` is still needed [hand].
2. **Multi-call `ThirdOn` (`≥ 2` calls in `Calc.Calls P Q`)**: `third_one_call_ge_14` applies only to a single unary call `Calc.Unary P Q`; extending `ThirdOn` to arbitrary multi-call chains `Calc.Calls P Q` remains open [source].
3. **Outside `TreeIn`**: `treeIn_low_no_high_six` and `third_one_call_ge_14` assume `t : TreeIn Q` [Lean].

## `#print axioms` Output [Lean]

Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdCallFifteen.lean` (exit code 0, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder` import):

```text
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.lawful_S_gt_powerLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.pathBlock_no_high_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.assembled_no_high_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.smallG_no_high_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.treeIn_low_no_high_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.treeIn_low_call_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.third_one_call_ge_14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Summary (General Law Behind the Closure)

In `GeminiCrossRootThirdCallExact`, the sole obstruction at `L = 15` (`wN eC f.1 = 9`) was whether a low-epsilon `TreeIn Q` tape could contain a 6-entry row with step `3` and head `≥ 3` (`Shape.Kd.S`), which was the only configuration allowing `Q.length + 5 = 2 * P.length` (`P.length = 10`, failing `15 + 16 = 31 ≤ 30`) [source].

1. **Structural rank lower bound (`lawful_S_gt_powerLimit`)**: Every `Shape.Lawful` tape containing a `Shape.Kd.S` row has rank strictly greater than `powerLimit = ε_(ω^ω)` [Lean]. Specifically, by strong induction on row index `m`, the minimal 7-row `S`-prefix `g_t8 7` reduces via `Raw.M` to `g_m7 7`, whose `E 1` step reduces via `Raw.M` to `stem ++ Compose.zetaRows` of rank `deriv (fun x => ε_ x) 0 > powerLimit` (`Compose.zeta_rank`, `Compose.deriv_beyond`), while `g_k7 7 = BOGainLimit.compact 1` has rank `BOCutSeries.gain 1 > powerLimit`; every `Shape.Kd.S` row in a `Shape.Lawful` tape embeds one of `g_t8 7`, `g_m7 7`, `g_k7 7` or an earlier `S` row [Lean].
2. **Propagation through `pathBlock`, `Assembled`, `smallG`, and `TreeIn` (`treeIn_low_no_high_six`)**: Every `pathBlock` tape has rank `< powerLimit` (`pathBlock_ok`), so it cannot contain a `Shape.Kd.S` row (`pathBlock_no_high_six`) [Lean]. Because `relabel`, `liftAt 4`, `nodeRow`, `stub`, `epsStep`, and `closeAt` all preserve `NoHighSix`, every `Assembled` block and `smallG` tape satisfies `NoHighSix` (`assembled_no_high_six`, `smallG_no_high_six`) [Lean]. For `s : Tr` with `s.desc = some (.low f)`, backwards preservation of `HeadNone` across `cnfAdd`, `cnfMulPow`, `opAmt`, and `Gen.Desc.add` rules out `.put`, `.big`, `.src`, and `finish`, forcing `NoHighSix s.rows`; since any `D : Gen.Desc` with `D.Ok` and `D.rank = ε_ f.repr` must be `.low g` (as `.idx c` has rank `≥ ε_ coreBound > ε_ f.repr`), every low-epsilon `TreeIn Q` satisfies `NoHighSix (Q.drop 3)` [Lean].
3. **Sharp one-call bound (`treeIn_low_call_six`, `third_one_call_ge_14`)**: Combining `treeIn_low_no_high_six` with `GeminiCrossRootThirdCallExact.block_call_six_or_high_six` and `third_one_call_of_no_high_six` yields `Q.length + 6 ≤ 2 * P.length` unconditionally for all low-epsilon `TreeIn Q` with `10 ≤ Q.length`, and `6 + wN eC f.1 + 16 ≤ 3 * P.length` for every `8 ≤ wN eC f.1` (`L ≥ 14`), eliminating the `L = 15` exception [Lean].
