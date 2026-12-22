# W1 — Clean-room ordinal-only Wilken 2021 §2.1: hulls, `ϑⁿₘ`, `θ₀ = 1^∞`, first `R₂` bridge

Session date 2026-12-15. Source read: `gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`
§1 (Lemma 1.2–Def 1.5) and §2.1–2.2 (Def 2.1–Lemma 2.42).
The work uses Mathlib `Ordinal.{0}`/`Cardinal` and, in the bridge only, the compiled `Alexander313.Carlson.Core`
(`coreBound`, `coreBound_lt_omega_one`), `RnBeyondCore.coreBound_pos` and
`RnUnmarkedCore313.add_one_lt_coreBound`. No `Partrec`/`Program` file is imported, no legacy
`Alexander313/Wilken/` file is used, and `lakefile.toml` is unchanged.

## Files created (only these)

| file | lines | content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021Hull.lean` | 291 | `Ladder Ω` (the §2.1 hypotheses), the hull `Cⁿₘ(α,β)` (Def 2.1), Lemma 2.2(b,c,d) |
| `lean/LogicUnity/CrossRepo/Wilken2021Theta.lean` | 310 | `ϑⁿₘ` (Def 2.1) by recursion on `α` and descending on `m`; Lemmas 2.3(a,b), 2.7, 2.10(c) for `α<Ωₘ₊₁`, part of 2.10(d), `ϑ(0)=Ωₘ`, `ϑ(1)=Ωₘ·ω` (Lemma 2.4 at α=0) |
| `lean/LogicUnity/CrossRepo/Wilken2021OneInf.lean` | 121 | `Θⁿⱼ(k)`, `θⁿⱼ` (Def 2.12), `oneInf = θ₀ = τ^∞` (Def 2.17, Conv 2.20); `θ₀ < Ω₁`, `Ω₀ < θ₀` |
| `lean/LogicUnity/CrossRepo/Wilken2021R2Bridge.lean` | 114 | ladder for `τ = 1` (`Ω₀=1`, `Ωₖ₊₁=ω_{k+1}`); `ϑ₀(0)=1`, `ϑ₀(1)=ω`; `coreBound` and `1^∞` are both in `(1, ω₁)`; `ω = ϑ₀(1) ≤ coreBound` |
| `lanes/wilken2021/W1-theta-core/REPORT.md` | — | this report |

Build (each run individually, then together; dependencies were only replayed, not rebuilt):
`cd projects/logic-unity/lean && lake build LogicUnity.CrossRepo.Wilken2021{Hull,Theta,OneInf,R2Bridge}` →
`Build completed successfully (3703 jobs).` Grep of the four files for `sorry|admit|native_decide|axiom ` finds nothing.
There are no linter warnings left in the new files.

## Design (clean-room choices)

* **`Ladder Ω`** abstracts Wilken's `Ω₀ = τ < Ω₁ < …`: `0 < Ω₀`, `Ω₀` additively principal (`τ ∈ E₁`),
  each `Ωₘ₊₁` is `card(Ωₘ₊₁).ord` with that cardinal regular and `> ℵ₀`, and `card Ωₘ < card Ωₘ₊₁`.
  Everything in Hull/Theta/OneInf holds for every ladder. `stdLadder` instantiates `τ = 1`.
* **`Hull Ω n m H g α β`** is an inductive predicate with the four clauses of Def 2.1. The higher functions `ϑⁿₖ`
  (`m<k<n`) are passed as `H`, and the function under construction is passed as `g`.
  `Hull.congr` shows the hull only reads `H` above `m` and `g` below `α`. This is what makes the recursion sound.
* **`theta Ω n m`** is built in two steps. `collapseLevel` is `WellFounded.fix` on `α`. `theta` is a recursion on `m`
  with measure `n - m`. `theta_eq_step` proves that Def 2.1's `min{ξ<Ωₘ₊₁ | Cⁿₘ(α,ξ)∩Ωₘ₊₁ ⊆ ξ ∧ α ∈ Cⁿₘ(α,ξ)} ∪ {Ωₘ₊₁}`
  holds verbatim for `theta`, with `C Ω n m := Hull Ω n m (theta Ω n) (theta Ω n m)`.
* **Cardinality without coding.** The hull is covered by `ω` explicit stages built from `Set.range`. Each stage has
  `# < lift card Ωₘ₊₁` (`mk_stage_lt`). `Ordinal.sSup_lt_of_lt_cof` together with regularity bounds every stage below
  `Ωₘ₊₁`, and uncountable cofinality bounds the `ω`-union (`exists_bound`).

## Lean-checked theorems (`[Lean]`), namespace `LogicUnity.CrossRepo.Wilken2021`

Wilken2021Hull:
* `Ladder.lt_succ`, `.strictMono`, `.pos`, `.principal`, `.card_lt_of_lt`, `.cof_eq`, `.one_lt`, `.add_one_lt`,
  `.iSup_nat_lt`: arithmetic of the ladder; countable sups stay below `Ωₘ₊₁`.
* `Hull.mono`: Lemma 2.2(b).
* `Hull.exists_lt_of_isSuccLimit_alpha`, `Hull.exists_lt_of_isSuccLimit_beta`: Lemma 2.2(c).
* `Hull.exists_of_iSup`: continuity in `β` along monotone ℕ-chains.
* `Hull.mk_stage_lt`, `Hull.exists_bound`: Lemma 2.2(d). `#Cⁿₘ(α,β)` is below `card Ωₘ₊₁` stage-wise, and
  `Cⁿₘ(α,β) ∩ Ωₘ₊₁` is bounded below `Ωₘ₊₁` for every `β < Ωₘ₊₁`.
* `Hull.congr`, `Hull.congr_iff`, `Hull.zero_mem`, `Hull.subset_iUnion_stage`, `Hull.mk_step_lt`.

Wilken2021Theta (all for `m < n`, most also with `L : Ladder Ω`):
* `theta_eq_step`: Def 2.1 holds exactly.
* `theta_le`, `Omega_le_theta`, `theta_principal`: Lemma 2.3(b), `ϑⁿₘ(α) ∈ P ∩ [Ωₘ, Ωₘ₊₁]`.
* `lt_theta_iff`: Lemma 2.3(a). If `ϑⁿₘ(α) < Ωₘ₊₁`, then `x < ϑⁿₘ(α) ↔ x ∈ Cⁿₘ(α,ϑⁿₘ(α)) ∧ x < Ωₘ₊₁`.
* `theta_lt_of_mem`: Lemma 2.7(i), generalized. `β₀ < Ωₘ₊₁ → α ∈ Cⁿₘ(α,β₀) → ϑⁿₘ(α) < Ωₘ₊₁`.
* `theta_lt_of_mem_zero`: Lemma 2.7(i) in Wilken's form (`α ∈ Cⁿₘ(0,Ωₘ₊₁)`).
* `theta_lt_of_lt`: every `α < Ωₘ₊₁` is collapsed.
* `theta_not_mem`: Lemma 2.7(ii), `ϑⁿₘ(α) ∉ Cⁿₘ(α, ϑⁿₘ(α))`.
* `lt_theta`: Lemma 2.10(c) for `α < Ωₘ₊₁` (there `α* = α`), `α < ϑⁿₘ(α)`.
* `theta_lt_theta`: `α < γ`, `α ∈ Cⁿₘ(γ,ϑγ)`, both collapsed `⇒ ϑα < ϑγ`. This is one direction of the first
  disjunct of Lemma 2.10(d), stated in hull form.
* `theta_zero`: `ϑⁿₘ(0) = Ωₘ`, the claim made right after Def 2.1.
* `theta_one`: `ϑⁿₘ(1) = Ωₘ · ω`, which is Lemma 2.4 at `α = 0` (`ω̄^{Ωₘ} = ω^{Ωₘ+1}`).
* Also: `collapseStep_congr`, `collapseLevel_eq`, `theta_of_lt`, `theta_le_of_candidate`, `theta_spec`, `self_mem`,
  `Omega_succ_le_theta_high`.

Wilken2021OneInf:
* `bigTheta_of_lt`, `bigTheta_top`: the defining equations of Def 2.12.
* `iterate_collapse`, `bigTheta_collapse`: `Θⁿⱼ(k) < Ωⱼ₊₁`, and `Θⁿⱼ(k) ∈ Cⁿₘ(α,β)` for all `m<j`, `α`, `β`.
* `thetaSup_lt`: `θⁿⱼ < Ωⱼ₊₁`.
* `oneInf_lt`: `θ₀ < Ω₁`.
* `Omega_zero_lt_oneInf`: `Ω₀ < θ₀`.

Wilken2021R2Bridge (`τ = 1`):
* `stdLadder : Ladder stdΩ`, `stdΩ_one : stdΩ 1 = ω₁`.
* `std_theta_zero : theta stdΩ n 0 0 = 1`, `std_theta_one : theta stdΩ n 0 1 = ω` (`0 < n`). These are Wilken's
  examples `ϑ₀(0)=1`, `ϑ₀(1)=ω`, now derived from the hull definition.
* `std_oneInf_lt_omega_one : oneInf stdΩ < ω₁`, `one_lt_std_oneInf : 1 < oneInf stdΩ`.
* `coreBound_lt_std_Omega_one : coreBound < stdΩ 1`.
* `natCast_lt_coreBound`, `std_theta_one_le_coreBound : theta stdΩ n 0 1 ≤ coreBound`.
* **`first_band`** (`0 < n`):
  `stdΩ 0 < coreBound ∧ coreBound < stdΩ 1 ∧ stdΩ 0 < oneInf stdΩ ∧ oneInf stdΩ < stdΩ 1 ∧ theta stdΩ n 0 1 ≤ coreBound`.

## Verbatim `#print axioms` output

```
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:272:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:273:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:274:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:275:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:276:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.card_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:277:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.cof_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:278:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:279:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.add_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:280:0: 'LogicUnity.CrossRepo.Wilken2021.Ladder.iSup_nat_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:281:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:282:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:283:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:284:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.congr_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:285:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.exists_lt_of_isSuccLimit_alpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:286:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.exists_lt_of_isSuccLimit_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:287:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.exists_of_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:288:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.subset_iUnion_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:289:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.mk_step_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:290:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.mk_stage_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Hull.lean:291:0: 'LogicUnity.CrossRepo.Wilken2021.Hull.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:291:0: 'LogicUnity.CrossRepo.Wilken2021.collapseStep_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:292:0: 'LogicUnity.CrossRepo.Wilken2021.collapseLevel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:293:0: 'LogicUnity.CrossRepo.Wilken2021.theta_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:294:0: 'LogicUnity.CrossRepo.Wilken2021.theta_eq_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:295:0: 'LogicUnity.CrossRepo.Wilken2021.theta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:296:0: 'LogicUnity.CrossRepo.Wilken2021.theta_le_of_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:297:0: 'LogicUnity.CrossRepo.Wilken2021.theta_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:298:0: 'LogicUnity.CrossRepo.Wilken2021.lt_theta_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:299:0: 'LogicUnity.CrossRepo.Wilken2021.theta_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:300:0: 'LogicUnity.CrossRepo.Wilken2021.self_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:301:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_le_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:302:0: 'LogicUnity.CrossRepo.Wilken2021.theta_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:303:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:304:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_of_mem_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:305:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:306:0: 'LogicUnity.CrossRepo.Wilken2021.lt_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:307:0: 'LogicUnity.CrossRepo.Wilken2021.theta_lt_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:308:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_succ_le_theta_high' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:309:0: 'LogicUnity.CrossRepo.Wilken2021.theta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021Theta.lean:310:0: 'LogicUnity.CrossRepo.Wilken2021.theta_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:115:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:116:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_top' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:117:0: 'LogicUnity.CrossRepo.Wilken2021.iterate_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:118:0: 'LogicUnity.CrossRepo.Wilken2021.bigTheta_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:119:0: 'LogicUnity.CrossRepo.Wilken2021.thetaSup_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:120:0: 'LogicUnity.CrossRepo.Wilken2021.oneInf_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021OneInf.lean:121:0: 'LogicUnity.CrossRepo.Wilken2021.Omega_zero_lt_oneInf' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:105:0: 'LogicUnity.CrossRepo.Wilken2021.stdLadder' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:106:0: 'LogicUnity.CrossRepo.Wilken2021.stdΩ_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:107:0: 'LogicUnity.CrossRepo.Wilken2021.std_theta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:108:0: 'LogicUnity.CrossRepo.Wilken2021.std_theta_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:109:0: 'LogicUnity.CrossRepo.Wilken2021.std_oneInf_lt_omega_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:110:0: 'LogicUnity.CrossRepo.Wilken2021.one_lt_std_oneInf' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:111:0: 'LogicUnity.CrossRepo.Wilken2021.coreBound_lt_std_Omega_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:112:0: 'LogicUnity.CrossRepo.Wilken2021.natCast_lt_coreBound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:113:0: 'LogicUnity.CrossRepo.Wilken2021.std_theta_one_le_coreBound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LogicUnity/CrossRepo/Wilken2021R2Bridge.lean:114:0: 'LogicUnity.CrossRepo.Wilken2021.first_band' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Grading

* **[Lean]** Everything listed above. Def 2.1, Def 2.12, and Def 2.17/Conv 2.20 (as a definition) are implemented.
  Proved: Lemma 2.2(b,c,d), Lemma 2.3(a,b), Lemma 2.7(i,ii), `ϑⁿₘ(0) = Ωₘ`, Lemma 2.4 at `α = 0`, Lemma 2.10(c) for
  `α < Ωₘ₊₁`, one half of the first disjunct of Lemma 2.10(d), `θⁿⱼ < Ωⱼ₊₁`, `Ω₀ < θ₀ < Ω₁`, and the `τ = 1` band
  bridge `first_band`.
* **[paper]** (read, not formalized):
  * Lemma 2.3(c) (additive normal form closure), Lemma 2.4 for `α > 0`.
  * Def 2.9/Lemma 2.10 (`Pⁿₘ`, `α*`, injectivity and the full comparison criterion), Lemma 2.11 (hulls below `Ωₘ₊₁`
    are ordinals).
  * Theorem 2.13 (`Tⁿₘ ∩ Ωₘ₊₁ = θⁿₘ`), Lemma 2.15/Cor 2.16 (end-extension `ϑⁿₘ = ϑⁿ⁺¹ₘ` below `θⁿₘ₊₁`),
    Theorem 2.18/Cor 2.19.
  * §2.2 localization and fine localization (Def 2.32, Lemma 2.33, Def 2.34–2.42).
  * So `oneInf` matches Wilken's `θ₀` as a definition, but the identity `Tτ ∩ Ω₁ = θ₀` is not Lean-checked.
* **[open]** `coreBound = oneInf stdΩ`. This is Wilken 2021 Theorem 4.2 / Theorem 1.8 at `ι = 1`, i.e. `υ₁ = 1^∞`.
  `first_band` only places both ordinals in `(1, ω₁)` and shows `ω = ϑ₀(1) ≤ coreBound`. It proves no comparison
  between `coreBound` and `oneInf`.

## Discrepancies / remarks

1. **About the brief, not the paper.** The brief names the target `θ 0 (Ω_ω)` / `ψ₀(Ω_ω)`. In Wilken's governing
   definitions, `ϑ₀` is defined only on `θ₁ = sup(T ∩ Ω₂) < Ω₂` (Def 2.17), so `ϑ₀(Ω_ω)` is not a term. `1^∞` is the
   supremum `θ₀ = sup_n ϑ₀(ϑ₁(⋯ϑₙ(0)⋯))` (Thm 2.18, Conv 2.20, Lemma 1.2 examples). Its equality with Buchholz's
   `ψ₀(Ω_ω)` is a literature fact [reading], so `oneInf` is defined as Wilken's supremum. The Lean name is `oneInf`,
   not `wilkenOneInf`, and lives inside the `Wilken2021` namespace.
2. **Lemma 2.7's hypothesis is stronger than needed [Lean].** `ϑⁿₘ(α) < Ωₘ₊₁` already follows from `α ∈ Cⁿₘ(α, β₀)` for
   any `β₀ < Ωₘ₊₁`. In particular every `α < Ωₘ₊₁` collapses (`theta_lt_of_lt`). This is a generalization, not an error.
3. **Text slip [reading].** At line 455 of the text file (§2 preliminaries), the definition of `α | β` is followed by a
   dangling fragment, "i.e. α1 if α > 0 and 0 otherwise.", which repeats the definition of `mc(α)` given at line 446.
   It is editorial and harmless.
4. **Consistency checks.**
   * Lemma 2.3(b)'s closed interval `[Ωₘ, Ωₘ₊₁]` is exactly what Lean gives: the value is `Ωₘ₊₁` when there is no
     collapse (`theta_le`).
   * Lemma 2.4 read as `ϑₘ(1) = ω̄^{Ωₘ} = ω^{Ωₘ+1}` matches `theta_one` (`Ωₘ·ω`) for `τ = 1`, and also for epsilon `τ`
     and cardinal `Ωₘ`.
   * Wilken's examples `ϑ₀(0) = 1` and `ϑ₀(1) = ω` are reproduced (`std_theta_zero`, `std_theta_one`).
   * No discrepancy was found in the definitions formalized.

## Housekeeping

No files were deleted or overwritten outside the list above. No `git add`/`commit` was run. The bridge imports
Gemini's `RnBeyondCore` read-only (for `coreBound_pos`). It touches no `gain 2`/`KPRoot`/`blockRoot`/`O*Gain2*`,
`RnUpperWitness*`, `HardyVeblen*` or `RnNodeFaithful*` file.

## Single next step for W2

Prove the end-extension **Lemma 2.15**: `theta Ω (n+1) m α = theta Ω n m α`, with hull agreement on `θⁿₘ₊₁`, for
`α < thetaSup Ω n (m+1)`. With it, `thetaSup Ω n 0` becomes monotone in `n` and `oneInf` becomes the value
`sup_n ϑ₀(ϑ₁(⋯ϑₙ(0)⋯))` of one direct-limit function `ϑ₀` (Cor 2.19). That is the form in which `υ₁ = 1^∞` enters
Theorem 4.2. Its proof needs the `α*`/`Pⁿₘ` comparison machinery of Def 2.9–Lemma 2.11, so W2 should build that
first, on top of `Hull.congr` and `lt_theta_iff`.
