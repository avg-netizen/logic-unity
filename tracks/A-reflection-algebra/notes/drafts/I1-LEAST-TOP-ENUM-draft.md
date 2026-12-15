# Least-top enumeration for image certificates (moving sweep, lemma L3): draft

2026-12-15. Lemma L3 of `I1-MOVING-SWEEP-draft.md` §3. Lean files are new:
`lean/LogicUnity/CrossRepo/LeastTopEnum.lean` covers (a), (b) and a rank bound;
`lean/LogicUnity/CrossRepo/LeastTopEnumNative.lean` covers the (c) obstruction. Both build
with `lake build`, have no `sorry` or `native_decide`, and use only the axioms
`[propext, Classical.choice, Quot.sound]`. No existing file was edited. Head at writing:
`e10a539`.

Grades: **PROVED** means kernel-checked in the files above. **EXECUTED** means a build or check
was run. **CONJECTURE** means unproved.

## Setting

`S : Sys Ω` over `[WellFoundedLT Ω]` with `ChainImage S`. Every `ImageSys` qualifies through
`ImageSys.chainImage`. Set `Tops S P = {θ(|P|+1) | Cert S P θ}`. The least top is
`lt_S P = min Tops S P`, written as the predicate `LeastTop S P x := IsLeast (Tops S P) x`.
It exists for every certified `P` (`exists_leastTop`) and is unique (`leastTop_unique`).
`Desc Q P` is `TransGen (StepR rawStep) Q P`, i.e. one or more raw calls.

## (a) Raw calls lower the least top: PROVED

- `leastTop_step` (and `leastTop_step_image` for `ImageSys`): take a valid `P` with
  `LeastTop S P x` and a raw call `StepR rawStep Q P`. Then `Q` has a least top `y < x`.
  The proof reuses `cert_call_chain`, which bundles `cert_dropLast`, `cert_copies`, `cert_M`
  and the limit case of `acc_of_chainCert`, applied to a certificate that attains `x`.
- `desc_cert` and `leastTop_desc`: the same holds along any chain of raw calls, and validity
  is kept.

## (b) Every lower rank is reached, so τ_S is strictly increasing: PROVED

- `exists_desc_rank`: if `HasRankRaw P α` and `β < α`, then some `Q` with `Desc Q P` has
  `HasRankRaw Q β`. The proof is by induction on `HasRankRaw`, case by case. In the del and
  trans cases the child keeps rank α. In the succ case β = α is the child itself. In the lim
  case `Ordinal.lt_iSup_iff` picks the E-child with β < f m. This needs no validity and no
  certificate.
- `TauAt S ξ x` is defined as `IsLeast {certificate tops of valid P with rank ξ} x`.
  `tauAt_iff` shows that it equals the sweep's `min {lt_S P | Valid P, rank P = ξ}`.
- `tau_strictMono` (and `_image`): if ξ < η, then τ_S(ξ) < τ_S(η).
- `attained_down`: the ranks at which τ_S is defined form an initial segment.
- Corollary `rank_le_top`: let `ι : Ω → Ordinal` be strictly monotone. Then
  `rank P ≤ ι(θ(|P|+1))` for every certificate of a valid P. Over the ordinals this gives
  `rank_le_leastTop` and `le_tauAt` (ξ ≤ τ_S(ξ)). This is the non-strict ChainImage
  analogue of the Clean-only `CleanRows.rank_lt_top`.

The reading is that τ_S is an order embedding of the attained ranks into the certificate
tops. It plays the role of ξ ↦ lh(κ_ξ), with least tops in place of hard walls.

## (c) Halting: no qualifying instance exists in the repository

The halting condition applies, on both branches.

1. **No `ImageSys` in Lean is known to certify `succPat 1 = p₁`.** PROVED:
   `succPat_root` shows that `([0,1,2,3,4],2)` is a row of every `succPat (n+1)`. Hence
   `cert_succPat_fact`: any certificate in any system makes `[θ0,…,θ4]/2` a *suitable* fact
   (length 2·2+1).
   - `ImageSys.ofNoSuitable` systems certify no `succPat (n+1)`
     (`not_cert_succPat_ofNoSuitable`).
   - The native diagram (`DiagramRecursion.imageSystem` on `Ordinal.{0}`):
     `native_cert_succPat_suitable` shows that a certificate is a native suitable fact.
     Through `suitable_five_core` and `all_clean_forests_of_suitable` (existing; the
     composition was not re-run here) that fact is a genuine suitable overlap. Whether one
     exists in ZFC is the open G35 question (`I1-PROGRAMME.md` §5).
   - The Σ₁⁺ diagram D⁺ (`SigmaPlusDiagram.imageSystem`) has the same requirement through
     `cert_succPat_fact`, and the existence of a D⁺ suitable fact is also not established.
     I found no existence theorem in `SigmaPlus*.lean`.
   - The other certificate instances are not `ImageSys`. `CleanTwoLeafZFC` and its
     countable version are step-one `CleanRows.Sys` that certify only `twoLeaf`. Whether a
     step-one `CleanRows.Cert` could carry `succPat` was not checked, because `CleanRows`
     certificates need not reflect every row. The remaining native certificates
     (`cert_of_finite_orbit`, `TwoStrideOrbit.cert`, `windowCaller_cert`,
     `cert_of_tailMap`) are conditional on orbit or strip maps that are not constructed.
2. **The tops leave the classified fragment even if certificates exist.** PROVED:
   `native_cert_succPat_above_triple`. There is a least native moving roof c₀ with
   `TripleLimitSource.triple` (3C) < c₀, taken from `first_countable_moving_roof`. Every
   native certificate of every `succPat (n+1)` has θ 4 ≥ c₀ and top ≥ c₀. So every τ(n)
   with n ≥ 1 lies above the least moving roof, which is beyond the exactly classified
   native strip.

So (c) is **not decided**. Deciding it on the native instance would first require a native
suitable overlap, which is G35.

## What this does and does not give

- It does give a general law: for every ImageSys over a well-order, Candidate A rank embeds
  strictly increasingly into least certificate tops, and it is bounded by them over the
  ordinals.
- It does not give continuity at ω (CONJECTURE either way). It gives no value of τ_S, and
  it does not identify τ_S with the κ-index enumeration. The G31 virtual ImageSys transfer
  of (a) and (b) stays on paper. The Lean results apply to any ImageSys, so they apply to
  that one too once it is formalized as an `ImageSys`.
- A cheaper test of (c) would need an ImageSys with suitable facts that is built in ZFC,
  not taken from the native diagram. None exists in the repo. `ReflectionConverse` records
  why: the rank has to be put into the order type, and naive floors and translations fail.

## Checks run (EXECUTED)

- `timeout 600 lake env lean` on both files: no errors. The axioms are as stated.
- `lake build LogicUnity.CrossRepo.LeastTopEnum LogicUnity.CrossRepo.LeastTopEnumNative`:
  success, 3748 jobs.
- `command grep` found no `sorry`, `admit` or `native_decide` in either file.
