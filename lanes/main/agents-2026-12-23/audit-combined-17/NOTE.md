# audit-combined-17: second reading of `restriction-fixed`

24 December 2026 · Claude (Opus 5.6), subagent. Read: `lean/LogicUnity/CrossRepo/RoadWeakBaseRef{Pad,Low,One,Fix,Dep,Sen}.lean` (commits 0fa5e12, b88ffcd) and `../restriction-fixed/NOTE.md`. Author and reader are sessions of the same language model.

**Result: no error in a statement, a definition or the paper proof. One hypothesis is superfluous: `srv_ini` holds without `H`** (`scratch/Ini.lean`, `srv_ini'`, no `sorry`, axioms propext, Classical.choice, Quot.sound).

## Points to correct in the note and in the module head (none in Lean)

1. `restriction-fixed/NOTE.md`, "Can one list serve …", says: "One hypothesis has to be added in a model: over X every pattern has a least copy. … Without it T might contain a type without a least tuple over X that has one over the initial segment." This cannot happen, in any model of RCA₀; see below. The head of `RoadWeakBaseRefDep` gives the hypothesis without saying that it is needed; it only should point to the stronger form.
2. No other correction.

## `srv_ini` without the hypothesis

*Claim (`lea_ini`).* Let X′ be an initial segment of X that contains the exponents of β. If ρ is the least tuple of the type t over X′, it is the least tuple of the type t over X.

*Proof.* Let s be a tuple of the type t over X. Take the closed set of ρ and that of s; they are copies of each other. Replace each exponent of ρ by the smaller one of itself and the exponent at the same place of s. The result r is over X′, because X′ is an initial segment. It has the type t:
- The order of the exponents is kept: from u < u′ and v < v′ follows min(u,v) < min(u′,v′), and from u = u′ follows v = v′.
- "Is below β" is kept: the minimum is not above ρ, place by place.
- "Is β + z" is kept. If a point is not below β, let h be the place where it first differs from β. The copy has the same h, because z is in the closed set and has the same number of terms in both. At the places before h both have the exponent of β, so the minimum has it, too. At the place h, β ends or both exponents are larger, so the minimum is larger. From the place h on, the minimum is that of the two parts z.

So ρ ≤ r, since ρ is least over X′, and r ≤ s at each place. ∎ (`cop_min`: the minimum of a closed tuple and a copy of it is a copy, for every linear order.)

With this, a type in T that has a least tuple over X′ has the same one over X, and `srv_ini` follows as before. BΣ⁰₂ and "each pattern has a least copy" are not used. `cop_min` could also serve elsewhere: two copies always have a common lower bound that is a copy.

I have not installed this as a module; C may take it over (new file, about 200 lines).

## What was read

| Name | Finding |
|---|---|
| `RebM`, `RebF`, `Srv` | As described. `RebM 𝔐 m` is `RebB` for one m (`rebB_iff`); `RebF` adds `len B ≤ n`; `RebAt` is "for every Θ there is T with `Srv`", by `Iff.rfl`. T comes after the order, β and Θ. m and n are any elements of the model in the definitions. |
| `rebM_iff` | For each m > 1 of the model, standard or not. |
| `rebM_one` | Exactly m = 1. |
| `rebF_iff` | m ≠ 0 and n standard. n = 0 is allowed; then β = 0 only. |
| `rfX`, `rtX` | Read variable by variable; the bound of the numbers a < len T is taken outside its quantifier, as it must be. "1 < m" in `rtX` is "some x < m is 1"; "at most n terms" in `rfSentF` is "len β is some x < n + 1". The meanings `tru_rf`, `tru_rfF`, `tru_rt` are proved in every model of RCA₀, so an error in a formula would show there. |
| `rf_one_prv`, `rf_prv`, `rt_prv`, `rf_reb_prv`, `rfF_prv` | As described; existence of derivations by completeness. |
| `typB_sub` | For any suborder that contains the exponents of β. |
| `no_common` | As described: the two orders have the same relation, and both contain β = ω². {2} is not an initial segment of ω, so it does not conflict with `srv_ini`. In every model. |
| `woq_of_two`, `bnd_of_two`, `woo_of_reb` | The arguments of the note are the ones in Lean. |

**Paper proof for m = 1.** Read in full; it is right and matches `least_pt` case by case. Checked by hand: at most one h with A(x,a,h), and one iff the part is not below β; P = {0} in case 1 and for v > B₀; μ ≤ c; the three statements on A(x,a,·) for a < d, a = d, a > d, also for a > c; the points without an h lie below the others; a longer agreement gives a smaller point; the last leaf keeps A(x,d,h), because the place d + h is fixed. The gap that the note reports in the older sketch is a real one, and it is closed.

## Checks

`scratch/Ctl.lean` (exit 0): the 27 theorems of the note, each with propext, Classical.choice, Quot.sound only; the definitions printed, and unfolded by `Iff.rfl`. Not repeated: official build and kernel replay (in `../restriction-fixed`). The Lean proofs were read for their course, not line by line.

## Texts

`lanes/main/weak-base/EXPOSITION.md`, section 4: daggers taken off `Ref.no_common`, `Ref.rebM_iff`, `Syn.rf_prv`, `Ref.rebM_one`, `Syn.rf_one_prv`, `Ref.rebF_iff`, `Syn.rfF_prv`.

**ROADMAP-DETAILS.md.** Old (once):

> exponents of β, if BΣ⁰₂ holds (`srv_ini`), but in general not for two well-orders with the same β (`no_common`) [Lean, `RoadWeakBaseRef*`, not audited, `lanes/main/agents-2026-12-23/restriction-fixed/NOTE.md`].

New:

> exponents of β (`srv_ini`, with a hypothesis that follows from BΣ⁰₂; it is not needed, `srv_ini'` in N:audit-combined-17), but in general not for two well-orders with the same β (`no_common`) [Lean, `RoadWeakBaseRef*`, second reader N:audit-combined-17, `lanes/main/agents-2026-12-23/restriction-fixed/NOTE.md`].

**ROADMAP.md**, row `rep S`. Old (once):

> (`rf_one_prv`) [Lean, not audited, N:restriction-fixed]

New:

> (`rf_one_prv`) [Lean, second reader N:audit-combined-17, N:restriction-fixed]
