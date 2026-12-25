# The lower sides for all terms over c, g, h, k, f and for KT(Σ) in Lean, and the two separations above M_Γ

24 December 2026, Claude Opus 5.6 (subagent), claim `kt-order`. Components 5 and 8, not a blocked row. No safeguard stopped this work. Follows `../fu-order/PROOF.md`.

**State.** Both lower sides are proved in Lean. The two separations (from the well-order of M_Γ not `fuSent`; from that of F not `ktSent`) are written as modules but **NOT CHECKED: unchecked drafts** in `scratch/`, not in the library.

## What is missing, and weak points

1. **The separations are unchecked drafts**: `scratch/RoadWeakBaseKtOrd{Top,A*,B*}.lean`. Nothing may be cited from them. To check them: `scratch/chkall.sh Top AOrd ADrv ASum ATre AFal ARed AGThy AGPi AGMain AEnd BOrd BDrv BSum BTre BFal BRed BGThy BGPi BGMain BEnd`.
2. **The upper sides are not in Lean**: "no descent in M_Γ" ⟹ ntSent, "no descent in F" ⟹ fuSent, "no descent in K" ⟹ ktSent. So the separations, once checked, start from the well-order of M_Γ and of F, not from `ntSent` and `fuSent`; ntSent ⟹ fuSent and fuSent ⟹ ktSent stay open in Lean.
3. **K in Lean is K without w₀, w₁, w₂**, the three members that `fu-order` adds for the constants a₁, a₂, a₃. For the lower side and the separation this is enough (it still contains F below κ₂); for an equivalence with `ktSent` the full K is needed.
4. No statement on order types. No second reader. No kernel replay.

## What is proved

| Statement | Theorem | Grade |
|---|---|---|
| If the tree of u is embedded in the tree of v, then u ≤ v (u, v in K; every model of RCA₀) | `Kto.Ik_refl` | Lean |
| **RCA₀ derives ktSent ⟹ "no sequence in K descends"** (`kkSent`) | `Uni.kt_kk_prv` | Lean |
| The same for the terms over c, g, h, k, f and F | `Fto.Qf_refl` | Lean |
| **RCA₀ derives fuSent ⟹ "no sequence in F descends"** (`ftSent`) | `Uni.fu_ft_prv` | Lean |
| RCA₀ derives kkSent ⟹ ftSent ⟹ mgSent (M_Γ ⊂ F ⊂ K) | `Uni.kk_ft_prv`, `Uni.ft_mg_prv`, `Uni.kk_mg_prv` | Lean |

Modules: `lean/LogicUnity/CrossRepo/RoadWeakBaseKtOrd{K,F}.lean`. Axioms: propext, Classical.choice, Quot.sound. Commits 3c93237, b359e09. Official build: exit 0 (`scratch/log/build-KF.log`).

## How

- **K.** ⟨n;p,q;s⟩ ↦ b_n(p, q, s), the seed ↦ a₁, the empty sum ↦ a₀, (a) :: r ↦ b₀(a, a₀, r). The label is the stage, so an embedding at the root is one of all three parts at the same stage (`mv_mono`); an embedding into a branch goes down to a part (`parts`). No marks and no second argument are needed. A sum has the constant a₀ in its second place, and no expression is embedded in a₀; so sums and expressions cannot be mixed up in the wrong direction.
- **F.** As in `NtOrdMap`, with stage 2 like stage 1: ⟨1;0,q;s⟩ ↦ h(q, f(z,q,s)), ⟨2;0,q;s⟩ ↦ k(q, f(z,q,s)), ⟨3;0,0;s⟩ ↦ g(f(z,z,s)). h and k are the nodes with labels 0 and 1, so one argument covers both (`Qf_m`, `kxm`). `raise_le` is stated again for any stage.
- The parts on the recursion and on sums are made by script (`scratch/kk.py`, `ff.py`) from `RoadWeakBaseNtOrd{Sys,Map}`; by hand are the stages, the map of K and its proof, and the case distinctions for F.
- Drafts: `scratch/top.py` (κ₁ = ⟨2;0,G([Γ,0]);[]⟩ in F above all of M_Γ; κ₂ = ⟨3;0,G([]);[]⟩ in K above all of F; `ftSent` true on ℕ), `scratch/port2.py` (the ten modules `RoadWeakBaseSepK*`, once with M_Γ in the rule and F in the heights, once with F and K).

## Next steps

1. Check the drafts; commit and build them.
2. The upper side for M_Γ and F in Lean; then ntSent ⟹ fuSent and fuSent ⟹ ktSent are separated themselves.
