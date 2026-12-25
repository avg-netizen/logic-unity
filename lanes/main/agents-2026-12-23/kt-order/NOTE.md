# The lower sides for all terms over c, g, h, k, f and for KT(Σ) in Lean, and two separations above M_Γ

24 December 2026, Claude Opus 5.6 (subagent), claim `kt-order`. Components 5 and 8, not a blocked row. No safeguard stopped this work. Follows `../fu-order/PROOF.md`.

**Answer.** Both lower sides and both separations are in Lean. The separations start **from the well-orders** of M_Γ and F, **not from the sentences** `ntSent` and `fuSent`: Both are settled since: ntSent ⟹ fuSent by `Gts.OrdAG.full_nt'` (N:gamma-upper), fuSent ⟹ ktSent by `Gts.OrdBG.full_fu` (N:fu-upper); neither is derivable.

## What is missing, and weak points

1. **The upper sides are not in Lean**: "no descent in M_Γ" ⟹ ntSent, "no descent in F" ⟹ fuSent, "no descent in K" ⟹ ktSent; by hand and by program in N:nt-order and N:fu-order. With the first, `Gts.OrdAG.full` would give that ntSent ⟹ fuSent is not derivable; with the second, `Gts.OrdBG.full` the same for fuSent ⟹ ktSent.
2. **K in Lean is K without w₀, w₁, w₂**, the three members that N:fu-order adds for the constants a₁, a₂, a₃. This is enough for the lower side and the separation (F lies below κ₂ in it); for an equivalence with `ktSent` the full K is needed.
3. No statement on order types. No second reader. No kernel replay.
4. That the coded rule is transfinite induction along M_Γ and along F is seen by reading `Lam`, `hyp`, `dTi` and `need` in `KtOrdADrv` and `KtOrdBDrv`.

## What is proved

| Statement | Theorem | Grade |
|---|---|---|
| **RCA₀ derives fuSent ⟹ "no sequence in F descends"** (`ftSent`) | `Uni.fu_ft_prv`, from `Fto.Qf_refl` | Lean |
| **RCA₀ derives ktSent ⟹ "no sequence in K descends"** (`kkSent`) | `Uni.kt_kk_prv`, from `Kto.Ik_refl` | Lean |
| RCA₀ derives kkSent ⟹ ftSent ⟹ mgSent (M_Γ ⊂ F ⊂ K) | `Uni.kk_ft_prv`, `Uni.ft_mg_prv` | Lean |
| All of M_Γ is below κ₁ = ⟨2;0,G([Γ,0]);[]⟩ in F, all of F below κ₂ = ⟨3;0,G([]);[]⟩ in K; `ftSent` is true on ℕ | `Fto.mg_kapF`, `Fto.ft_kapK`, `Std.ftSent_nat` | Lean |
| **ACA₀ with induction for all formulas does not derive mgSent ⟹ ψ** for ψ = `ftSent`, `fuSent`, `kkSent`, `ktSent` | `Gts.OrdAG.full` | Lean |
| **ACA₀ with induction for all formulas does not derive ftSent ⟹ ψ** for ψ = `kkSent`, `ktSent` | `Gts.OrdBG.full` | Lean |
| With transfinite induction along M_Γ for all formulas (`TMg`) it derives mgSent and not ftSent; along F (`TFt`) ftSent and not kkSent | `Gts.OrdAG.tmg_ft`, `Gts.OrdBG.tft_kk` | Lean |

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms.

Modules, all `lean/LogicUnity/CrossRepo/RoadWeakBaseKtOrd….lean`: `K`, `F`, `Top`; `A` and `B`, each with `Ord, Drv, Sum, Tre, Fal, Red, GThy, GPi, GMain, End` (23 modules). Axioms: propext, Classical.choice, Quot.sound. Build of all 23 together: "Build completed", exit 0 (`scratch/log/build-all.log`, main machine). Commits 3c93237, b359e09, 1da1043, fef2b01, e6750b9. In e6750b9 `Uni.dHx` became `Uni.dHxK`, because the old name exists in `RoadWeakBaseExprCod`; `scratch/clash.py` finds no other full name of these modules elsewhere in `lean/` (a text search; the full build is the real test).

## How

- **K.** ⟨n;p,q;s⟩ ↦ b_n(p, q, s), the seed ↦ a₁, the empty sum ↦ a₀, (a) :: r ↦ b₀(a, a₀, r). The label is the stage, so an embedding at the root is one of all three parts at the same stage (`mv_mono`); an embedding into a branch goes down to a part (`parts`). No marks and no second argument are needed. A sum has the constant a₀ in its second place, and no expression is embedded in a₀; so sums and expressions cannot be mixed up in the wrong direction.
- **F.** As in `NtOrdMap`, with stage 2 like stage 1: ⟨1;0,q;s⟩ ↦ h(q, f(z,q,s)), ⟨2;0,q;s⟩ ↦ k(q, f(z,q,s)), ⟨3;0,0;s⟩ ↦ g(f(z,z,s)). h and k are the nodes with labels 0 and 1, so one argument covers both (`Qf_m`, `kxm`). `raise_le` is stated again for any stage.
- The parts on the recursion and on sums are made by script (`scratch/kk.py`, `ff.py`) from `RoadWeakBaseNtOrd{Sys,Map}`; by hand are the stages, the map of K and its proof, and the case distinctions for F.
- **The separations** are `RoadWeakBaseSepK*` once and twice one step higher, made by `scratch/port2.py`: A with M_Γ in the rule and F in the heights, B with F in the rule and K in the heights. New are only: membership in M_Γ and in F as formulas ∃x θ (`pMg`, `pFt`), the bounds κ₁ and κ₂ (`scratch/top.py`), and the two end modules. The steps are described in `../separation-full/NOTE.md`, `NOTE-GODEL.md` and `../separation-full-2/NOTE.md`.

## Next steps

1. The upper side for M_Γ in Lean (N:nt-order, `PROOF.md`, sections 3 and 4), then for F (N:fu-order). Each makes one of the two separations a statement on the cases of Kruskal's theorem.
2. K with w₀, w₁, w₂, if an equivalence with `ktSent` is wanted.
3. A second reader for the statements `Gts.OrdAG.full` and `Gts.OrdBG.full`.
