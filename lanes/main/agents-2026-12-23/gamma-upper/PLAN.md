# gamma-upper: RCA₀ derives mgSent ⟹ ntSent. Plan

24 December 2026, lane D (leads), with B and C. Hand proof: `../nt-order/PROOF.md`, sections 3 and 4. State: definitions checked in Lean, nothing of the main theorem proved yet.
All modules `RoadWeakBaseGamUp*`, namespace `LogicUnity.CrossRepo.WeakBase.Gup` (names with boxes: `Gup.Box`; labels: `Gup.Rk`). Everything in every model of RCA₀.

## Shared definitions (here, checked)

| Module | Content |
|---|---|
| `GamUpBoxDef` | class `LS` (sets of labels, with values); boxes `nc`, `bg`, `bh`, `bf`, `kb p L`; W₀ = `top`; `fb`, `mB`, `A i W`, `qv`, **`V W`**; `ht`, `nx`, **`Q t W`** (0, or W/t plus 2), `qq t W`; `Tail`, `tail_ex`, `Q_cc`, `qq_cc`, `pd_Q` |
| `GamUpVal` | Γ below each stage above 0 (`gam_low`), G([l]) and G([l, seed]) below Γ, values in M_Γ (`mg_V0/1/2`, `mg_qm`, `mg_qp`, `mgs_I`) |
| `GamUpNm` | the good names **`Nm W`** (`He`, `Iv`, kind 2: `O2`), `bd_A`, `bd_V`, `mb_he`, `cnt_one` |
| `GamUpEnd` | **`UpSys 𝔐`** and `Uni.mg_nt_of_sys`, `Uni.nt_iff_mg_of_sys`: a system in each model of RCA₀ gives RCA₀ ⊢ ntSent ⟺ mgSent |

Differences from the cover case: no box n, no depth and no bound on labels, no name N. In each kind the box k[p;L] gives k[p;L/b] and k[p/x;L]. L = 0 is Lab, with the value Γ. A box with an empty set of labels stays.

## What each lane supplies

**B: an instance `LS 𝔐` for each model 𝔐 of RCA₀** (section 3, Lemmas 3 and 4). Laws: `ok_zero`, `mem_zero`, `ok_quo`, `quo_mem`, `val_lt`, `v_zero`, `val_gam`, `mg_v`. Statement wanted: `noncomputable def Gup.Rk.theLS (𝔐) [RCA0 𝔐] : Gup.Box.LS 𝔐`.

**C: names, terms and codes** (`[LS 𝔐]` throughout).
- `keep : Nt t → Nt s → Ok W → Q t W ≠ 0 → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0`, with `Ok W` (the sets of labels in W are allowed, hereditarily), `ok_qq`, `mem_top : Nt t → Q t top ≠ 0`. `Nm W → Ok W` too.
- `nm_first : Nt t → t ≠ cc → Nm (qq t top)` (from `CovUpBoxTop`).
- `mg_V : Nm W → Mg (V W)` (from `CovUpBoxMl`).

**D: Lemma 5**, `down_all : Nt t → t ≠ cc → Nm W → Q t W ≠ 0 → cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W)`, in all kinds; then the system, `Uni.mg_nt`, `Uni.nt_iff_mg`, and with `Gts.OrdAG.full`: ACA₀ with induction for all formulas does not derive ntSent ⟹ fuSent, ktSent.

## What carries over

- By import: `CovUpOrd`, `CovUpName`, `CovUpEndSum`, `CovUpEndVal` (V₀, V₁, V₂, `less`, `qm`, `qp`), `NtOrdSys` (M_Γ), `NtOrdMap` (`nt_mg`), `KtcTree` (`Nt`, `Lab`, `nt_cases`), from `SwapOrdVal` the general part (`insL`, `Bd`).
- By a port script: `CovUpBoxDef`, `EndNm`, `EndDn`, `EndHit`, `EndK2`, `EndFin` (D: `scratch-d/port*.py`, common part `scratch-d/lib.py`), `BoxKeep`, `BoxOk`, `BoxTop`, `BoxMl` (C).
- Not needed: `CovUpEndCn` (quotients by c and n as terms of the induction), everything on N, `CovUpQuo` for canonical codes.

Lean: here first (`check.sh`, `build.sh`), the T14 if a run would wait, the WSL (`tools/wsl.sh check FILE.lean`) if both are busy.
