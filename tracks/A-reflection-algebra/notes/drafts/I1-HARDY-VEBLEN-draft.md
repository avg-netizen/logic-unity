# Hardy visibility to φ(ω,0) (V1 + V2 of A-R1081) — draft

2026-12-15 · Claude subagent, one session (resumed once after a usage-limit stop). Head at
writing: `41fd9d6`. Continues `I1-HARDY-VISIBILITY-draft.md` §3 (A-R1081).
New Lean only: `lean/LogicUnity/CrossRepo/HardyVeblenSys.lean` (V1, 678 lines),
`HardyVeblenDom.lean` (V2 + the theorems, 444), `HardyVeblenCheck.lean` (sanity checks, 207).
`lake build LogicUnity.CrossRepo.HardyVeblenCheck` succeeds (3667 jobs). No `sorry`, no
`native_decide`; every `#print axioms` = `propext, Classical.choice, Quot.sound`. No existing
file edited. Uncommitted.

Grades: **PROVED** = kernel-checked here.

## 0. Result

- **PROVED `hardy_visibility_phiOmega`.** For every whole-pattern term `x` (`Top x`) with
  `t3 x < φ(ω,0)`, every `m ≥ 2` and `Computes (pat3 x) m v`: `H_(t3 x)(m) ≤ v`. Here H is the
  Hardy hierarchy along the Veblen system `Veblen.fs` (§1).
- **PROVED `hardy_F_of_rank_phiOmega`.** Under total Laver F, every `α < φ(ω,0)` is the rank
  of a valid tape `P` with `2^(H_α(m)) ≤ F(m + |P|)` for all `m ≥ 2`. This extends Qi's lower
  bound on F, via A-R1081's ε₁ version, to all of φ(ω,0). Both halting alternatives are met
  by the first one: both theorems are proved.
- **PROVED, the restriction to `m ≥ 2` is needed for this system** (`dom_fails_at_one`). The
  term `x₀ = unit nil (child nil (child nil nil))` has value ε_(ω^ω). The system gives
  `ε_(ω^ω)[1] = ε_(ω²)`, but the term rule gives `t3 (E3 1 x₀) = ε_ω`. The loss comes from
  `Hier D₀ (1+e) a = φ(1, σ + ω^e)`: the first unit of the index is spent reaching the first
  fixed point, so a finite E3 index `2^m` buys only `ω^(2^m − 1)`, and `2^m − 1 ≥ m + 1` needs
  `m ≥ 2`. Any system with `ω[1] = 2` (agreement with A-R1081) and `ε_β[n] = ε_(β[n])` meets
  the same bound. Below ε₁ (A-R1081) the issue does not arise. So the A-R1081 draft's "no
  failing constructor" is right only for `m ≥ 2`.
- **PROVED, the system is genuine.** `iSup_fs`: `⨆ n, α[n] = α` for every limit `α < φ(ω,0)`.
  `fs_eq_std`, `hardy_eq_std`: below ε₁ it is A-R1081's system, so the Hardy functions agree
  for all inputs. The new theorems therefore extend `hardy_F_of_rank_eps1` (for `m ≥ 2`).

## 1. V1: the system (`HardyVeblenSys.lean`)

Write `α = ζ + ω^c` (A-R1081's `Canon`) and `ω^c = φ(K, β)` with `β < φ(K,β)`
(`invVeblen₁/₂`). Then `α[n] = ζ + φ(K,β)[n]`, where:

- β a limit: `φ(K,β)[n] = φ(K, β[n])` (for K = 0 this is `ω^(c[n])`);
- K = 0, β = d+1: `ω^d·(n+1)`;
- K = K₁+1, β ∈ {0, γ+1}: `φ(K₁,·)^n (p+1)`, where p = 0 or p = φ(K, γ). For ε₀ this is
  `ω↑↑(n+1)`.

Proved below `Φ = φ(ω,0)`:

- `lt_mono`.
- **`bachmann`**, for every `n ≥ 1`. The proof generalizes A-R1081's two lemmas:
  - `above_fix`: if F is a fixed point of φ(K,·) and μ is a limit above F that is not one,
    then `μ[n] > F` (n ≥ 1). This generalizes `above_eps0`. It also kills the case "a higher
    fixed point Q lies between φ(K,β[n]) and φ(K,β)".
  - `tower`: below φ(K₁+1, β) with β not a limit, every limit above the j-th seed
    `φ(K₁,·)^j(p+1)` keeps its terms above it, for all j and all n ≥ 1. This generalizes
    `eps_case`. `no_fix_between` says there is no φ(K₁)-fixed point in (p, φ(K₁+1,β)).
  - `bach_core` does the case split on the normal form of μ's last term (K' <, =, > K).
- At `n = 0` Bachmann fails (ε₁[0] = ε₀+1 against ω^(ε₀+1)[0] = ε₀; paper, not formalized).
  At n = 1 Bachmann holds, but domination does not (§0). The FundSys `sys` therefore clamps
  `fs` to 0 at `n < 2`. `hardy_sys` shows its Hardy functions equal those of `fs` from input
  2 on.
- Tools for V2: `fs_veblen_le` (`φ(K,γ)[m] ≤ φ(K, γ[m])` for limit γ, K ≠ 0, with equality in
  normal form), `fs_add_le`, `prin_le_opow_fs`, `prin_succ`.

## 2. V2: domination (`HardyVeblenDom.lean`)

The key law is **`forest_form`**. Every limit-forest operator is `Hier g E`, where g is good of
some level j: g = D_j on every t with θ < ω^t, and θ < ω^(g t) for every t. Rows add to the
index (`Hier_add`). A transfer marker over `Hier g E` gives `t ↦ Hier g (E + ω^t) t`, which
equals D_(j+1) above `max θ E` (`Hier_congr_above`, `Hier_ge_index`). No closed form of a
general forest is needed: after one application of g, everything happens above the threshold.

At a unit with init value a, set `y = g a` and `S_j y = φ(j+1, σ)`. One absorption
(`Hier_absorb`) plus the repo ladder (`Hier_closed`, `S_veblen`) gives
`Hier g 1 a = φ(j+1,σ)` and `Hier g (1+e) a = φ(j+1, σ+ω^e)` for e ≠ 0. The term rule then
falls into four cases:

- **d = nil, E = 0.** σ is not a limit, because S_j y is the least fixed point. The system
  gives `φ(j,·)^m(p+1)` with p ≤ y. E3 gives `D_j^(2^m−1)(y)`, which is at least
  `φ(j,·)^m(p+1)` because `D_j ≥ φ(j,·)` (`D_ge_veblen`, from `D_succ_eq`).
- **d = nil, E = 1+E'.** The value is `φ(j+1, σ+ω^(E'+1))`. The E3 iterates are
  `φ(j+1, ρ + ω^E'·k)` with ρ ≥ σ.
- **d a leaf.** Index `E + ω^(e+1)` against `E + ω^e·2^m`, using `1 + E ≤ E + 1`.
- **d a limit.** Uses the IH for d, through a motive that also covers the second child.

The case analysis uses 2^m ≥ m+2, so it needs m ≥ 2. The child cases are A-R1081's.

## 3. Caveats

- H uses the n+1 conventions of A-R1081. Statements hold for m ≥ 2. At m = 1 the clamped H is
  trivial, and the method provably fails for this system (§0).
- "Extends Qi's bound to φ(ω,0)" is meant with this standard (Wainer–Veblen-style) system.
  The growth-rate reading (H_α for α < φ(ω,0) and the provably total functions of the
  corresponding theories) is [lit, from memory] and not checked here. The result is
  conditional on total F (I3), as in A-R1081.
- Running `lake build` on the new modules also replayed upstream modules that other agents
  had edited. No upstream file was changed.
