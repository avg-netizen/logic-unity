## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# RANK (W): Unconditional `isoSup`/`linkedSup` right-action and divisibility, `LamRankedAt n` weakening, and `ResetSim`/`Compression` completeness (`n ≥ 6`)

- **Date:** 2026-12-23 (20:26–20:32 CST)
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2026-gemini-rank-width-w-lam-reset.md`
- **Target:** `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 (RANK `(W)`, components 4, 6, 8) — disjoint from the active width-5 bank/parity claim `2026-12-23-2023-gemini-rank-width-five-bank-parity.md`.
- **Lean Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthWLamReset.lean` (module `LogicUnity.CrossRepo.GeminiRankWidthWLamReset`), compiled cleanly against the repo with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, axioms strictly `{propext, Classical.choice, Quot.sound}`).

---

## 1. Summary of Results (Graded)

No numerical values below $\varepsilon_0$ are asserted or used in this memo (all width thresholds $n \ge 5, 6$ are structural row-length parameters, and all ordinal results are symbolic).

### 1.1 Unconditional right-action of `isoSup` / `linkedSup` and exact ordinal divisibility (Lean-checked)
All results in Section 1 hold **unconditionally in ZFC** (no `LinkedRanked`, no `LamRanked`, no `Bare.Available`):

1. **Right-addition closure at fixed width (`narrowRanks_add_isoRanks`, `narrowSup_add_isoSup_lt`, `narrowSup_add_linkedSup_lt`, `narrowRanks_add_isoSup_le`, `narrowRanks_add_linkedSup_le`):**
   - For every $n \in \mathbb{N}$, if $a \in \mathrm{narrowRanks}\, n$ and $b \in \mathrm{isoRanks}\, n$, then $a + b \in \mathrm{narrowRanks}\, n$ (via `inflate U D` and `ClaudeRank2Sum.attach`, since `mapRow` preserves row length).
   - Consequently, for every $n$, $x < \mathrm{narrowSup}\, n$ and $y < \mathrm{isoSup}\, n$ imply $x + y < \mathrm{narrowSup}\, n$, and every $a \in \mathrm{narrowRanks}\, n$ satisfies $a + \mathrm{isoSup}\, n \le \mathrm{narrowSup}\, n$.
   - For $n \ge 6$, using $\mathrm{linkedSup}\, n \le \mathrm{isoSup}\, n$, the same holds with $\mathrm{linkedSup}\, n$ in place of $\mathrm{isoSup}\, n$: $x < \mathrm{narrowSup}\, n \wedge y < \mathrm{linkedSup}\, n \implies x + y < \mathrm{narrowSup}\, n$ and $a + \mathrm{linkedSup}\, n \le \mathrm{narrowSup}\, n$.
2. **Unconditional `isoTop` closure (`isoTop_eq_iSup_isoSup`, `isoTop_principal`, `isoTop_mul_omega`, `isoTop_isSuccLimit`, `linkedTop_le_isoTop`):**
   - $\mathrm{isoTop} = \bigsqcup_n \mathrm{isoSup}\, n$, $\mathrm{isoTop}$ is additively principal, closed under $x \mapsto x \cdot \omega$, and a limit ordinal, with $\mathrm{linkedTop} \le \mathrm{isoTop} \le \mathrm{stableSup}$.
3. **Exact left-divisibility (`mod_eq_zero_of_add_lt`, `mul_div_eq_of_add_lt` and corollaries):**
   - General ordinal lemma: if $B$ is a limit ordinal and $\forall x < A,\, \forall y < B,\, x + y < A$, then $A \bmod B = 0$ and $B \cdot (A / B) = A$.
   - Applied unconditionally to the width-suprema hierarchy:
     - For $n \ge 5$: $\mathrm{narrowSup}\, n \bmod \mathrm{isoSup}\, n = 0$, i.e., $\mathrm{isoSup}\, n \cdot (\mathrm{narrowSup}\, n / \mathrm{isoSup}\, n) = \mathrm{narrowSup}\, n$ (`narrowSup_mod_isoSup`, `narrowSup_eq_isoSup_mul_div`).
     - For $n \ge 6$: $\mathrm{narrowSup}\, n \bmod \mathrm{linkedSup}\, n = 0$ (`narrowSup_mod_linkedSup`, `narrowSup_eq_linkedSup_mul_div`).
     - Globally: $\mathrm{stableSup} \bmod \mathrm{isoTop} = 0$ and $\mathrm{stableSup} \bmod \mathrm{linkedTop} = 0$ (`stableSup_mod_isoTop`, `stableSup_eq_isoTop_mul_div`, `stableSup_mod_linkedTop`, `stableSup_eq_linkedTop_mul_div`).

### 1.2 Sharp weakening of `LinkedRankedAt n` / `LinkedRanked` to `LamRankedAt n` / `LamRanked` (Lean-checked)
Previously (`ClaudeRank2Linked`, `ClaudeRank2Sum`, `RankLinkedStable`, `DotRankWidthCompressionCriterion`, `DotRankWidthCompressionPaidSim`), collapsing `narrowSup n` to `linkedSup n`, proving additive principality / $\varepsilon$-fixity / $\times\omega$ closure of `narrowSup n` and `stableSup`, and deriving `stableSup = linkedSup n` from compression all assumed `LinkedRankedAt n` or `LinkedRanked` (rank existence for *every* valid stable linked tape).

Define the strictly weaker rank-preservation property along `ClaudeRank2Linked.lam`:
- `LamRankedAt n`: $\forall P,\ \mathrm{Valid}\, P \to \mathrm{Stable}\, P \to (\forall r \in P, |r| \le n) \to \mathrm{Ranked}\, P \to \mathrm{Ranked}\,(\mathrm{lam}\, P)$.
- `LamRanked`: $\forall P,\ \mathrm{Valid}\, P \to \mathrm{Stable}\, P \to \mathrm{Ranked}\, P \to \mathrm{Ranked}\,(\mathrm{lam}\, P)$.

Every theorem previously proved under `LinkedRankedAt n` / `LinkedRanked` holds under `LamRankedAt n` / `LamRanked`:
- For $n \ge 6$ under `LamRankedAt n`: `narrowSup n = linkedSup n`, `isoSup n = narrowSup n`, `IsPrincipal (· + ·) (narrowSup n)`, `ε_ (narrowSup n) = narrowSup n`, and `∀ x < narrowSup n, x * ω < narrowSup n`.
- Globally under `LamRanked`: `stableSup = linkedTop = isoTop`, `IsPrincipal (· + ·) stableSup`, `ε_ stableSup = stableSup`, `∀ x < stableSup, x * ω < stableSup`, `IsPrincipal (· + ·) allRankSup ↔ allRankSup = stableSup`, `ε_ allRankSup = allRankSup ↔ allRankSup = stableSup`, `StableReaches n ↔ linkedTop = linkedSup n` ($n \ge 6$), and both `compression_W_of_lamRanked` and `paid_compression_W_of_lamRanked`.

### 1.3 Exact semantic completeness of `ResetSim` and comparison of `Compression n` vs `PaidCompression n` (Lean-checked)
1. **Exact semantic completeness of `ResetSim` (`resetRel_sim`, `height_le_calls_iff_exists_resetSim`, `rank_le_iff_exists_resetSim`):**
   - Defining `resetRel P C := Acc Reset P ∧ Acc (StepR rawStep) C ∧ height P ≤ calls C`, `resetRel` is a `ResetSim`.
   - Therefore, on any accessible pair $(P, C)$,
     $$\mathrm{height}\, P \le \mathrm{calls}\, C \iff \exists S,\ \mathrm{ResetSim}\, S \land S\, P\, C.$$
   - On deletion-free stable limit roots (`Root P`, `case P = .limit`, $\omega^a = a$, $\varepsilon_0 < a$, `Root C`, `case C = .limit`), this specializes to
     $$a \le b \iff \exists S,\ \mathrm{ResetSim}\, S \land S\, P\, C.$$
2. **Unconditional implication `Compression n → PaidCompression n` (`compression_implies_linkedTop_eq`, `paidCompression_of_linkedTop_eq`, `compression_implies_paidCompression`):**
   - For $n \ge 6$, `Compression n → linkedTop = linkedSup n → PaidCompression n` unconditionally.
   - *(Attribution note: `PaidCompression n ↔ linkedTop = linkedSup n` was already proved in the prior inbox delivery `2026-12-23-2010-gemini-rank-width-w-compression.md`; `paidCompression_of_linkedTop_eq` is proved self-contained here solely so this module compiles standalone against repo modules.)*
3. **Conditional converse for `ResetSim` compression (`rootCompression_of_linkedTop_eq`):**
   - Defining `RootLinkedCofinal n` (deletion-free limit linked tapes of width $\le n$ are cofinal in `linkedSup n`) and `RootCompression n` (`Compression n` restricted to deletion-free source tapes `Root (stem ++ U)`), we prove for $n \ge 6$:
     $$\mathrm{linkedTop} = \mathrm{linkedSup}\, n \land \mathrm{RootLinkedCofinal}\, n \implies \mathrm{RootCompression}\, n.$$

---

## 2. Plain Statement of Scope and Limitations

- **Does NOT settle RANK `(W)`:** Nothing here proves or refutes `Reaches n` or `StableReaches n` for any $n \ge 5$, nor proves `linkedTop = linkedSup n` for any fixed $n$.
- **`LamRanked` / `LamRankedAt n` are still unproved hypotheses:** Although strictly weaker than `LinkedRanked` / `LinkedRankedAt n` (requiring only that `lam` preserves rankedness rather than that all valid stable linked tapes are ranked), proving `LamRanked` unconditionally remains open (it is implied by `Bare.Available`, i.e., displays of every finite size).
- **Semantic vs. syntactic simulations:** Both `resetRel` and `paidRel` are *semantic* relations defined directly in terms of `height`/`calls` and `value`. Thus `height_le_calls_iff_exists_resetSim` and `rootCompression_of_linkedTop_eq` show there is no ordinal-level obstruction to `ResetSim`, NOT that a syntactic width-compressing simulation exists.
- **Exact deletion-free gap between `Compression n` and `PaidCompression n`:** While `Compression n → PaidCompression n` is unconditional for $n \ge 6$, the converse for `ResetSim` (`rootCompression_of_linkedTop_eq`) currently requires two extra deletion-free conditions: `Root (stem ++ U)` on the source (so `calls (stem ++ U) < a + ω < linkedSup n` via `calls_bound`) and `RootLinkedCofinal n` on the width-$n$ targets (because `Compression n` demands `Root (stem ++ V)` and `case (stem ++ V) = .limit`, whereas `Tape V b` alone does not guarantee `DelFree (stem ++ V)`).

---

## 3. Verbatim `#print axioms` Output

Command:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthWLamReset.lean
```

Output (exit code 0, 0 errors, 0 warnings):
```text
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowRanks_add_isoRanks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_add_isoSup_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_add_linkedSup_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowRanks_add_isoSup_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowRanks_add_linkedSup_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_mod_isoSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_eq_isoSup_mul_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_mod_linkedSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_eq_linkedSup_mul_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_mod_isoTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_eq_isoTop_mul_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_mod_linkedTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_eq_linkedTop_mul_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.isoTop_eq_iSup_isoSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.isoTop_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.isoTop_mul_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_eq_linkedSup_of_lamRankedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.isoSup_eq_narrowSup_of_lamRankedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_principal_of_lamRankedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_epsilon_of_lamRankedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.narrowSup_mul_omega_of_lamRankedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_eq_linkedTop_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.isoTop_eq_stableSup_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_principal_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_epsilon_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableSup_mul_omega_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.principal_iff_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.epsilon_iff_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.stableReaches_iff_linkedTop_eq_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.compression_W_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.paid_compression_W_of_lamRanked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.resetRel_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.height_le_calls_iff_exists_resetSim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.rank_le_iff_exists_resetSim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.compression_implies_linkedTop_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.paidCompression_of_linkedTop_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.compression_implies_paidCompression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthWLamReset.rootCompression_of_linkedTop_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
