# Fable lane (claudep) — handoff

Updated 2026-12-15 ~17:45 CST by the Claude main thread. One Fable 5.2 (high) session at a
time, sequential; each round is a fresh session with a narrow brief (memory: fresh sessions,
no resumes). The main thread rebuilds each result, checks axioms, files an A-R note, and
updates `I1-FRONTIER.md` and `_Inbox/gemini/logic-unity/ACTIVE-LANES.md`.

## How to run a round

1. `mkdir lanes/claudep/<NAME>` and write `lanes/claudep/<NAME>/PROMPT.md` (copy the shape of
   `F7-depth-two/PROMPT.md`: read RULES.md first; new files only under a fixed prefix in
   `lean/LogicUnity/CrossRepo/`; report to `<NAME>/REPORT.md`; files to read; task; halting
   condition; integrity rules; Wilken-slip caution where relevant).
2. From the repo root: `timeout 5400 bash lanes/claudep/run.sh <NAME> "$PWD"` (run in the
   background). Output: `stream.jsonl`, `answer.md`, `receipt.json` (`cost_usd`,
   `api_key_source`, `observed_fallback`).
3. Verify: grep for sorry/native_decide/axiom, `lake build` the new modules (under `timeout`,
   never `ulimit -v`), tally `#print axioms`, read the main statements; then file and push.

## Credits

The API credits ran out during F7: `receipt.json` shows `api_key_source: none`,
`observed_fallback: true` ("API credits exhausted; retrying on subscription"). **Further rounds
run on the user's subscription until the key is topped up — ask the user before starting one.**

| round | topic | cost (USD) | key | note |
|---|---|---|---|---|
| S1 | steering consult | 2.86 | API | `tracks/A-reflection-algebra/notes/I1-STEERING-FABLE-2026-12-15.md` |
| F1 | κ-index law | 4.56 | API | A-R1057 |
| F2 | application vs rank | 4.76 | API | A-R1060 |
| F3 | Wilken landmarks (ε₀, σ test) | 5.16 | API | A-R1062 (filed by another session) |
| F4 | σ lower bound, exactness reduction | 4.27 | API | A-R1065 |
| F5 | G35 limit-splice no-go | 4.13 | API | A-R1069 (pushed further in A-R1071) |
| F6 | nest lemma | 5.49 | API | A-R1073 |
| F7 | depth-(k+1) nests ≥ ε_k; σ > ε_ω | 5.40 | subscription | A-R1076 |

API total 31.23; F7 5.40 on the subscription.

## Queue (highest first; check `ACTIVE-LANES.md` and `git log` for overlap before starting)

**Paused by request after A-R1089, 2026-12-15.** F7 completed on fallback and is
filed in A-R1076. No paid session needs resuming. Codex finished items 1–2
and a first pass on item 3. See the current active-lanes file before resuming.

Claude lanes
running at handover (do not duplicate): upper witness (U₁) for σ — `RnUpperWitness*`;
Hardy visibility to φ(ω,0) — `HardyVeblen*`; pure R₃ opening — `R3First*`.

1. **Closed in A-R1085.** `RnNu.next` proves ν = lh(σ) = V(S_ω) = σ·(ω+1)+ω+1.
   The numerical specialization still depends on the separate σ upper bound.
2. **Closed in A-R1086.** `RnRootPower.exact_root`, `index_W`, `encoder_extends_rooted`
   prove R_k = ε₀^k, ι(W(k,n)) = ε₀^k+n for k ≥ 1 and rooted compatibility.
3. **Open after A-R1089.** `Gain2KPrimeEnvelope.actual_child` proves every K′
   child has rank ≥ supₘ nestValue(m) ≥ D_ω f0(0). The envelope beats evq by
   keeping just the first iteration. Next, retain the remaining copies when
   frame zero captures earlier iterations of Lx. Gain 2 vs nextType (Λ₁)(0)
   remains open. See `tracks/A-reflection-algebra/notes/A-R1089.md`.
4. **Moving route** — deprioritized: A-R1077 shows the block forces Laver's I3-only
   π_n(1) ≤ π_n(2); only worth a round with an I3-type hypothesis made explicit (A-R1072
   `LimitLaverSteel`).

Done, do not redo: ε_{ω^ω} ≤ σ and all exclusions (L_n) (A-R1082), Hardy visibility below ε₁ (A-R1081), κ-index law, application-rank blindness of the old lift, ε₀ landmark,
σ > ε_ω, nest lemma, G35 splice no-go below ω^(ω²)+cutoff+cutoff.
