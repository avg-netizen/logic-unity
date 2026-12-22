# W12 — §3.2 (partial)

[Lean] Created the six files below, namespace `LogicUnity.CrossRepo.Wilken2021`. Final ordered `check_lean` with `build_olean: true` passed all six, no warnings, no integrity hits. All 25 public theorems have `#print axioms`; uniform result `depends on axioms: [propext, Classical.choice, Quot.sound]` (checker also renders `choice`). No changes to upstream sources. The other created file is `lanes/openai/W12-ts-core/REPORT.md`.

[paper] Source lines 1418–1604. Used compiled interfaces rather than opening earlier lanes. Theorem statements below use implicit universal variables, `P=IsAddPrincipal`, `M=IsMultPrincipal`, `E=IsEps`, `D(t,a)=IsE1 t ∧ P a ∧ t ≤ a ∧ a < infOp t`, `D⁺` with strict lower bound, `T(t,a)=tsBase t a`, `L(t,a)=locList t a`, `⊑` prefix and `⊆ₛ` sublist.

## [Lean] Public results by file

`lean/LogicUnity/CrossRepo/Wilken2021TS.lean` — predicates of 3.16–18 and 3.25, strict list lex. `IsLamRS` uses segment-bounded `RefEnd`; `IsRS` uses literal erasure.
- `multPrincipal_edges`: ¬M 1 ∧ M ω.
- `SeqLexLT.irrefl`: ¬SeqLexLT s s.
- `SeqLexLT.trans`: SeqLexLT s t → SeqLexLT t u → SeqLexLT s u.
- `SeqLexLT.trichotomy`: SeqLexLT s t ∨ s=t ∨ SeqLexLT t s.

`lean/LogicUnity/CrossRepo/Wilken2021TSAssign.lean` — total 3.19–20, 3.24 algorithms. Greatest index via Nat.findGreatest; insertion scans right to left; uses tsMult for recursive calls on the putative multiplicative last factor.
- `locList_step`: IsE1 t → IsTheta0 (baseΩ t) a → i < locLen (baseΩ t) a → L(t,loc (baseΩ t) a i) ++ [a] ⊆ₛ L(t,a).
- `tsBase_inf`: IsE1 t → T(t,infOp t)=[infOp t].
- `tsBase_mult`: IsE1 t → M a → t<a → a<infOp t → T(t,a)=tsMult t a.
- `tsBase_small`: IsE1 t → a≤t^ω → ¬(M a ∧ t<a) → T(t,a)=[a].
- `MultPath.subseq`: MultPath t s a → s ⊆ₛ L(t,a).
- `lemma_3_21_mult`: D⁺(t,a) → M a → MultPath t T(t,a) a (snoc invariant storing increasing μ edges, epsilon predecessors, all prefix assignments and localization witnesses).

`lean/LogicUnity/CrossRepo/Wilken2021TSSound.lean`
- `MultPath.tracking`: MultPath t s a → IsE1 t → P a → a<infOp t → IsTS t s.
- `MultPath.prefix_spec`: MultPath t s a → r++[x] ⊑ s → T(t,x)=r++[x] ∧ r++[x] ⊆ₛ L(t,x).
- `tsBase_self`: IsE1 t → T(t,t)=[t].
- `lemma_3_21_1`: D(t,a) → M a → T(t,a).getLast?=some a ∧ ∀ r x, r++[x] ⊑ T(t,a) → T(t,x)=r++[x].
- `tsBase_mem_TS_of_mult_or_small`: D(t,a) → (M a ∨ a≤t^ω) → IsTS t T(t,a).
- `principal_quotient`: P a → P b → a<b → a*(b/a)=b ∧ P (b/a) ∧ 1<b/a ∧ b/a≤b.

`lean/LogicUnity/CrossRepo/Wilken2021TSFactor.lean` — write x=bar (baseΩ t) a and b=a/x.
- `tsBase_bar_factor`: D⁺(t,a) → t≤x ∧ x<a ∧ P x ∧ x*b=a ∧ P b ∧ 1<b ∧ b≤a.
- `lemma_3_21_2_step`: D⁺(t,a) → ¬M a → t^ω<a → (T(t,x)≠[] ∧ ∀ y∈T(t,x), y≤x ∧ P y) → FactorEnd a b T(t,a). This gives a terminal principal z in [b,a] with z=w*b, w=1 or b≤w, and all preceding entries <a. Not a proof of MNF uniqueness.

`lean/LogicUnity/CrossRepo/Wilken2021TSExt.lean`
- `segmentMu_endpoint`: segmentMu (upsilon (i+1)) = upsilon (i+1+1).
- `lift_tracking`: (l=0 ∨ Order.IsSuccLimit l) → IsTS (upsilon (l+m)) s → IsLamTS l (segPrefix l m ++ s).
- `tsExt_mem_of_base`: P a → (∀ t, IsE1 t → t≤a → a<infOp t → IsTS t T(t,a)) → IsExtTS (tsExt a).
- `tsExt_mem_of_mult`: P a → M a → IsExtTS (tsExt a).

`lean/LogicUnity/CrossRepo/Wilken2021TSCover.lean`
- `IsMuCover.increasing_of_subseq`: IsMuCover t a b s → s ⊆ₛ L(a,b) → s.Pairwise (· < ·).
- `isMuCover_subseq_loc_iff`: IsMuCover t a b s → MuEdgeLoc a → (s ⊆ₛ L(a,b) ↔ s.Pairwise (· < ·)). MuEdgeLoc asks only that a<x<y<infOp a, E x, P y and y≤muBase a x imply x∈L(a,y).
- `muCover_repeat_obstruction`: IsE1 t → E a → t<a → a<infOp t → E x → a<x → x<infOp a → x≤muBase t a → a≤muBase a x → IsMuCover t a a [a,x,a] ∧ ¬([a,x,a] ⊆ₛ L(a,a)). Conditional obstruction, **not** a concrete counterexample.

## [open] Obstacles and next step

The paper's 3.25 does not explicitly require a rising last edge; 3.16 allows a drop. Neither the missing increase nor MuEdgeLoc is proved. No unconditional 3.26 or 3.22. Full 3.21(2–4), tsBase_mem_TS and therefore unrestricted tsExt_mem_ExtTS remain open. The requested expression `(z / b)*b` is not ordinary ordinal cancellation (Lean cancels on the left); the factor result uses an existential left factor instead. Agreement of the candidate shortcut with 3.20 depends on proving multiplicativity of the quotient and validity of the candidate base. `lemma_2_51_bar` in the imported interface requires an epsilon base, not just E₁.

**Single next step:** prove the MNF last-split bridge for `a > t^ω`, `¬M a` under D, including t=1: identify `bar` as the power of ω on the truncated exponent, so `a / bar` is multiplicative and no larger than the previous last factor. This is needed before closing the insertion invariant and μ translation for the surviving prefix.
