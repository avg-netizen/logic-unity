import LogicUnity.CrossRepo.FiniteReply
import LogicUnity.CrossRepo.OrdinarySpectrum
import LogicUnity.CrossRepo.FirstTarget

/-! # II-6: the least additive `<₂`-pair from a base-change hypothesis

Setting: `Q = canon (· ≤ 1) true` (additive R₁⁺), `J = allEpsLevels Q` (the class of
`x` with unbounded `Q₁`-reach), `λ = firstIncomingLimit = enumOrd J ω`.  For the least
proper additive row-two pair `(a,b)` of any `presents (· ≤ 2) true R`, earlier repo work
proves `λ ≤ a`, `b = ` next point of `J` after `a`, row-one agreement through `b`, and
`a = λ ↔ GlobalExtensionTest λ (enumOrd J (ω+1))` (`first_source_eq_limit_iff`).

This file isolates **one** structural hypothesis, `BaseChange`, that closes the question.
It is the finite-sample shadow of Wilken's base transformation `π_{σ,τ} : T^τ[σ] → T^σ`
(Wilken 2007, *Ordinal arithmetic based on Skolem hulling*, Def. 5.1, Lemma 5.3: a
`(<,+)`-isomorphism fixing ordinals below `σ`) together with *dynamic periodicity*
(Wilken 2007, *Σ₁-elementarity and Skolem hull operators*, Cor. 5.7: it preserves `≤₁`-reach
`lh`) and Cor. 5.10 (`T^σ ∩ Ω₁` is the next `<₁ ∞` point after `σ`).  Those are
LITERATURE, not formalized here.

The Lean content (no `sorry`, standard axioms):
* `test_of_baseChanges`: for any `x ∈ J` and any bound `y`, base changes into points `p ∈ J`
  below `x` (cofinally, above any finite parameter set) give `GlobalExtensionTest x y`.
  The challenge block is handled by the proved `level_reply` (A-R245).
* `rewitness_next_of_baseChanges`: hence `Rewitness₂ Q 1 true x x⁺` with `x⁺` the next
  point of `J` — the ordinary-language `<₂` test (pure analogue: `ε₀·ξ <₂ ε₀·(ξ+1)` for
  limit `ξ`).
* `first_source_eq_lambda_of_baseChanges`: the least additive `<₂`-pair is
  `(enumOrd J ω, enumOrd J (ω+1))` under the hypothesis at `λ`.
-/
namespace LogicUnity.CrossRepo
namespace R2AddFirst
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true

theorem hQ1 : presents (· ≤ 1) true (canon (· ≤ 1) true) := presents_canon _ _

/-- A base change from (part of) the block above some source onto the whole block
`[0, p⁺)` below the next `J`-point after `p`: fixes everything below `p`, lands below some
finite level point above `p`, covers every finite level point above `p`, and preserves
every signed additive one-row matrix on samples from its domain `D`. -/
structure BaseChange (p : O) (D : Set O) (π : O → O) : Prop where
  fix : ∀ z, z < p → z ∈ D ∧ π z = z
  into : ∀ d ∈ D, ∃ k, π d < nextEpsLevel hQ1 p k
  onto : ∀ (k : ℕ) (z : O), z < nextEpsLevel hQ1 p k → ∃ d ∈ D, π d = z
  agree : ∀ (N : ℕ) (s : ℕ → O), (∀ i < N, s i ∈ D) →
    AgreeMatrices (canon (· ≤ 1) true) 1 true N s (π ∘ s)

/-- Base changes from the block `[x, y)` down to `J`-points below `x`, available above any
finite parameter list and for any finite first tuple. -/
def BaseChanges (x y : O) : Prop :=
  ∀ (n : ℕ) (v : ℕ → O), (∀ i < n, v i < x) → ∀ (m : ℕ) (w : Fin m → O), (∀ j, w j < y) →
    ∃ p ∈ allEpsLevels (canon (· ≤ 1) true), (∀ i < n, v i < p) ∧ p < x ∧
      ∃ (D : Set O) (π : O → O), (∀ j, w j ∈ D) ∧ BaseChange p D π

/-- Non-vacuity of `BaseChange`: the identity on `[0, p⁺)` is one. The content of
`BaseChanges x y` is that the domain also contains tuples from `[x, y)`. -/
theorem baseChange_id (p : O) :
    BaseChange p (Set.Iio (⨆ k, nextEpsLevel hQ1 p k)) id where
  fix _ zp := ⟨zp.trans (lt_of_lt_of_le (nextEpsLevel_isLeast hQ1 p 0).1.2
      (Ordinal.le_iSup _ 0)), rfl⟩
  into _ hd := Ordinal.lt_iSup_iff.mp hd
  onto k z hz := ⟨z, hz.trans_le (Ordinal.le_iSup _ k), rfl⟩
  agree _ _ _ _ _ := Iff.rfl

private theorem push_mem {D : Set O} {l m n : ℕ} {g : Fin l → O} {w : Fin m → O}
    {v : ℕ → O} (gD : ∀ j, g j ∈ D) (wD : ∀ j, w j ∈ D) (vD : ∀ i < n, v i ∈ D) :
    ∀ i < l+(m+n), push l g (push m w v) i ∈ D := by
  intro i hi
  unfold push
  split
  · exact gD _
  · split
    · exact wD _
    · exact vD _ (by omega)

private theorem push_map {π : O → O} {l m n : ℕ} {g g' : Fin l → O} {w f : Fin m → O}
    {v : ℕ → O} (hg : ∀ j, π (g j) = g' j) (hf : ∀ j, π (w j) = f j)
    (hv : ∀ i < n, π (v i) = v i) :
    ∀ i < l+(m+n), (π ∘ push l g (push m w v)) i = push l g' (push m f v) i := by
  intro i hi
  simp only [Function.comp_apply]
  unfold push
  split
  · exact hg _
  · split
    · exact hf _
    · exact hv _ (by omega)

/-- **Base changes give the ordinary `<₂` extension test.** -/
theorem test_of_baseChanges {x y : O} (X : x ∈ allEpsLevels (canon (· ≤ 1) true))
    (H : BaseChanges x y) : GlobalExtensionTest x y := by
  intro n m l v w hv hw
  obtain ⟨p, pJ, vp, px, D, π, wD, B⟩ := H n v hv m w hw
  let f : Fin m → O := fun j => π (w j)
  have hk : ∀ j, ∃ k, f j < nextEpsLevel hQ1 p k := fun j => B.into _ (wD j)
  choose kf hkf using hk
  let K : ℕ := Finset.univ.sup kf
  have mono := (nextEpsLevel_strictMono hQ1 p).monotone
  have fK : ∀ j, f j < nextEpsLevel hQ1 p K :=
    fun j => (hkf j).trans_le (mono (Finset.le_sup (Finset.mem_univ j)))
  have Kx : nextEpsLevel hQ1 p K ≤ x := (nextEpsLevel_isLeast hQ1 p K).2 ⟨X K, px⟩
  refine ⟨f, fun j => (fK j).trans_le Kx, fun u => ?_⟩
  have old : ∀ i < m+n, push m f v i < nextEpsLevel hQ1 p K :=
    push_below (fun i hi => (vp i hi).trans (nextEpsLevel_isLeast hQ1 p K).1.2) fK
  obtain ⟨g', g'b, -, A⟩ := level_reply hQ1 pJ K old u
  have hpre : ∀ j, ∃ d ∈ D, π d = g' j := fun j => B.onto _ _ (g'b j)
  choose g gD hg using hpre
  refine ⟨g, fun q hq => ?_⟩
  have sD := push_mem (n := n) (v := v) gD wD (fun i hi => (B.fix _ (vp i hi)).1)
  have E := push_map (π := π) (n := n) (v := v) (w := w) (f := f) hg (fun _ => rfl)
    (fun i hi => (B.fix _ (vp i hi)).2)
  exact (A q hq).trans ((matrix_eval_agrees _ _ _ q hq E).symm.trans
    (B.agree _ _ sD q hq).symm)

/-- The ordinary-language `<₂` test from `x` to the next `J`-point after `x`. -/
theorem rewitness_next_of_baseChanges {x : O} (X : x ∈ allEpsLevels (canon (· ≤ 1) true))
    (H : BaseChanges x (⨆ k, nextEpsLevel hQ1 x k)) :
    Rewitness₂ (canon (· ≤ 1) true) 1 true x (⨆ k, nextEpsLevel hQ1 x k) := by
  have N := next_intersection_iSup hQ1 x
  exact (global_extension_test_iff N.1.2.le X N.1.1).mp (test_of_baseChanges X H)

/-- **The least additive `<₂`-pair (conditional).**  Under base changes at
`λ = enumOrd J ω`, the least proper additive row-two pair is `(enumOrd J ω, enumOrd J (ω+1))`. -/
theorem first_pair_of_baseChanges {R : Rows} {a b : O} (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b)
    (H : BaseChanges firstIncomingLimit
      (enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω))) :
    a = enumOrd (allEpsLevels (canon (· ≤ 1) true)) ω ∧
      b = enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω) := by
  have ea : a = firstIncomingLimit :=
    (first_source_eq_limit_iff hR P).mpr (test_of_baseChanges firstIncomingLimit_mem H)
  have ub : ¬ BddAbove (allEpsLevels (canon (· ≤ 1) true)) := by
    rintro ⟨p, hp⟩
    obtain ⟨x, px, hx⟩ := iv6_intersection_unbounded hQ1 le_rfl p
    exact px.not_ge (hp hx)
  obtain ⟨i, hi, bi⟩ := first_additive_pair_enumOrd hR P
  have idx : i = (ω : O) := (enumOrd_strictMono ub).injective
    (hi.trans (ea.trans firstIncomingLimit_eq_enumOrd))
  subst idx
  exact ⟨hi.symm, bi.symm⟩

/-- **Additive initial reduct and unconditional landmark bounds** (bundling A-R226/A-R235):
rows zero and one of any additive order-two presentation agree with additive R₁⁺ through
the first target `b`; `λ ≤ a`; `b` is the next `J`-point after `a`; and `a = λ` is
equivalent to the ordinary extension test at `(λ, enumOrd J (ω+1))`. -/
theorem additive_first_landmarks {R : Rows} {a b : O} (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    (∀ y ≤ b, ∀ x, R 1 x y ↔ canon (· ≤ 1) true 1 x y) ∧
      firstIncomingLimit ≤ a ∧ b < additiveOrderTwoReach ∧
      IsLeast (allEpsLevels (canon (· ≤ 1) true) ∩ Set.Ioi a) b ∧
      (a = firstIncomingLimit ↔ GlobalExtensionTest firstIncomingLimit
        (enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω))) :=
  ⟨fun y yb x => additive_agreement_to_target hR P y yb x,
    (first_additive_target_bounds hR P).1, (first_additive_target_bounds hR P).2.1,
    first_additive_target_isLeast hR P, first_source_eq_limit_iff hR P⟩

end R2AddFirst
end LogicUnity.CrossRepo
