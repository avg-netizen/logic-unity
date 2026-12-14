import LogicUnity.TrackA.ProofsLIN
import Proofs.III25.DyadicProjection
import Mathlib.Tactic

/-!
# LogicUnity.CrossRepo.LaverFBridge

Component 12 bridge: Qi's evaluator `f` versus Laver's `F`, through self-application.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-LAVER-F-BRIDGE-draft.md`.

All statements are about the abstract Dougherty–Jech embedding algebras of
`TrackA/Targets.lean` (`EmbeddingAlgebra`: left-distributive application `app`, action
`act` by strictly increasing maps, `crit (app a b) = act a (crit b)`,
`act (app a b) (act a x) = act a (act b x)`), about an abstract system of finite levels,
or about concrete finite Laver tables (checked by `decide`).

§1  Linedness calculus from self-application alone (Qi Lemmas 2.3, 2.4 = `aaab`).
§2  The generator's critical sequence is lined: `κ₀ + 2^n ≤ κ_{n+1}` in every embedding
    algebra on `ℕ` (so `F(n+1) ≥ 2^n` in the canonical algebra).  No element of an embedding
    algebra on `ℕ` acts as the successor map.
§3  Qi's first successor pattern `p₁` (rows (0,1,2)/1, (0,1,2,3)/1, (0,1,2,3,4)/2, m = 1):
    every realization inside an embedding algebra on `ℕ` has `θ₀ + 2^8 ≤ θ₄`
    (`f(p₁,1) = 8`), while action-only realizations (strictly increasing maps with the
    right critical points, no application) exist with `θᵢ = i`.  The growth is carried
    entirely by the application closure.
§4  Term-labelled patterns with level semantics (the minimal self-applicative extension):
    Qi's semantic order (Def. 2.28: last cardinal, then "last embedding is an application
    of the other's") lifted to terms is well-founded iff every term has a nonzero level.
    The well-foundedness on terms already known to have a level is unconditional; the
    content of `F` total is the totality of the level.  Instantiated with the actual Laver
    tables for every `n` (via `Proofs.III25.value`, `value_range`, `dyadic_projection`):
    `laver_wf_iff`, `laver_F_total_of_wf`.
§5  Concrete Laver tables `A_n`, `n ≤ 5`: LD, FLS, the critical-point law on the active
    support, and `F(0..3) = 0, 1, 2, 4`.
-/

namespace LogicUnity.CrossRepo.LaverFBridge

open LogicUnity.TrackA

/-! ## §1 Linedness calculus -/

section Calculus

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)

theorem linedC_lt_left : ∀ {m : ℕ} {c x y : α}, LinedC E c m x y → c < x
  | 0, _, _, _, ⟨h, _⟩ => h
  | _ + 1, _, _, _, ⟨_, hz, _⟩ => linedC_lt_left hz

/-- Applying `k` to every lining witness moves the whole lined triple along `k`
(Qi Lemma 2.8 on lined triples). -/
theorem linedC_transport (k : E.A) :
    ∀ {m : ℕ} {c x y : α}, LinedC E c m x y →
      LinedC E (E.act k c) m (E.act k x) (E.act k y)
  | 0, _, _, _, ⟨h, rfl⟩ => ⟨E.act_strictMono k h, rfl⟩
  | _ + 1, _, _, _, ⟨z, hz, a, hca, hac, haz⟩ =>
    ⟨E.act k z, linedC_transport k hz, E.app k a, by rw [E.crit_app, hca],
      by rw [E.act_app, hac], by rw [E.act_app, haz]⟩

/-- Concatenation of linings with the same base. -/
theorem linedC_append {c : α} {m : ℕ} :
    ∀ {m' : ℕ} {x y z : α}, LinedC E c m x y → LinedC E c m' y z →
      LinedC E c (m + m') x z
  | 0, _, _, _, h1, ⟨_, rfl⟩ => h1
  | _ + 1, _, _, _, h1, ⟨w, hw, a, ha⟩ => ⟨w, linedC_append h1 hw, a, ha⟩

/-- **Qi Lemma 2.3** (lined composition) in any embedding algebra: if `(t₁,t₂,t₃)` is
`m`-lined and `(t₂,t₃,t₄)` is `m'`-lined then `(t₁,t₂,t₄)` is `m·2^m'`-lined. -/
theorem lined_composition :
    ∀ (m' : ℕ) {m : ℕ} {t₁ t₂ t₃ t₄ : α},
      LinedC E t₁ m t₂ t₃ → LinedC E t₂ m' t₃ t₄ → LinedC E t₁ (m * 2 ^ m') t₂ t₄
  | 0, m, _, _, _, _, h1, ⟨_, rfl⟩ => by simpa using h1
  | m' + 1, m, t₁, t₂, t₃, t₄, h1, ⟨μ, hμ, l, hcl, hl2, hlμ⟩ => by
    have h12 : t₁ < t₂ := linedC_lt_left E h1
    have fix1 : E.act l t₁ = t₁ := E.crit_fix l t₁ (hcl ▸ h12)
    -- (t₁, t₂, μ) is m·2^m'-lined
    have A := lined_composition m' h1 hμ
    -- (t₁, μ, l t₃) is m-lined
    have B := linedC_transport E l h1
    rw [fix1, hl2] at B
    -- (μ, l t₃, t₄) is m'-lined
    have C := linedC_transport E l hμ
    rw [hl2, hlμ] at C
    have D := lined_composition m' B C
    have := linedC_append E A D
    simpa [pow_succ, mul_two, mul_add] using this

/-- **Qi Lemma `aaab`** (Lemma 2.4): an `m`-lined `(t₁,t₂,t₃)` and an embedding
`k : t₁ ↦ t₂ ↦ t₃ ↦ t₄` make `(t₁,t₂,t₄)` `m·2^m`-lined.  This is the zero-pattern clause
`f(zero, m) = m·2^m` of Qi's evaluator. -/
theorem lined_aaab {m : ℕ} {t₁ t₂ t₃ t₄ : α} (h : LinedC E t₁ m t₂ t₃) (k : E.A)
    (_hk : E.crit k = t₁) (k1 : E.act k t₁ = t₂) (k2 : E.act k t₂ = t₃)
    (k3 : E.act k t₃ = t₄) : LinedC E t₁ (m * 2 ^ m) t₂ t₄ := by
  have T := linedC_transport E k h
  rw [k1, k2, k3] at T
  exact lined_composition E m h T


/-- A row of a Qi pattern acted on by `b` with step length `ℓ`: `crit b = xs₀` and
`b(xsᵢ) = xs_{i+ℓ}` (Qi's notation `b : (ℓ) xs₀ ↦ xs₁ ↦ …`). -/
def RowActs (b : E.A) (xs : List α) (ℓ : ℕ) : Prop :=
  (∃ h : 0 < xs.length, E.crit b = xs[0]) ∧
    ∀ i (h : i + ℓ < xs.length), E.act b (xs[i]'(by omega)) = xs[i + ℓ]

/-- **Qi Lemma 2.8, for every row** (the semantic content of `ap`): if `b` acts as the row
`xs` with step `ℓ`, then `a·b` acts as the row `a[xs]` with the same step.  This is the only
law a pattern records about application; `ap(s,t,ℓ)` is this image written in the
pattern's own names, and is undefined exactly when some `a(xsᵢ)` has no name. -/
theorem rowActs_app {b : E.A} {xs : List α} {ℓ : ℕ} (h : RowActs E b xs ℓ) (a : E.A) :
    RowActs E (E.app a b) (xs.map (E.act a)) ℓ := by
  obtain ⟨⟨h0, hc⟩, hs⟩ := h
  refine ⟨⟨by simpa using h0, ?_⟩, ?_⟩
  · simp [E.crit_app, hc]
  · intro i hi
    simp only [List.getElem_map]
    rw [E.act_app, hs i (by simpa using hi)]

end Calculus

/-! ## §2 The generator's critical sequence -/

section Generator

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

/-- The critical sequence `κ₀ = crit j`, `κ_{i+1} = j(κᵢ)`. -/
def kappa : ℕ → α
  | 0 => E.crit j
  | i + 1 => E.act j (kappa i)

/-- The right-nested words `u₀ = j`, `u_{k+1} = j · u_k`. -/
def uWord : ℕ → E.A
  | 0 => j
  | k + 1 => E.app j (uWord k)

/-- `crit u_k = κ_k`: Laver's `F(k)` counts the critical points below `crit u_k`. -/
theorem crit_uWord : ∀ k, E.crit (uWord E j k) = kappa E j k
  | 0 => rfl
  | k + 1 => by rw [uWord, E.crit_app, crit_uWord k]; rfl

theorem kappa_lt_succ (i : ℕ) : kappa E j i < kappa E j (i + 1) := by
  induction i with
  | zero => exact E.crit_lt j
  | succ i ih => exact E.act_strictMono j ih

theorem kappa_strictMono : StrictMono (kappa E j) := strictMono_nat_of_lt_succ (kappa_lt_succ E j)

/-- Qi's simple lining witnesses `(j·j)^i (j)` (his Lemma 3.4, application only). -/
def wit : ℕ → E.A
  | 0 => j
  | i + 1 => E.app (E.app j j) (wit i)

theorem jj_fix0 : E.act (E.app j j) (kappa E j 0) = kappa E j 0 := by
  apply E.crit_fix
  rw [E.crit_app]
  exact E.crit_lt j

theorem jj_shift (i : ℕ) : E.act (E.app j j) (kappa E j (i + 1)) = kappa E j (i + 2) := by
  show E.act (E.app j j) (E.act j (kappa E j i)) = E.act j (E.act j (kappa E j i))
  rw [E.act_app]

theorem wit_spec : ∀ i, E.crit (wit E j i) = kappa E j 0 ∧
    E.act (wit E j i) (kappa E j 0) = kappa E j (i + 1) ∧
    E.act (wit E j i) (kappa E j (i + 1)) = kappa E j (i + 2)
  | 0 => ⟨rfl, rfl, rfl⟩
  | i + 1 => by
    obtain ⟨h1, h2, h3⟩ := wit_spec i
    refine ⟨?_, ?_, ?_⟩
    · show E.crit (E.app (E.app j j) (wit E j i)) = _
      rw [E.crit_app, h1, jj_fix0]
    · show E.act (E.app (E.app j j) (wit E j i)) (kappa E j 0) = _
      conv_lhs => rw [← jj_fix0 E j]
      rw [E.act_app, h2, jj_shift]
    · show E.act (E.app (E.app j j) (wit E j i)) (kappa E j (i + 2)) = _
      rw [← jj_shift E j i, E.act_app, h3, jj_shift]

/-- `(κ₀, κ₁, κ_{n+1})` is `n`-lined, using application only. -/
theorem kappa_lined : ∀ n, LinedC E (kappa E j 0) n (kappa E j 1) (kappa E j (n + 1))
  | 0 => ⟨kappa_lt_succ E j 0, rfl⟩
  | n + 1 => ⟨kappa E j (n + 1), kappa_lined n, wit E j n, wit_spec E j n⟩

/-- On any well-order: `[κ₀, κ_{n+1})` contains `2^n` critical points. -/
theorem kappa_many_crit (n : ℕ) :
    ∃ l : List α, l.length = 2 ^ n ∧ l.Pairwise (· < ·) ∧
      ∀ v ∈ l, kappa E j 0 ≤ v ∧ v < kappa E j (n + 1) ∧ ∃ b : E.A, E.crit b = v :=
  lin_crit E ⟨j, rfl⟩ (kappa_lined E j n)

end Generator

/-- In every embedding algebra on `ℕ`: `κ₀ + 2^n ≤ κ_{n+1}`.  In the canonical algebra
(`γ_k = k`, Dougherty–Jech §7) this reads `F(n+1) ≥ 2^n`. -/
theorem kappa_bound_nat (E : EmbeddingAlgebra ℕ) (j : E.A) (n : ℕ) :
    kappa E j 0 + 2 ^ n ≤ kappa E j (n + 1) :=
  lin_nat E (kappa_lined E j n)

/-- No element of an embedding algebra on `ℕ` acts as the successor map: the bare
critical-sequence pattern `0 ↦ 1 ↦ 2 ↦ 3` is realizable by a strictly increasing map but
not inside any self-applicative algebra. -/
theorem no_succ_element (E : EmbeddingAlgebra ℕ) (j : E.A) : ¬ ∀ x, E.act j x = x + 1 := by
  intro h
  have hb := kappa_bound_nat E j 2
  have k0 : E.crit j = 0 := by
    by_contra hne
    have := E.crit_fix j 0 (Nat.pos_of_ne_zero hne)
    rw [h] at this
    omega
  have : ∀ i, kappa E j i = i := by
    intro i
    induction i with
    | zero => exact k0
    | succ i ih => show E.act j (kappa E j i) = i + 1; rw [h, ih]
  rw [this, this] at hb
  norm_num at hb

/-! ## §3 Qi's first successor pattern -/

section SuccessorPattern

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)

/-- A realization of Qi's blp `p₁ = (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2` (base 1-lined
by the first row) inside an embedding algebra. -/
structure P1Realization where
  θ : Fin 5 → α
  j₁ : E.A
  j₂ : E.A
  j₃ : E.A
  r1 : E.crit j₁ = θ 0 ∧ E.act j₁ (θ 0) = θ 1 ∧ E.act j₁ (θ 1) = θ 2
  r2 : E.crit j₂ = θ 0 ∧ E.act j₂ (θ 0) = θ 1 ∧ E.act j₂ (θ 1) = θ 2 ∧ E.act j₂ (θ 2) = θ 3
  r3 : E.crit j₃ = θ 0 ∧ E.act j₃ (θ 0) = θ 2 ∧ E.act j₃ (θ 1) = θ 3 ∧ E.act j₃ (θ 2) = θ 4

variable {E}

/-- **Theorem 2.25 for `p₁`, m = 1**: `(θ₀, θ₁, θ₄)` is `8`-lined, `8 = f(p₁, 1)`.
The witnesses are built by application: `h = j₃·j₁ : θ₂ ↦ θ₃ ↦ θ₄` and
`k = h·j₂ : θ₀ ↦ θ₁ ↦ θ₃ ↦ θ₄`. -/
theorem P1Realization.lined8 (P : P1Realization E) :
    LinedC E (P.θ 0) 8 (P.θ 1) (P.θ 4) := by
  obtain ⟨c1, a1, b1⟩ := P.r1
  obtain ⟨c2, a2, b2, d2⟩ := P.r2
  obtain ⟨c3, a3, b3, d3⟩ := P.r3
  have h01 : P.θ 0 < P.θ 1 := by rw [← a1, ← c1]; exact E.crit_lt _
  have h12 : P.θ 1 < P.θ 2 := by
    have := E.act_strictMono P.j₁ h01
    rwa [a1, b1] at this
  -- (θ₀, θ₁, θ₂) 1-lined by j₁
  have L1 : LinedC E (P.θ 0) 1 (P.θ 1) (P.θ 2) := ⟨P.θ 1, ⟨h01, rfl⟩, P.j₁, c1, a1, b1⟩
  -- (θ₀, θ₁, θ₃) 2-lined
  have L2 := lined_aaab E L1 P.j₂ c2 a2 b2 d2
  -- h = j₃ · j₁
  set h := E.app P.j₃ P.j₁ with hh
  have ch : E.crit h = P.θ 2 := by rw [hh, E.crit_app, c1, a3]
  have h2 : E.act h (P.θ 2) = P.θ 3 := by rw [hh, ← a3, E.act_app, a1, b3]
  have h3 : E.act h (P.θ 3) = P.θ 4 := by rw [hh, ← b3, E.act_app, b1, d3]
  have hf0 : E.act h (P.θ 0) = P.θ 0 := E.crit_fix h _ (ch ▸ h01.trans h12)
  have hf1 : E.act h (P.θ 1) = P.θ 1 := E.crit_fix h _ (ch ▸ h12)
  -- k = h · j₂
  set k := E.app h P.j₂ with hk
  have ck : E.crit k = P.θ 0 := by rw [hk, E.crit_app, c2, hf0]
  have k0 : E.act k (P.θ 0) = P.θ 1 := by
    rw [hk, ← hf0, E.act_app, a2, hf1]
  have k1 : E.act k (P.θ 1) = P.θ 3 := by
    rw [hk, ← hf1, E.act_app, b2, h2]
  have k3 : E.act k (P.θ 3) = P.θ 4 := by
    rw [hk, ← h2, E.act_app, d2, h3]
  have L8 := lined_aaab E L2 k ck k0 k1 k3
  simpa using L8

/-- In an embedding algebra on `ℕ`, every realization of `p₁` spans `2^8` critical
points. -/
theorem P1Realization.span (E : EmbeddingAlgebra ℕ) (P : P1Realization E) :
    P.θ 0 + 256 ≤ P.θ 4 := by
  simpa using lin_nat E P.lined8

/-- Action-only realization of `p₁` (rows as strictly increasing maps with the right
critical points, no application operation): `θᵢ = i`, rows `succ, succ, (· + 2)`.
Its span is `4 < 256`, so Theorem 2.25 fails for pattern semantics without application. -/
theorem p1_bare_realization :
    let θ : Fin 5 → ℕ := fun i => i
    let f₁ : ℕ → ℕ := (· + 1)
    let f₃ : ℕ → ℕ := (· + 2)
    StrictMono f₁ ∧ StrictMono f₃ ∧
    (f₁ (θ 0) = θ 1 ∧ f₁ (θ 1) = θ 2 ∧ f₁ (θ 2) = θ 3) ∧
    (f₃ (θ 0) = θ 2 ∧ f₃ (θ 1) = θ 3 ∧ f₃ (θ 2) = θ 4) ∧
    (∀ x, x < θ 0 → f₁ x = x) ∧ θ 0 < f₁ (θ 0) ∧
    (∀ x, x < θ 0 → f₃ x = x) ∧ θ 0 < f₃ (θ 0) ∧
    θ 4 - θ 0 < 256 := by
  refine ⟨fun a b h => by simpa using h, fun a b h => by simpa using h, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ?_, by decide, ?_, by decide, by decide⟩ <;>
  · intro x hx; simp at hx

end SuccessorPattern

/-! ## §4 Term-labelled patterns with level semantics -/

/-- An abstract tower of finite left-distributive levels with a term algebra on top:
`val n t` is the value of the term `t` at level `n` (in `{0, …, 2^n − 1}`, `0` the identity),
`tab n` the level-`n` operation.  The Laver tables with one-generator terms are the
intended instance (Dougherty–Jech Thm 3.1, formula (3.2) = `fls`, Lemma 4.1 = `persist`). -/
structure LevelSystem where
  T : Type
  dot : T → T → T
  val : ℕ → T → ℕ
  tab : ℕ → ℕ → ℕ → ℕ
  val_dot : ∀ n a b, val n (dot a b) = tab n (val n a) (val n b)
  tab_zero : ∀ n y, y < 2 ^ n → tab n 0 y = y
  fls : ∀ n x y, x ≠ 0 → x < 2 ^ n → y < 2 ^ n → tab n x y = 0 ∨ x < tab n x y
  bound : ∀ n t, val n t < 2 ^ n
  persist : ∀ n t, val n t ≠ 0 → val (n + 1) t ≠ 0

namespace LevelSystem

variable (S : LevelSystem)

/-- Qi's semantic order (his Def. 2.28) on term-labelled patterns, read through their
last term: `x ≺ y` if `x` is nonzero at a level where `y` is still zero (smaller last
cardinal), or `x` and `y` have the same nonzero levels and `x = y · c` in the limit
(the last embedding of `x` is an application of that of `y`). -/
def Prec (x y : S.T) : Prop :=
  (∃ n, S.val n x ≠ 0 ∧ S.val n y = 0) ∨
  ((∀ n, S.val n x ≠ 0 ↔ S.val n y ≠ 0) ∧ ∃ c, ∀ n, S.val n x = S.val n (S.dot y c))

theorem zero_below {t : S.T} {n : ℕ} (h : S.val n t = 0) : ∀ k ≤ n, S.val k t = 0 := by
  intro k hk
  induction n with
  | zero => have : k = 0 := by omega
            subst this; exact h
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact ih (by_contra fun hne => (S.persist n t hne) h) (by omega)
    · have : k = n + 1 := by omega
      subst this; exact h

/-- A term that is zero at every level is `≺`-below itself. -/
theorem prec_self_of_zero {t : S.T} (h : ∀ n, S.val n t = 0) : S.Prec t t :=
  Or.inr ⟨fun _ => Iff.rfl, t, fun n => by
    rw [S.val_dot, h, S.tab_zero n 0 (Nat.two_pow_pos n)]⟩

/-- The measure used for well-foundedness: first nonzero level, then distance to `2^N`. -/
theorem prec_measure {x y : S.T} (hx : ∃ n, S.val n x ≠ 0) (hy : ∃ n, S.val n y ≠ 0)
    (h : S.Prec x y) :
    Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)
      (Nat.find hx, 2 ^ Nat.find hx - S.val (Nat.find hx) x)
      (Nat.find hy, 2 ^ Nat.find hy - S.val (Nat.find hy) y) := by
  rcases h with ⟨n, hxn, hyn⟩ | ⟨hsame, c, hc⟩
  · apply Prod.Lex.left
    have h1 : Nat.find hx ≤ n := Nat.find_min' hx hxn
    have h2 : n < Nat.find hy := by
      by_contra hle
      push Not at hle
      exact Nat.find_spec hy (S.zero_below hyn _ hle)
    omega
  · have heq : Nat.find hx = Nat.find hy := by
      apply le_antisymm
      · exact Nat.find_min' hx ((hsame _).2 (Nat.find_spec hy))
      · exact Nat.find_min' hy ((hsame _).1 (Nat.find_spec hx))
    rw [heq]
    apply Prod.Lex.right
    set N := Nat.find hy
    have hyN : S.val N y ≠ 0 := Nat.find_spec hy
    have hxN : S.val N x ≠ 0 := (hsame N).2 hyN
    have hlt : S.val N y < S.val N x := by
      rw [hc N, S.val_dot] at hxN ⊢
      rcases S.fls N _ (S.val N c) hyN (S.bound N y) (S.bound N c) with h0 | hgt
      · exact absurd h0 hxN
      · exact hgt
    have hb := S.bound N x
    omega

/-- On the terms already known to have a nonzero level the order is well-founded,
unconditionally (finite Laver–Steel, lemma FLS of A-R04). -/
theorem wf_on_leveled :
    WellFounded (fun x y : {t : S.T // ∃ n, S.val n t ≠ 0} => S.Prec x.1 y.1) := by
  have wf : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  exact Subrelation.wf (fun {x y} h => S.prec_measure x.2 y.2 h)
    (InvImage.wf (fun x : {t : S.T // ∃ n, S.val n t ≠ 0} =>
      (Nat.find x.2, 2 ^ Nat.find x.2 - S.val (Nat.find x.2) x.1)) wf)

/-- **Bridge theorem.** Rank existence for term-labelled patterns under Qi's semantic order
is equivalent to every term having a nonzero level.  For the Laver tables the right side is
Dougherty–Jech Theorem 4.4(vi), equivalent (their (vii)) to `∀ k ∃ n, [u_k]_n ≠ 0`, i.e. to
the totality of Laver's `F`. -/
theorem wf_iff_all_leveled : WellFounded S.Prec ↔ ∀ t, ∃ n, S.val n t ≠ 0 := by
  constructor
  · intro wf t
    by_contra h
    push Not at h
    exact (wf.irrefl).irrefl t (S.prec_self_of_zero h)
  · intro hall
    have := S.wf_on_leveled
    refine ⟨fun t => ?_⟩
    have key : ∀ x : {t : S.T // ∃ n, S.val n t ≠ 0}, Acc S.Prec x.1 := by
      intro x
      induction x using this.induction with
      | _ x ih =>
        constructor
        intro y hy
        exact ih ⟨y, hall y⟩ hy
    exact key ⟨t, hall t⟩

/-- In particular, for the right-nested words `u₀ = g`, `u_{k+1} = g·u_k` over any term
`g`, well-foundedness of `≺` gives `∀ k ∃ n, val n (u k) ≠ 0`. -/
def uTerm (g : S.T) : ℕ → S.T
  | 0 => g
  | k + 1 => S.dot g (uTerm g k)

theorem F_total_of_wf (wf : WellFounded S.Prec) (g : S.T) :
    ∀ k, ∃ n, S.val n (S.uTerm g k) ≠ 0 :=
  fun k => (S.wf_iff_all_leveled.1 wf) (S.uTerm g k)

end LevelSystem

/-! ### The Laver-table instance, for every level

Built on the general Laver tables of `Proofs.III25` (logic-lineages): `value (2^n)` on
`{1, …, 2^n}` with `2^n` the identity, `value_range` (formula (3.2′)) and
`dyadic_projection` (reduction mod `2^n` is a homomorphism, Prop. 3.2(c)).  Left
distributivity is not used. -/


section LaverInstance

/-- One-generator terms. -/
inductive LTerm
  | gen
  | dot (a b : LTerm)

/-- `[t]_n` on `{1, …, 2^n}` (`2^n` is the identity). -/
def evalL (n : ℕ) : LTerm → ℕ
  | .gen => 1
  | .dot a b => Proofs.III25.value (2 ^ n) (evalL n a) (evalL n b)

theorem evalL_range (n : ℕ) : ∀ t, 0 < evalL n t ∧ evalL n t ≤ 2 ^ n
  | .gen => ⟨Nat.one_pos, Nat.one_le_two_pow⟩
  | .dot a b => by
    obtain ⟨h1, h2⟩ := evalL_range n a
    obtain ⟨h3, h4⟩ := evalL_range n b
    have := Proofs.III25.value_range h1 h2 h3 h4
    exact ⟨this.1, this.2.1⟩

theorem evalL_proj (n : ℕ) :
    ∀ t, Proofs.III25.PositiveResidue (2 ^ n) (evalL (n + 1) t) = evalL n t
  | .gen => Proofs.III25.positiveResidue_identity Nat.one_pos Nat.one_le_two_pow
  | .dot a b => by
    have hom := Proofs.III25.dyadic_projection (N := 2 ^ (n + 1)) n
      (pow_dvd_pow 2 (Nat.le_succ n))
    obtain ⟨h1, h2⟩ := evalL_range (n + 1) a
    obtain ⟨h3, h4⟩ := evalL_range (n + 1) b
    show Proofs.III25.PositiveResidue (2 ^ n)
        (Proofs.III25.value (2 ^ (n + 1)) (evalL (n + 1) a) (evalL (n + 1) b)) = _
    rw [hom _ _ h1 h2 h3 h4, evalL_proj n a, evalL_proj n b]
    rfl

/-- `0` (the identity in Dougherty–Jech's `{0, …, 2^n − 1}`) back to `2^n`. -/
def unz (n x : ℕ) : ℕ := if x = 0 then 2 ^ n else x

theorem unz_mod {n x : ℕ} (h0 : 0 < x) (h : x ≤ 2 ^ n) : unz n (x % 2 ^ n) = x := by
  unfold unz
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt, if_neg (by omega)]
  · subst heq; simp

theorem unz_range {n y : ℕ} (hy : y < 2 ^ n) : 0 < unz n y ∧ unz n y ≤ 2 ^ n := by
  unfold unz; split_ifs with h
  · exact ⟨Nat.two_pow_pos n, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h, hy.le⟩

theorem mod_unz {n y : ℕ} (hy : y < 2 ^ n) : unz n y % 2 ^ n = y := by
  unfold unz; split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt hy

/-- The Laver tables `A_n` with one-generator terms, as a `LevelSystem`. -/
def laverLevels : LevelSystem where
  T := LTerm
  dot := .dot
  val n t := evalL n t % 2 ^ n
  tab n x y := Proofs.III25.value (2 ^ n) (unz n x) (unz n y) % 2 ^ n
  val_dot n a b := by
    obtain ⟨h1, h2⟩ := evalL_range n a
    obtain ⟨h3, h4⟩ := evalL_range n b
    show evalL n (.dot a b) % 2 ^ n = _
    rw [unz_mod h1 h2, unz_mod h3 h4]
    rfl
  tab_zero n y hy := by
    obtain ⟨h1, h2⟩ := unz_range hy
    show Proofs.III25.value (2 ^ n) (unz n 0) (unz n y) % 2 ^ n = y
    have : unz n 0 = 2 ^ n := by simp [unz]
    rw [this, (Proofs.III25.value_source (2 ^ n)).top h1 h2, mod_unz hy]
  fls n x y hx hxN hyN := by
    obtain ⟨h1, h2⟩ := unz_range hyN
    have ux : unz n x = x := by simp [unz, hx]
    rw [ux]
    have r := Proofs.III25.value_range (Nat.pos_of_ne_zero hx) hxN.le h1 h2
    have hgt := r.2.2 hxN
    rcases lt_or_eq_of_le r.2.1 with hlt | heq
    · right; rw [Nat.mod_eq_of_lt hlt]; exact hgt
    · left; rw [heq, Nat.mod_self]
  bound n t := Nat.mod_lt _ (Nat.two_pow_pos n)
  persist n t h := by
    intro h'
    apply h
    obtain ⟨h1, h2⟩ := evalL_range (n + 1) t
    have top : evalL (n + 1) t = 2 ^ (n + 1) := by
      rcases lt_or_eq_of_le h2 with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h'; omega
      · exact heq
    have := evalL_proj n t
    rw [top] at this
    have e : Proofs.III25.PositiveResidue (2 ^ n) (2 ^ (n + 1)) = 2 ^ n := by
      unfold Proofs.III25.PositiveResidue
      have p := Nat.two_pow_pos n
      have : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n * 1 := by rw [pow_succ]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    show evalL n t % 2 ^ n = 0
    rw [← this, e, Nat.mod_self]

theorem laver_val_ne_zero {n : ℕ} {t : LTerm} :
    laverLevels.val n t ≠ 0 ↔ evalL n t ≠ 2 ^ n := by
  obtain ⟨h1, h2⟩ := evalL_range n t
  show evalL n t % 2 ^ n ≠ 0 ↔ _
  rcases lt_or_eq_of_le h2 with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [heq, Nat.mod_self]; simp

/-- **Bridge theorem for the Laver tables.**  Qi's semantic order on one-generator terms
(`LevelSystem.Prec`, read in the actual tables `A_n`, all `n`) is well-founded iff every
term is nonzero in some `A_n` — Dougherty–Jech Theorem 4.4(vi), equivalent to `A_∞` free. -/
theorem laver_wf_iff :
    WellFounded laverLevels.Prec ↔ ∀ t : LTerm, ∃ n, evalL n t ≠ 2 ^ n := by
  rw [laverLevels.wf_iff_all_leveled]
  exact forall_congr' fun t => exists_congr fun n => laver_val_ne_zero

/-- `u₀ = 1`, `u_{k+1} = 1 · u_k`. -/
def uL : ℕ → LTerm
  | 0 => .gen
  | k + 1 => .dot .gen (uL k)

/-- Rank existence for the term-labelled patterns gives the totality of Laver's `F`:
`∀ k ∃ n, [u_k]_n ≠ 0` (Dougherty–Jech 4.4(vii)). -/
theorem laver_F_total_of_wf (wf : WellFounded laverLevels.Prec) :
    ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n :=
  fun k => laver_wf_iff.1 wf (uL k)

end LaverInstance

/-! ## §5 Concrete finite Laver tables -/

/-- Row `a` of `A_n` on `{1,…,N}` (`N = 2^n`), from the rows `a+1, …, N` already built
(`acc` lists them from `a+1` upward). -/
def buildRow (N a : ℕ) (acc : List (List ℕ)) : List ℕ :=
  ((List.range N).foldl
    (fun vs _ => match vs with
      | [] => [a + 1]
      | v :: _ => ((acc.getD (v - a - 1) []).getD a 0) :: vs) []).reverse

/-- The Laver table `A_n`, rows `1, …, 2^n` in order; entry `(a, b)` at `[a-1][b-1]`. -/
def laverRows (n : ℕ) : List (List ℕ) :=
  let N := 2 ^ n
  (List.range (N - 1)).foldl (fun acc i => buildRow N (N - 1 - i) acc :: acc)
    [List.range' 1 N]

def star (R : List (List ℕ)) (a b : ℕ) : ℕ := (R.getD (a - 1) []).getD (b - 1) 0

/-- `ν₂`, bounded by `n`. -/
def v2 (n x : ℕ) : ℕ := ((List.range n).filter (fun k => x % 2 ^ (k + 1) ≠ 0)).headD n

/-- Decided action of `a` on critical point `k` in `A_n` (`n` = undecided). -/
def actT (n : ℕ) (R : List (List ℕ)) (a k : ℕ) : ℕ :=
  let v := star R a (2 ^ k)
  if v = 2 ^ n then n else v2 n v

def allLD (n : ℕ) : Bool :=
  let R := laverRows n
  let N := 2 ^ n
  (List.range' 1 N).all fun a => (List.range' 1 N).all fun b => (List.range' 1 N).all fun c =>
    star R a (star R b c) == star R (star R a b) (star R a c)

def allFLS (n : ℕ) : Bool :=
  let R := laverRows n
  let N := 2 ^ n
  (List.range' 1 (N - 1)).all fun a => (List.range' 1 N).all fun b =>
    star R a b == N || decide (a < star R a b)

/-- `a·1 = a+1` (mod `2^n`) and the critical-point law on the active support:
`a·b = 0 ↔ a(cr b)` undecided, and otherwise `cr(a·b) = a(cr b)`. -/
def allCritLaw (n : ℕ) : Bool :=
  let R := laverRows n
  let N := 2 ^ n
  (List.range' 1 (N - 1)).all fun a =>
    star R a 1 == a + 1 &&
    (List.range' 1 (N - 1)).all fun b =>
      let ab := star R a b
      let img := actT n R a (v2 n b)
      if ab = N then img == n else img == v2 n ab

set_option maxRecDepth 200000 in
theorem laver_LD_le4 : allLD 0 ∧ allLD 1 ∧ allLD 2 ∧ allLD 3 ∧ allLD 4 := by decide +kernel
set_option maxRecDepth 200000 in
theorem laver_FLS_le5 : allFLS 1 ∧ allFLS 2 ∧ allFLS 3 ∧ allFLS 4 ∧ allFLS 5 := by decide +kernel
set_option maxRecDepth 200000 in
theorem laver_critLaw_le5 :
    allCritLaw 1 ∧ allCritLaw 2 ∧ allCritLaw 3 ∧ allCritLaw 4 ∧ allCritLaw 5 := by decide +kernel

/-- `[u_k]_n` with `u₀ = 1`, `u_{k+1} = 1·u_k`. -/
def uVal (n k : ℕ) : ℕ :=
  let R := laverRows n
  (List.range k).foldl (fun x _ => star R 1 x) 1

set_option maxRecDepth 200000 in
/-- `F(0) = 0, F(1) = 1, F(2) = 2, F(3) = 4`: `[u_k]_m = 2^m` (the identity) at
`m = F(k)`, and `≠ 2^m` at `m = F(k) + 1`. -/
theorem F_small :
    uVal 0 0 = 1 ∧ uVal 1 0 ≠ 2 ∧
    uVal 1 1 = 2 ∧ uVal 2 1 ≠ 4 ∧
    uVal 2 2 = 4 ∧ uVal 3 2 ≠ 8 ∧
    uVal 3 3 = 8 ∧ uVal 4 3 = 16 ∧ uVal 5 3 ≠ 32 := by decide +kernel

end LogicUnity.CrossRepo.LaverFBridge

#print axioms LogicUnity.CrossRepo.LaverFBridge.lined_composition
#print axioms LogicUnity.CrossRepo.LaverFBridge.lined_aaab
#print axioms LogicUnity.CrossRepo.LaverFBridge.rowActs_app
#print axioms LogicUnity.CrossRepo.LaverFBridge.kappa_lined
#print axioms LogicUnity.CrossRepo.LaverFBridge.kappa_bound_nat
#print axioms LogicUnity.CrossRepo.LaverFBridge.no_succ_element
#print axioms LogicUnity.CrossRepo.LaverFBridge.P1Realization.lined8
#print axioms LogicUnity.CrossRepo.LaverFBridge.P1Realization.span
#print axioms LogicUnity.CrossRepo.LaverFBridge.p1_bare_realization
#print axioms LogicUnity.CrossRepo.LaverFBridge.LevelSystem.wf_on_leveled
#print axioms LogicUnity.CrossRepo.LaverFBridge.LevelSystem.wf_iff_all_leveled
#print axioms LogicUnity.CrossRepo.LaverFBridge.LevelSystem.F_total_of_wf
#print axioms LogicUnity.CrossRepo.LaverFBridge.laver_wf_iff
#print axioms LogicUnity.CrossRepo.LaverFBridge.laver_F_total_of_wf
#print axioms LogicUnity.CrossRepo.LaverFBridge.laver_LD_le4
#print axioms LogicUnity.CrossRepo.LaverFBridge.laver_FLS_le5
#print axioms LogicUnity.CrossRepo.LaverFBridge.laver_critLaw_le5
#print axioms LogicUnity.CrossRepo.LaverFBridge.F_small
