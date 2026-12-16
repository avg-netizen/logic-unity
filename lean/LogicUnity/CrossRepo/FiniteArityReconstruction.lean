import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.FinCases

/-!
# Component 2: The Finite-Arity Embedding Reconstruction Threshold (Theorems A, B, C, and D)

Formalizes the finite-arity powerset-map reconstruction threshold of I-1 Component 2
(`I1-FRONTIER.md` Component 2; `logic-lineages` A R10 / `opus-wind-down-review-2026-11-18.md`):

- **Lemma B0 & Theorem B**: Every arity-`N` API (`N ≥ 3`) satisfies relation-algebra composition
  `(T7)`; every binary API with `(T7)` extends uniquely via a pairing bijection `p : κ² ≃ κ` to
  an all-arity API `J^c` satisfying `(T1)–(T6)` at all finite arities `n ≥ 1`; every arity-`N`
  API (`N ≥ 3`) agrees literally with `J^c` at all arities `1 ≤ n < N`.
- **Theorem A**: Arity 2 never suffices — duplicating the seed `κ` via `κ < κ* < κ + 1` and
  placing `U ⊗ U` on `(κ, κ*)` yields a binary API `(J'₁, J'₂)` satisfying `(T1)–(T6)` at arity 2
  whose unary map `J'₁` is not the unary part of any `(T7)`-binary / all-arity API (by ordinal
  parity), which violates `(T7)` on the predecessor graph `P_r`, and has no arity-3 extension.
- **Theorem C**: Exact top-arity criterion for `N ≥ 3` — (i) an independent `N`-tuple with
  non-`(N - 1)`-generated type yields a non-extendable arity-`N` API agreeing with `J` below `N`;
  (ii) any top-arity disagreement lives on a non-`(N - 1)`-generated type with no entry in the
  hull of `≤ N - 2` other entries.
- **Theorem D**: For a normal (`κ`-complete, diagonal-intersection-closed) ultrafilter `U` on `κ`,
  Rowbottom's partition theorem and Erdős–Rado canonicalization (`CANON`) hold on `U`, every
  pushforward `F_* U^m` (`N ≥ 3`) is `2`-generated (hence `(N - 1)`-generated), and under the
  explicit `[KUNEN-LU]` Rudin–Keisler hypothesis every arity-`N` API (`N ≥ 3`) is genuine at its
  top arity `N` and extends to all arities.
-/

namespace LogicUnity.CrossRepo.FiniteArityReconstruction

open Classical Set Filter Ordinal
open scoped Ordinal

abbrev O := Ordinal.{0}
abbrev Dom (α : O) := Set.Iio α

/-! ### Section 1: Pullbacks, projections, binary relation algebra, and `ArityAPI` -/

/-- Pullback of an `n`-ary relation along `σ : Fin n → Fin m`. -/
def pullback {α : Type*} {n m : ℕ} (σ : Fin n → Fin m) (X : Set (Fin n → α)) :
    Set (Fin m → α) :=
  {v | v ∘ σ ∈ X}

/-- Existential projection dropping the last coordinate (`Fin.last n`). -/
def proj {α : Type*} {n : ℕ} (X : Set (Fin (n + 1) → α)) : Set (Fin n → α) :=
  {v | ∃ x : α, Fin.snoc v x ∈ X}

/-- Equality relation on `Fin 2 → α`. -/
def relId (α : Type*) : Set (Fin 2 → α) := {v | v 0 = v 1}

/-- Strict order relation on `Fin 2 → α`. -/
def relLt (α : Type*) [LT α] : Set (Fin 2 → α) := {v | v 0 < v 1}

/-- Relational composition `R ; S` on `Fin 2 → α`. -/
def relComp {α : Type*} (R S : Set (Fin 2 → α)) : Set (Fin 2 → α) :=
  {v | ∃ y : α, ![v 0, y] ∈ R ∧ ![y, v 1] ∈ S}

/-- Relational transpose `R˘` on `Fin 2 → α`. -/
def relTransp {α : Type*} (R : Set (Fin 2 → α)) : Set (Fin 2 → α) :=
  {v | ![v 1, v 0] ∈ R}

/-- Diagonal `Δ_Y` on `Fin 2 → α`. -/
def relDiag {α : Type*} (Y : Set α) : Set (Fin 2 → α) :=
  {v | v 0 = v 1 ∧ v 0 ∈ Y}

/-- Graph `{(x, h x)}` of a function `h : α → α`. -/
def relGraph {α : Type*} (h : α → α) : Set (Fin 2 → α) :=
  {v | v 1 = h (v 0)}

/-- Helper: any `v : Fin 2 → α` equals `![v 0, v 1]`. -/
theorem fin2_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

/-- Helper: any `v : Fin 1 → α` equals `![v 0]`. -/
theorem fin1_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] := by
  ext i; fin_cases i; rfl

/-- An arity-`N` API (`1 ≤ N ≤ ∞`) of powerset maps `J_n : P(κⁿ) → P(λⁿ)` satisfying `(T1)–(T6)`. -/
structure ArityAPI (κ lam : O) (N : ℕ∞) where
  map : (n : ℕ) → 1 ≤ n → (n : ℕ∞) ≤ N → Set (Fin n → Dom κ) → Set (Fin n → Dom lam)
  map_univ : ∀ (n : ℕ) (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N), map n hn hN Set.univ = Set.univ
  map_inter : ∀ (n : ℕ) (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) X Y,
    map n hn hN (X ∩ Y) = map n hn hN X ∩ map n hn hN Y
  map_compl : ∀ (n : ℕ) (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) X,
    map n hn hN Xᶜ = (map n hn hN X)ᶜ
  map_pullback : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hNn : (n : ℕ∞) ≤ N) (hNm : (m : ℕ∞) ≤ N)
    (σ : Fin n → Fin m) (X : Set (Fin n → Dom κ)),
    map m hm hNm (pullback σ X) = pullback σ (map n hn hNn X)
  map_eq : ∀ (h2 : (2 : ℕ∞) ≤ N), map 2 (by omega) h2 (relId (Dom κ)) = relId (Dom lam)
  map_proj : ∀ (n : ℕ) (hn : 1 ≤ n) (hN : ((n + 1 : ℕ) : ℕ∞) ≤ N) (X : Set (Fin (n + 1) → Dom κ)),
    map n hn (le_trans (by exact_mod_cast Nat.le_succ n) hN) (proj X) =
      proj (map (n + 1) (by omega) hN X)
  map_lt : ∀ (h2 : (2 : ℕ∞) ≤ N), map 2 (by omega) h2 (relLt (Dom κ)) = relLt (Dom lam)
  map_init : ∀ (h1 : (1 : ℕ∞) ≤ N) (β : Dom κ),
    map 1 le_rfl h1 {v | v 0 < β} = {w | (w 0).val < β.val}

abbrev BinaryAPI (κ lam : O) := ArityAPI κ lam 2
abbrev AllArityAPI (κ lam : O) := ArityAPI κ lam ⊤

/-- Composition law `(T7)` for binary relations. -/
def SatisfiesT7 {κ lam : O} {N : ℕ∞} (J : ArityAPI κ lam N) (h2 : (2 : ℕ∞) ≤ N) : Prop :=
  ∀ R S : Set (Fin 2 → Dom κ),
    J.map 2 (by omega) h2 (relComp R S) =
      relComp (J.map 2 (by omega) h2 R) (J.map 2 (by omega) h2 S)

namespace ArityAPI

variable {κ lam : O} {N : ℕ∞} (J : ArityAPI κ lam N)

theorem map_empty {n : ℕ} (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) :
    J.map n hn hN ∅ = ∅ := by
  have h := J.map_compl n hn hN Set.univ
  rw [compl_univ, J.map_univ, compl_univ] at h
  exact h

theorem map_union {n : ℕ} (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) (X Y : Set (Fin n → Dom κ)) :
    J.map n hn hN (X ∪ Y) = J.map n hn hN X ∪ J.map n hn hN Y := by
  rw [← compl_compl (X ∪ Y), compl_union, J.map_compl, J.map_inter, J.map_compl, J.map_compl,
    compl_inter, compl_compl, compl_compl]

theorem map_mono {n : ℕ} (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) {X Y : Set (Fin n → Dom κ)}
    (hXY : X ⊆ Y) : J.map n hn hN X ⊆ J.map n hn hN Y := by
  intro w hw
  have h : X ∩ Y = X := inter_eq_left.mpr hXY
  have := J.map_inter n hn hN X Y
  rw [h] at this
  rw [this] at hw
  exact hw.2

theorem map_sdiff {n : ℕ} (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) (X Y : Set (Fin n → Dom κ)) :
    J.map n hn hN (X \ Y) = J.map n hn hN X \ J.map n hn hN Y := by
  rw [sdiff_eq, J.map_inter, J.map_compl, ← sdiff_eq]

/-- Unary map on `Set (Dom κ)` induced by `J.map 1`. -/
def map1 (h1 : (1 : ℕ∞) ≤ N) (Y : Set (Dom κ)) : Set (Dom lam) :=
  {a | ![a] ∈ J.map 1 le_rfl h1 {v | v 0 ∈ Y}}

theorem mem_map1_iff (h1 : (1 : ℕ∞) ≤ N) (Y : Set (Dom κ)) (a : Dom lam) :
    a ∈ J.map1 h1 Y ↔ ![a] ∈ J.map 1 le_rfl h1 {v | v 0 ∈ Y} := Iff.rfl

theorem map1_univ (h1 : (1 : ℕ∞) ≤ N) : J.map1 h1 Set.univ = Set.univ := by
  ext a; simp [map1, J.map_univ]

theorem map1_empty (h1 : (1 : ℕ∞) ≤ N) : J.map1 h1 ∅ = ∅ := by
  ext a; simp [map1, J.map_empty]

theorem map1_inter (h1 : (1 : ℕ∞) ≤ N) (X Y : Set (Dom κ)) :
    J.map1 h1 (X ∩ Y) = J.map1 h1 X ∩ J.map1 h1 Y := by
  ext a
  change ![a] ∈ J.map 1 le_rfl h1 ({v | v 0 ∈ X} ∩ {v | v 0 ∈ Y}) ↔ _
  rw [J.map_inter]; rfl

theorem map1_compl (h1 : (1 : ℕ∞) ≤ N) (X : Set (Dom κ)) :
    J.map1 h1 Xᶜ = (J.map1 h1 X)ᶜ := by
  ext a
  change ![a] ∈ J.map 1 le_rfl h1 ({v | v 0 ∈ X})ᶜ ↔ _
  rw [J.map_compl]; rfl

theorem map1_mono (h1 : (1 : ℕ∞) ≤ N) {X Y : Set (Dom κ)} (h : X ⊆ Y) :
    J.map1 h1 X ⊆ J.map1 h1 Y :=
  fun _ ha => J.map_mono le_rfl h1 (fun _ hv => h hv) ha

theorem map_transp (h2 : (2 : ℕ∞) ≤ N) (R : Set (Fin 2 → Dom κ)) :
    J.map 2 (by omega) h2 (relTransp R) = relTransp (J.map 2 (by omega) h2 R) := by
  let swap : Fin 2 → Fin 2 := ![1, 0]
  have hR : relTransp R = pullback swap R := by
    ext v
    have hcomp : v ∘ swap = ![v 1, v 0] := by ext i; fin_cases i <;> rfl
    simp [relTransp, pullback, hcomp]
  have hL : relTransp (J.map 2 (by omega) h2 R) = pullback swap (J.map 2 (by omega) h2 R) := by
    ext v
    have hcomp : v ∘ swap = ![v 1, v 0] := by ext i; fin_cases i <;> rfl
    simp [relTransp, pullback, hcomp]
  rw [hR, hL, J.map_pullback]

/-- Induced `n`-type ultrafilter `U^J_s` at `s : Fin n → Dom lam`. -/
def typeOf {n : ℕ} (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N) (s : Fin n → Dom lam) :
    Ultrafilter (Fin n → Dom κ) :=
  Ultrafilter.ofComplNotMemIff
    { sets := {X | s ∈ J.map n hn hN X}
      univ_sets := by simp [J.map_univ]
      sets_of_superset := fun hx hxy => J.map_mono hn hN hxy hx
      inter_sets := fun hx hy => by
        change s ∈ J.map n hn hN (_ ∩ _)
        rw [J.map_inter]; exact ⟨hx, hy⟩ }
    (fun X => by
      change s ∉ J.map n hn hN Xᶜ ↔ s ∈ J.map n hn hN X
      rw [J.map_compl]; simp)

theorem mem_typeOf_iff {n : ℕ} (hn : 1 ≤ n) (hN : (n : ℕ∞) ≤ N)
    (s : Fin n → Dom lam) (X : Set (Fin n → Dom κ)) :
    X ∈ J.typeOf hn hN s ↔ s ∈ J.map n hn hN X := Iff.rfl

/-- Restrict an arity-`M` API to a smaller arity `N ≤ M`. -/
def restrict {M : ℕ∞} (J : ArityAPI κ lam M) (hNM : N ≤ M) : ArityAPI κ lam N where
  map n hn hN := J.map n hn (le_trans hN hNM)
  map_univ n hn hN := J.map_univ n hn (le_trans hN hNM)
  map_inter n hn hN := J.map_inter n hn (le_trans hN hNM)
  map_compl n hn hN := J.map_compl n hn (le_trans hN hNM)
  map_pullback n m hn hm hNn hNm := J.map_pullback n m hn hm (le_trans hNn hNM) (le_trans hNm hNM)
  map_eq h2 := J.map_eq (le_trans h2 hNM)
  map_proj n hn hN := J.map_proj n hn (le_trans hN hNM)
  map_lt h2 := J.map_lt (le_trans h2 hNM)
  map_init h1 := J.map_init (le_trans h1 hNM)

/-! ### Section 2: Lemma B0 & Theorem B (Arity-3 Reconstruction & Uniqueness Below Top Arity) -/

/-- **Lemma B0**: Every `ArityAPI` of arity `N ≥ 3` satisfies relation-algebra composition `(T7)`. -/
theorem arity_ge_three_satisfies_T7 (h3 : (3 : ℕ∞) ≤ N) :
    SatisfiesT7 J (le_trans (by exact_mod_cast (show 2 ≤ 3 by omega)) h3) := by
  intro R S
  have h2 : (2 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 2 ≤ 3 by omega)) h3
  let α : Fin 2 → Fin 3 := ![0, 2]
  let β : Fin 2 → Fin 3 := ![2, 1]
  have hcomp_eq : ∀ {γ : Type 1} (A B : Set (Fin 2 → γ)),
      relComp A B = proj (pullback α A ∩ pullback β B) := by
    intro γ A B
    ext v
    simp only [relComp, proj, pullback, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨y, hR, hS⟩
      refine ⟨y, ?_, ?_⟩
      · have : Fin.snoc v y ∘ α = ![v 0, y] := by
          ext i; fin_cases i <;> simp [α, Fin.snoc]
        rwa [this]
      · have : Fin.snoc v y ∘ β = ![y, v 1] := by
          ext i; fin_cases i <;> simp [β, Fin.snoc]
        rwa [this]
    · rintro ⟨y, hR, hS⟩
      refine ⟨y, ?_, ?_⟩
      · have : Fin.snoc v y ∘ α = ![v 0, y] := by
          ext i; fin_cases i <;> simp [α, Fin.snoc]
        rwa [← this]
      · have : Fin.snoc v y ∘ β = ![y, v 1] := by
          ext i; fin_cases i <;> simp [β, Fin.snoc]
        rwa [← this]
  rw [hcomp_eq R S, hcomp_eq (J.map 2 (by omega) h2 R) (J.map 2 (by omega) h2 S)]
  rw [J.map_proj 2 (by omega) h3, J.map_inter, J.map_pullback, J.map_pullback]

/-- Diagonal transfer: `J₂(Δ_Y) = Δ_{J₁(Y)}`. -/
theorem map_diag (h2 : (2 : ℕ∞) ≤ N) (Y : Set (Dom κ)) :
    J.map 2 (by omega) h2 (relDiag Y) = relDiag (J.map1 (le_trans (by decide) h2) Y) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by decide) h2
  let c0 : Fin 1 → Fin 2 := ![0]
  have hL : relDiag Y = relId (Dom κ) ∩ pullback c0 {v | v 0 ∈ Y} := by
    ext v; simp [relDiag, relId, pullback, c0]
  have hR : relDiag (J.map1 h1 Y) =
      relId (Dom lam) ∩ pullback c0 (J.map 1 le_rfl h1 {v | v 0 ∈ Y}) := by
    ext w
    have hcomp : w ∘ c0 = ![w 0] := by ext i; fin_cases i; rfl
    simp [relDiag, relId, pullback, map1, hcomp]
  rw [hL, hR, J.map_inter, J.map_eq h2, J.map_pullback]

/-- Under `(T7)`, the image of the graph of any function `h : Dom κ → Dom κ` is the graph of
a unique total function `Dom lam → Dom lam`. -/
theorem graph_functional (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ) :
    ∀ a : Dom lam, ∃! b : Dom lam, ![a, b] ∈ J.map 2 (by omega) h2 (relGraph h) := by
  let H := relGraph h
  have htot : relId (Dom κ) ⊆ relComp H (relTransp H) := by
    intro v hv
    refine ⟨h (v 0), ?_, ?_⟩
    · simp [H, relGraph]
    · simp [H, relTransp, relGraph, show v 0 = v 1 from hv]
  have hfun : relComp (relTransp H) H ⊆ relId (Dom κ) := by
    intro v ⟨y, hy1, hy2⟩
    simp only [H, relTransp, relGraph, mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hy1 hy2
    show v 0 = v 1
    rw [hy1, hy2]
  have htot' : relId (Dom lam) ⊆
      relComp (J.map 2 (by omega) h2 H) (relTransp (J.map 2 (by omega) h2 H)) := by
    rw [← J.map_eq h2, ← J.map_transp h2, ← hT7]
    exact J.map_mono (n := 2) (by omega) h2 htot
  have hfun' : relComp (relTransp (J.map 2 (by omega) h2 H)) (J.map 2 (by omega) h2 H) ⊆
      relId (Dom lam) := by
    rw [← J.map_eq h2, ← J.map_transp h2, ← hT7]
    exact J.map_mono (n := 2) (by omega) h2 hfun
  intro a
  have ha : ![a, a] ∈ relId (Dom lam) := rfl
  obtain ⟨b, hb, _⟩ := htot' ha
  refine ⟨b, hb, fun b' hb' => ?_⟩
  have hcomp : ![b', b] ∈ relComp (relTransp (J.map 2 (by omega) h2 H)) (J.map 2 (by omega) h2 H) :=
    ⟨a, hb', hb⟩
  exact hfun' hcomp

/-- The unique lifted function `h̃ : Dom lam → Dom lam` of `h : Dom κ → Dom κ` under `(T7)`. -/
noncomputable def liftFn (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ) :
    Dom lam → Dom lam :=
  fun a => (J.graph_functional h2 hT7 h a).choose

theorem liftFn_spec (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ) (a : Dom lam) :
    ![a, J.liftFn h2 hT7 h a] ∈ J.map 2 (by omega) h2 (relGraph h) :=
  (J.graph_functional h2 hT7 h a).choose_spec.1

theorem mem_map_graph_iff (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ)
    (v : Fin 2 → Dom lam) :
    v ∈ J.map 2 (by omega) h2 (relGraph h) ↔ v 1 = J.liftFn h2 hT7 h (v 0) := by
  rw [fin2_eq v]
  constructor
  · intro hv
    exact (J.graph_functional h2 hT7 h (v 0)).choose_spec.2 (v 1) hv
  · intro heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq ⊢
    rw [heq]
    exact J.liftFn_spec h2 hT7 h (v 0)

theorem map_graph_eq (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ) :
    J.map 2 (by omega) h2 (relGraph h) = relGraph (J.liftFn h2 hT7 h) := by
  ext v; exact J.mem_map_graph_iff h2 hT7 h v

theorem liftFn_id (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) :
    J.liftFn h2 hT7 id = id := by
  funext a
  have h : relGraph (id : Dom κ → Dom κ) = relId (Dom κ) := by
    ext v; simp [relGraph, relId, eq_comm]
  have hs := J.liftFn_spec h2 hT7 id a
  rw [h, J.map_eq h2] at hs
  exact hs.symm

theorem liftFn_comp (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (g h : Dom κ → Dom κ) :
    J.liftFn h2 hT7 (g ∘ h) = J.liftFn h2 hT7 g ∘ J.liftFn h2 hT7 h := by
  funext a
  have hcomp : relGraph (g ∘ h) = relComp (relGraph h) (relGraph g) := by
    ext v
    simp only [relGraph, relComp, mem_setOf_eq, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro hv; exact ⟨h (v 0), rfl, hv⟩
    · rintro ⟨y, rfl, hy⟩; exact hy
  have hs : ![a, J.liftFn h2 hT7 g (J.liftFn h2 hT7 h a)] ∈
      J.map 2 (by omega) h2 (relGraph (g ∘ h)) := by
    rw [hcomp, hT7]
    exact ⟨J.liftFn h2 hT7 h a, J.liftFn_spec h2 hT7 h a, J.liftFn_spec h2 hT7 g _⟩
  exact ((J.mem_map_graph_iff h2 hT7 (g ∘ h) _).mp hs).symm

/-- **B.3 (Preimage & Image)**: `J₁(h⁻¹ Y) = h̃⁻¹(J₁ Y)` and `J₁(h '' Y) = h̃ '' (J₁ Y)`. -/
theorem map1_preimage (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ)
    (Y : Set (Dom κ)) :
    J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) (h ⁻¹' Y) =
      (J.liftFn h2 hT7 h) ⁻¹' (J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) Y) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  have hdiag : ∀ {γ : Type 1} (f : γ → γ) (Z : Set γ),
      relDiag (f ⁻¹' Z) = relId γ ∩ relComp (relGraph f) (relComp (relDiag Z) (relTransp (relGraph f))) := by
    intro γ f Z
    ext v
    simp only [relDiag, relId, relComp, relGraph, relTransp, mem_setOf_eq, mem_inter_iff,
      mem_preimage, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨heq, hf⟩
      exact ⟨heq, f (v 0), rfl, f (v 0), ⟨rfl, hf⟩, by rw [heq]⟩
    · rintro ⟨heq, y, rfl, z, ⟨rfl, hz⟩, _⟩
      exact ⟨heq, hz⟩
  have hmap := J.map_diag h2 (h ⁻¹' Y)
  rw [hdiag h Y, J.map_inter, J.map_eq h2, hT7, hT7, J.map_transp h2,
    J.map_graph_eq h2 hT7 h, J.map_diag h2 Y, ← hdiag (J.liftFn h2 hT7 h) (J.map1 h1 Y)] at hmap
  ext a
  have ha : ![a, a] ∈ relDiag (J.map1 h1 (h ⁻¹' Y)) ↔
      ![a, a] ∈ relDiag ((J.liftFn h2 hT7 h) ⁻¹' (J.map1 h1 Y)) := by
    rw [hmap]
  simpa [relDiag] using ha

theorem map1_image (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2) (h : Dom κ → Dom κ)
    (Y : Set (Dom κ)) :
    J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) (h '' Y) =
      (J.liftFn h2 hT7 h) '' (J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) Y) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  have hdiag : ∀ {γ : Type 1} (f : γ → γ) (Z : Set γ),
      relDiag (f '' Z) = relId γ ∩ relComp (relTransp (relGraph f)) (relComp (relDiag Z) (relGraph f)) := by
    intro γ f Z
    ext v
    simp only [relDiag, relId, relComp, relGraph, relTransp, mem_setOf_eq, mem_inter_iff,
      mem_image, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨heq, x, hx, hfx⟩
      exact ⟨heq, x, hfx.symm, x, ⟨rfl, hx⟩, by rw [← heq, hfx]⟩
    · rintro ⟨heq, x, hx1, y, ⟨rfl, hx⟩, _⟩
      exact ⟨heq, x, hx, hx1.symm⟩
  have hmap := J.map_diag h2 (h '' Y)
  rw [hdiag h Y, J.map_inter, J.map_eq h2, hT7, hT7, J.map_transp h2,
    J.map_graph_eq h2 hT7 h, J.map_diag h2 Y, ← hdiag (J.liftFn h2 hT7 h) (J.map1 h1 Y)] at hmap
  ext a
  have ha : ![a, a] ∈ relDiag (J.map1 h1 (h '' Y)) ↔
      ![a, a] ∈ relDiag ((J.liftFn h2 hT7 h) '' (J.map1 h1 Y)) := by
    rw [hmap]
  simpa [relDiag] using ha

/-- **B.2 (Pairing transfer)**: Given a bijection `p : Dom κ × Dom κ ≃ Dom κ`, its projections
`π₁, π₂` lift to a bijection `Dom lam ≃ Dom lam × Dom lam`. -/
noncomputable def liftPairInv (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) : Dom lam ≃ Dom lam × Dom lam := by
  let π₁ : Dom κ → Dom κ := fun z => (p.symm z).1
  let π₂ : Dom κ → Dom κ := fun z => (p.symm z).2
  let f : Dom lam → Dom lam × Dom lam := fun w => (J.liftFn h2 hT7 π₁ w, J.liftFn h2 hT7 π₂ w)
  have hf_inj : Function.Injective f := by
    have hsub : relComp (relGraph π₁) (relTransp (relGraph π₁)) ∩
        relComp (relGraph π₂) (relTransp (relGraph π₂)) ⊆ relId (Dom κ) := by
      intro v ⟨⟨y₁, hy₁a, hy₁b⟩, ⟨y₂, hy₂a, hy₂b⟩⟩
      simp only [relGraph, relTransp, mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hy₁a hy₁b hy₂a hy₂b
      have h1 : (p.symm (v 0)).1 = (p.symm (v 1)).1 := hy₁a.symm.trans hy₁b
      have h2' : (p.symm (v 0)).2 = (p.symm (v 1)).2 := hy₂a.symm.trans hy₂b
      exact p.symm.injective (Prod.ext h1 h2')
    have hsub' : relComp (relGraph (J.liftFn h2 hT7 π₁)) (relTransp (relGraph (J.liftFn h2 hT7 π₁))) ∩
        relComp (relGraph (J.liftFn h2 hT7 π₂)) (relTransp (relGraph (J.liftFn h2 hT7 π₂))) ⊆
        relId (Dom lam) := by
      rw [← J.map_graph_eq h2 hT7 π₁, ← J.map_graph_eq h2 hT7 π₂,
        ← J.map_transp h2, ← J.map_transp h2, ← hT7, ← hT7, ← J.map_inter, ← J.map_eq h2]
      exact J.map_mono (n := 2) (by omega) h2 hsub
    intro w₁ w₂ heq
    have h1 : J.liftFn h2 hT7 π₁ w₁ = J.liftFn h2 hT7 π₁ w₂ := congrArg Prod.fst heq
    have h2' : J.liftFn h2 hT7 π₂ w₁ = J.liftFn h2 hT7 π₂ w₂ := congrArg Prod.snd heq
    have hmem : ![w₁, w₂] ∈ relId (Dom lam) :=
      hsub' ⟨⟨J.liftFn h2 hT7 π₁ w₁, rfl, h1⟩, ⟨J.liftFn h2 hT7 π₂ w₁, rfl, h2'⟩⟩
    exact hmem
  have hf_surj : Function.Surjective f := by
    have hfull : Set.univ ⊆ relComp (relTransp (relGraph π₁)) (relGraph π₂) := by
      intro v _
      refine ⟨p (v 0, v 1), ?_, ?_⟩
      · simp [relTransp, relGraph, π₁]
      · simp [relGraph, π₂]
    have hfull' : Set.univ ⊆
        relComp (relTransp (relGraph (J.liftFn h2 hT7 π₁))) (relGraph (J.liftFn h2 hT7 π₂)) := by
      rw [← J.map_univ 2 (by omega) h2, ← J.map_graph_eq h2 hT7 π₁, ← J.map_graph_eq h2 hT7 π₂,
        ← J.map_transp h2, ← hT7]
      exact J.map_mono (n := 2) (by omega) h2 hfull
    rintro ⟨a, b⟩
    obtain ⟨w, hw1, hw2⟩ := hfull' (mem_univ ![a, b])
    simp only [relTransp, relGraph, mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hw1 hw2
    exact ⟨w, Prod.ext hw1.symm hw2.symm⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- The lifted pairing bijection `pLam : Dom lam × Dom lam ≃ Dom lam`. -/
noncomputable def liftPair (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) : Dom lam × Dom lam ≃ Dom lam :=
  (J.liftPairInv h2 hT7 p).symm

theorem liftPair_fst (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) (w : Dom lam) :
    ((J.liftPair h2 hT7 p).symm w).1 = J.liftFn h2 hT7 (fun z => (p.symm z).1) w := rfl

theorem liftPair_snd (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) (w : Dom lam) :
    ((J.liftPair h2 hT7 p).symm w).2 = J.liftFn h2 hT7 (fun z => (p.symm z).2) w := rfl

theorem liftFn_pair (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) (g₁ g₂ : Dom κ → Dom κ) :
    J.liftFn h2 hT7 (fun z => p (g₁ z, g₂ z)) =
      fun w => J.liftPair h2 hT7 p (J.liftFn h2 hT7 g₁ w, J.liftFn h2 hT7 g₂ w) := by
  let π₁ : Dom κ → Dom κ := fun z => (p.symm z).1
  let π₂ : Dom κ → Dom κ := fun z => (p.symm z).2
  funext w
  apply (J.liftPair h2 hT7 p).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · rw [liftPair_fst, ← Function.comp_apply (f := J.liftFn h2 hT7 π₁), ← J.liftFn_comp h2 hT7]
    have : π₁ ∘ (fun z => p (g₁ z, g₂ z)) = g₁ := by funext z; simp [π₁]
    rw [this]
  · rw [liftPair_snd, ← Function.comp_apply (f := J.liftFn h2 hT7 π₂), ← J.liftFn_comp h2 hT7]
    have : π₂ ∘ (fun z => p (g₁ z, g₂ z)) = g₂ := by funext z; simp [π₂]
    rw [this]

/-- Existence of a pairing bijection on `Dom κ` for any infinite ordinal `κ ≥ ω`. -/
theorem exists_pairing_of_infinite {κ : Ordinal.{0}} (hω : Ordinal.omega0 ≤ κ) :
    Nonempty (Dom κ × Dom κ ≃ Dom κ) := by
  haveI : Infinite (Dom κ) :=
    Infinite.of_injective
      (fun n : ℕ => (⟨(n : Ordinal), lt_of_lt_of_le (Ordinal.natCast_lt_omega0 n) hω⟩ : Dom κ))
      (fun a b h => by simpa [Nat.cast_inj] using congrArg Subtype.val h)
  have hmul : Cardinal.mk (Dom κ × Dom κ) = Cardinal.mk (Dom κ) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk (Dom κ))]
  exact Cardinal.eq.mp hmul

/-- Splitting `Fin (m + 1) → γ` into `(Fin m → γ) × γ` via `Fin.init` and `Fin.last`. -/
def snocEquiv {γ : Type*} (m : ℕ) : (Fin (m + 1) → γ) ≃ (Fin m → γ) × γ where
  toFun v := (Fin.init v, v (Fin.last m))
  invFun q := Fin.snoc q.1 q.2
  left_inv v := Fin.snoc_init_self v
  right_inv q := by
    apply Prod.ext
    · ext i; simp [Fin.init, Fin.snoc]
    · simp [Fin.snoc]

/-- Iterated tuple coding `p_n : (Fin n → γ) ≃ γ` from a pairing bijection `p : γ × γ ≃ γ`. -/
noncomputable def tupleCode {γ : Type*} (p : γ × γ ≃ γ) :
    ∀ (n : ℕ), 1 ≤ n → ((Fin n → γ) ≃ γ)
  | 0, h => absurd h (by omega)
  | 1, _ => Equiv.funUnique (Fin 1) γ
  | m + 2, _ =>
      (snocEquiv (m + 1)).trans
        (((tupleCode p (m + 1) (by omega)).prodCongr (Equiv.refl γ)).trans p)

theorem tupleCode_one {γ : Type*} (p : γ × γ ≃ γ) (v : Fin 1 → γ) :
    tupleCode p 1 le_rfl v = v 0 := rfl

theorem tupleCode_two {γ : Type*} (p : γ × γ ≃ γ) (v : Fin 2 → γ) :
    tupleCode p 2 (by omega) v = p (v 0, v 1) := by
  simp [tupleCode, snocEquiv, Fin.init]

theorem tupleCode_succ {γ : Type*} (p : γ × γ ≃ γ) (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → γ) :
    tupleCode p (m + 1) (by omega) v = p (tupleCode p m hm (Fin.init v), v (Fin.last m)) := by
  cases m with
  | zero => omega
  | succ k => simp [tupleCode, snocEquiv]

theorem tupleCode_snoc {γ : Type*} (p : γ × γ ≃ γ) (m : ℕ) (hm : 1 ≤ m)
    (u : Fin m → γ) (y : γ) :
    tupleCode p (m + 1) (by omega) (Fin.snoc u y) = p (tupleCode p m hm u, y) := by
  rw [tupleCode_succ p m hm, Fin.init_snoc, Fin.snoc_last]

theorem liftFn_tupleCode (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (g : Fin n → Dom κ → Dom κ),
      J.liftFn h2 hT7 (fun z => tupleCode p n hn (fun i => g i z)) =
        fun w => tupleCode (J.liftPair h2 hT7 p) n hn (fun i => J.liftFn h2 hT7 (g i) w)
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, g => by
      funext w
      simp [tupleCode_one]
  | m + 2, _, g => by
      have ih := liftFn_tupleCode h2 hT7 p (m + 1) (by omega) (fun i => g i.castSucc)
      have hfun : (fun z => tupleCode p (m + 2) (by omega) (fun i => g i z)) =
          (fun z => p (tupleCode p (m + 1) (by omega) (fun i => g i.castSucc z),
            g (Fin.last (m + 1)) z)) := by
        funext z
        rw [tupleCode_succ p (m + 1) (by omega)]
        rfl
      rw [hfun, J.liftFn_pair h2 hT7 p, ih]
      funext w
      rw [tupleCode_succ (J.liftPair h2 hT7 p) (m + 1) (by omega)]
      rfl

theorem liftFn_tupleCode_symm (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (i : Fin n),
      J.liftFn h2 hT7 (fun z => (tupleCode p n hn).symm z i) =
        fun w => (tupleCode (J.liftPair h2 hT7 p) n hn).symm w i
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, i => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hfun : (fun z => (tupleCode p 1 le_rfl).symm z 0) = id := rfl
      rw [hfun, J.liftFn_id h2 hT7]
      rfl
  | m + 2, _, i => by
      refine Fin.lastCases ?_ ?_ i
      · have hfun : (fun z => (tupleCode p (m + 2) (by omega)).symm z (Fin.last (m + 1))) =
            (fun z => (p.symm z).2) := by
          funext z
          simp [tupleCode, snocEquiv]
        rw [hfun]
        funext w
        simp [tupleCode, snocEquiv, liftPair_snd]
      · intro j
        have ih := liftFn_tupleCode_symm h2 hT7 p (m + 1) (by omega) j
        have hfun : (fun z => (tupleCode p (m + 2) (by omega)).symm z j.castSucc) =
            (fun z => (tupleCode p (m + 1) (by omega)).symm z j) ∘ (fun z => (p.symm z).1) := by
          funext z
          simp [tupleCode, snocEquiv]
        rw [hfun, J.liftFn_comp h2 hT7, ih]
        funext w
        simp [tupleCode, snocEquiv, liftPair_fst]

/-- **Theorem B (All-arity coded extension)**: From any `ArityAPI` of arity `N ≥ 2` satisfying
`(T7)` and a pairing bijection `p : Dom κ × Dom κ ≃ Dom κ`, construct an `AllArityAPI κ lam`
(`N = ⊤`) agreeing with `J` at arities `1` and `2`. -/
noncomputable def codedAPI (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) : AllArityAPI κ lam := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  let pLam := J.liftPair h2 hT7 p
  let mapFn : ∀ (n : ℕ), 1 ≤ n → Set (Fin n → Dom κ) → Set (Fin n → Dom lam) :=
    fun n hn X => (tupleCode pLam n hn) ⁻¹' (J.map1 h1 ((tupleCode p n hn) '' X))
  have hmap2 : ∀ R : Set (Fin 2 → Dom κ), mapFn 2 (by omega) R = J.map 2 (by omega) h2 R := by
    intro R
    let Y : Set (Dom κ) := (tupleCode p 2 (by omega)) '' R
    let π₁ : Dom κ → Dom κ := fun z => (p.symm z).1
    let π₂ : Dom κ → Dom κ := fun z => (p.symm z).2
    have hR : R = relComp (relTransp (relGraph π₁)) (relComp (relDiag Y) (relGraph π₂)) := by
      ext v
      simp only [relComp, relTransp, relGraph, relDiag, mem_setOf_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro hv
        refine ⟨p (v 0, v 1), ?_, p (v 0, v 1), ⟨rfl, ⟨v, hv, rfl⟩⟩, ?_⟩
        · simp [π₁]
        · simp [π₂]
      · rintro ⟨z, hz1, z', ⟨rfl, ⟨u, hu, hzu⟩⟩, hz2⟩
        have hpeq : p.symm z = (v 0, v 1) := Prod.ext hz1.symm hz2.symm
        have hzeq : z = p (v 0, v 1) := by rw [← hpeq, Equiv.apply_symm_apply]
        have huv : u = v := by
          apply (tupleCode p 2 (by omega)).injective
          exact hzu.trans hzeq
        rwa [← huv]
    conv_rhs =>
      rw [hR, hT7, hT7, J.map_transp h2, J.map_graph_eq h2 hT7 π₁, J.map_graph_eq h2 hT7 π₂,
        J.map_diag h2 Y]
    ext w
    simp only [mapFn, mem_preimage, relComp, relTransp, relGraph, relDiag, mem_setOf_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, tupleCode_two, Y]
    constructor
    · intro hw
      refine ⟨pLam (w 0, w 1), ?_, pLam (w 0, w 1), ⟨rfl, hw⟩, ?_⟩
      · show w 0 = (pLam.symm (pLam (w 0, w 1))).1
        rw [Equiv.symm_apply_apply]
      · show w 1 = (pLam.symm (pLam (w 0, w 1))).2
        rw [Equiv.symm_apply_apply]
    · rintro ⟨z, hz1, z', ⟨rfl, hzY⟩, hz2⟩
      have hpeq : pLam.symm z = (w 0, w 1) := Prod.ext hz1.symm hz2.symm
      have hzeq : z = pLam (w 0, w 1) := by rw [← hpeq, Equiv.apply_symm_apply]
      rwa [← hzeq]
  refine
    { map := fun n hn _ X => mapFn n hn X
      map_univ := fun n hn _ => by
        simp [mapFn, Equiv.image_eq_preimage_symm, J.map1_univ h1]
      map_compl := fun n hn _ X => by
        simp [mapFn, Set.image_compl_eq (tupleCode p n hn).bijective, J.map1_compl h1]
      map_inter := fun n hn _ X Y => by
        simp [mapFn, Set.image_inter (tupleCode p n hn).injective, J.map1_inter h1]
      map_pullback := fun n m hn hm _ _ σ X => by
        let fσ : Dom κ → Dom κ :=
          fun z => tupleCode p n hn (fun i => (tupleCode p m hm).symm z (σ i))
        have hpull : (tupleCode p m hm) '' (pullback σ X) =
            fσ ⁻¹' ((tupleCode p n hn) '' X) := by
          ext z
          simp only [mem_image, pullback, mem_setOf_eq, mem_preimage, fσ]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨v ∘ σ, hv, congrArg (tupleCode p n hn) (by
              funext i; simp [Equiv.symm_apply_apply])⟩
          · rintro ⟨u, hu, heq⟩
            refine ⟨(tupleCode p m hm).symm z, ?_, Equiv.apply_symm_apply _ _⟩
            have : (tupleCode p m hm).symm z ∘ σ = u :=
              (tupleCode p n hn).injective heq.symm
            rwa [this]
        have hlift : J.liftFn h2 hT7 fσ =
            fun w => tupleCode pLam n hn (fun i => (tupleCode pLam m hm).symm w (σ i)) := by
          rw [J.liftFn_tupleCode h2 hT7 p n hn (fun i z => (tupleCode p m hm).symm z (σ i))]
          funext w
          congr 1
          funext i
          exact congrFun (J.liftFn_tupleCode_symm h2 hT7 p m hm (σ i)) w
        ext w
        dsimp only [mapFn]
        rw [hpull, J.map1_preimage h2 hT7 fσ, hlift]
        simp only [pullback, mem_preimage, mem_setOf_eq, Equiv.symm_apply_apply]
        rfl
      map_eq := fun _ => by
        rw [hmap2, J.map_eq h2]
      map_proj := fun n hn _ X => by
        let π₁ : Dom κ → Dom κ := fun z => (p.symm z).1
        have hproj : (tupleCode p n hn) '' (proj X) =
            π₁ '' ((tupleCode p (n + 1) (by omega)) '' X) := by
          ext z
          simp only [mem_image, proj, mem_setOf_eq, π₁]
          constructor
          · rintro ⟨v, ⟨y, hvy⟩, rfl⟩
            refine ⟨tupleCode p (n + 1) (by omega) (Fin.snoc v y), ⟨Fin.snoc v y, hvy, rfl⟩, ?_⟩
            rw [tupleCode_snoc p n hn, Equiv.symm_apply_apply]
          · rintro ⟨z', ⟨v, hv, rfl⟩, rfl⟩
            refine ⟨Fin.init v, ⟨v (Fin.last n), by rwa [Fin.snoc_init_self]⟩, ?_⟩
            rw [tupleCode_succ p n hn, Equiv.symm_apply_apply]
        ext w
        dsimp only [mapFn]
        rw [hproj, J.map1_image h2 hT7 π₁]
        simp only [proj, mem_preimage, mem_setOf_eq]
        constructor
        · rintro ⟨z', hz', hπ⟩
          let u := (tupleCode pLam (n + 1) (by omega)).symm z'
          refine ⟨u (Fin.last n), ?_⟩
          have hinit : Fin.init u = w := by
            apply (tupleCode pLam n hn).injective
            have h1' : (pLam.symm z').1 = tupleCode pLam n hn (Fin.init u) := by
              have hz : z' = tupleCode pLam (n + 1) (by omega) u := (Equiv.apply_symm_apply _ _).symm
              conv_lhs => rw [hz, tupleCode_succ pLam n hn, Equiv.symm_apply_apply]
            have h2' : (pLam.symm z').1 = tupleCode pLam n hn w := hπ
            exact h1'.symm.trans h2'
          have hsnoc : Fin.snoc w (u (Fin.last n)) = u := by
            rw [← hinit, Fin.snoc_init_self]
          rw [hsnoc]
          simpa [u] using hz'
        · rintro ⟨y, hy⟩
          refine ⟨tupleCode pLam (n + 1) (by omega) (Fin.snoc w y), hy, ?_⟩
          change (pLam.symm (tupleCode pLam (n + 1) (by omega) (Fin.snoc w y))).1 = tupleCode pLam n hn w
          rw [tupleCode_snoc pLam n hn, Equiv.symm_apply_apply]
      map_lt := fun _ => by
        rw [hmap2, J.map_lt h2]
      map_init := fun _ β => by
        have hseg : (tupleCode p 1 le_rfl) '' {v : Fin 1 → Dom κ | v 0 < β} =
            {x : Dom κ | x < β} := by
          ext x
          simp only [mem_image, mem_setOf_eq, tupleCode_one]
          exact ⟨fun ⟨v, hv, hvx⟩ => hvx ▸ hv, fun hx => ⟨![x], hx, rfl⟩⟩
        ext w
        dsimp only [mapFn]
        rw [hseg]
        simp only [mem_preimage, tupleCode_one, mem_setOf_eq]
        have hJ := J.map_init h1 β
        have hmem : ![w 0] ∈ J.map 1 le_rfl h1 {v : Fin 1 → Dom κ | v 0 < β} ↔
            (w 0).1 < β.1 := by
          rw [hJ]; rfl
        exact hmem }

theorem codedAPI_map1 (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) (Y : Set (Dom κ)) :
    (J.codedAPI h2 hT7 p).map1 le_top Y =
      J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) Y := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  have himg : (tupleCode p 1 le_rfl) '' {v : Fin 1 → Dom κ | v 0 ∈ Y} = Y := by
    ext x
    simp only [mem_image, mem_setOf_eq, tupleCode_one]
    exact ⟨fun ⟨v, hv, hvx⟩ => hvx ▸ hv, fun hx => ⟨![x], hx, rfl⟩⟩
  ext w
  change w ∈ J.map1 h1 ((tupleCode p 1 le_rfl) '' {v : Fin 1 → Dom κ | v 0 ∈ Y}) ↔
    w ∈ J.map1 h1 Y
  rw [himg]

theorem codedAPI_map2 (h2 : (2 : ℕ∞) ≤ N) (hT7 : SatisfiesT7 J h2)
    (p : Dom κ × Dom κ ≃ Dom κ) (R : Set (Fin 2 → Dom κ)) :
    (J.codedAPI h2 hT7 p).map 2 (by omega) le_top R = J.map 2 (by omega) h2 R := by
  let pLam := J.liftPair h2 hT7 p
  let Y : Set (Dom κ) := (tupleCode p 2 (by omega)) '' R
  let π₁ : Dom κ → Dom κ := fun z => (p.symm z).1
  let π₂ : Dom κ → Dom κ := fun z => (p.symm z).2
  have hR : R = relComp (relTransp (relGraph π₁)) (relComp (relDiag Y) (relGraph π₂)) := by
    ext v
    simp only [relComp, relTransp, relGraph, relDiag, mem_setOf_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro hv
      refine ⟨p (v 0, v 1), ?_, p (v 0, v 1), ⟨rfl, ⟨v, hv, rfl⟩⟩, ?_⟩
      · simp [π₁]
      · simp [π₂]
    · rintro ⟨z, hz1, z', ⟨rfl, ⟨u, hu, hzu⟩⟩, hz2⟩
      have hpeq : p.symm z = (v 0, v 1) := Prod.ext hz1.symm hz2.symm
      have hzeq : z = p (v 0, v 1) := by rw [← hpeq, Equiv.apply_symm_apply]
      have huv : u = v := by
        apply (tupleCode p 2 (by omega)).injective
        exact hzu.trans hzeq
      rwa [← huv]
  change (tupleCode pLam 2 (by omega)) ⁻¹'
      (J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) Y) =
      J.map 2 (by omega) h2 R
  conv_rhs =>
    rw [hR, hT7, hT7, J.map_transp h2, J.map_graph_eq h2 hT7 π₁, J.map_graph_eq h2 hT7 π₂,
      J.map_diag h2 Y]
  ext w
  simp only [mem_preimage, relComp, relTransp, relGraph, relDiag, mem_setOf_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, tupleCode_two, Y]
  constructor
  · intro hw
    refine ⟨pLam (w 0, w 1), ?_, pLam (w 0, w 1), ⟨rfl, hw⟩, ?_⟩
    · show w 0 = (pLam.symm (pLam (w 0, w 1))).1
      rw [Equiv.symm_apply_apply]
    · show w 1 = (pLam.symm (pLam (w 0, w 1))).2
      rw [Equiv.symm_apply_apply]
  · rintro ⟨z, hz1, z', ⟨rfl, hzY⟩, hz2⟩
    have hpeq : pLam.symm z = (w 0, w 1) := Prod.ext hz1.symm hz2.symm
    have hzeq : z = pLam (w 0, w 1) := by rw [← hpeq, Equiv.apply_symm_apply]
    rwa [← hzeq]

/-- **Theorem B.6 (Uniqueness below top arity)**: Every `ArityAPI` of arity `N ≥ 3` agrees
literally with its coded all-arity extension at every arity `n` with `n + 1 ≤ N` (hence at all
`n < N` for finite `N`, and at all `n ≥ 1` for `N = ⊤`). -/
theorem arity_ge_three_eq_coded_below_top (h3 : (3 : ℕ∞) ≤ N) (p : Dom κ × Dom κ ≃ Dom κ) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (hn1 : ((n + 1 : ℕ) : ℕ∞) ≤ N) (X : Set (Fin n → Dom κ)),
      J.map n hn (le_trans (by exact_mod_cast Nat.le_succ n) hn1) X =
        (J.codedAPI (le_trans (by exact_mod_cast (show 2 ≤ 3 by omega)) h3)
          (J.arity_ge_three_satisfies_T7 h3) p).map n hn le_top X := by
  have h2 : (2 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 2 ≤ 3 by omega)) h3
  have hT7 := J.arity_ge_three_satisfies_T7 h3
  let Jc := J.codedAPI h2 hT7 p
  let π₁ : Dom κ → Dom κ := fun z => (p.symm z).1
  let π₂ : Dom κ → Dom κ := fun z => (p.symm z).2
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hn1 X
    cases k with
    | zero =>
      -- n = 1
      ext v
      have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
      have h1c := J.codedAPI_map1 h2 hT7 p {x | ![x] ∈ X}
      have hXeq : X = {u : Fin 1 → Dom κ | u 0 ∈ {x | ![x] ∈ X}} := by
        ext u; simp [show ![u 0] = u by ext i; fin_cases i; rfl]
      rw [hXeq]
      have hL : v ∈ J.map 1 le_rfl h1 {u | u 0 ∈ {x | ![x] ∈ X}} ↔
          v 0 ∈ J.map1 h1 {x | ![x] ∈ X} := by
        simp [map1, show ![v 0] = v by ext i; fin_cases i; rfl]
      have hR : v ∈ Jc.map 1 le_rfl le_top {u | u 0 ∈ {x | ![x] ∈ X}} ↔
          v 0 ∈ Jc.map1 le_top {x | ![x] ∈ X} := by
        simp [map1, show ![v 0] = v by ext i; fin_cases i; rfl]
      rw [hL, hR, h1c]
    | succ m =>
      cases m with
      | zero =>
        -- n = 2
        exact (J.codedAPI_map2 h2 hT7 p X).symm
      | succ r =>
        -- n = r + 3, reduce to k = r + 2 via pairing the last two coordinates
        have hk : 1 ≤ r + 2 := by omega
        have hk1 : ((r + 2 + 1 : ℕ) : ℕ∞) ≤ N :=
          le_trans (by exact_mod_cast (show r + 3 ≤ r + 4 by omega)) hn1
        let unpack : {γ : Type 1} → (γ × γ ≃ γ) → (Fin (r + 2) → γ) → (Fin (r + 3) → γ) :=
          fun q u => Fin.snoc (Fin.snoc (Fin.init u) (q.symm (u (Fin.last (r + 1)))).1)
            (q.symm (u (Fin.last (r + 1)))).2
        let X' : Set (Fin (r + 2) → Dom κ) := {u | unpack p u ∈ X}
        let α₁ : Fin 2 → Fin (r + 4) := ![Fin.last (r + 3), (Fin.last (r + 1)).castSucc.castSucc]
        let α₂ : Fin 2 → Fin (r + 4) := ![Fin.last (r + 3), (Fin.last (r + 2)).castSucc]
        let β : Fin (r + 2) → Fin (r + 4) :=
          Fin.snoc (fun i : Fin (r + 1) => i.castSucc.castSucc.castSucc) (Fin.last (r + 3))
        have hX_repr : ∀ {γ : Type 1} (q : γ × γ ≃ γ) (A : Set (Fin (r + 3) → γ)),
            A = proj (pullback α₁ (relGraph (fun z => (q.symm z).1)) ∩
              (pullback α₂ (relGraph (fun z => (q.symm z).2)) ∩
                pullback β {u | unpack q u ∈ A})) := by
          intro γ q A
          ext v
          simp only [proj, pullback, relGraph, mem_setOf_eq, mem_inter_iff]
          constructor
          · intro hv
            refine ⟨q (v (Fin.last (r + 1)).castSucc, v (Fin.last (r + 2))), ?_, ?_, ?_⟩
            · simp [α₁, Fin.snoc]
            · simp [α₂, Fin.snoc]
            · have hunp : unpack q (Fin.snoc v (q (v (Fin.last (r + 1)).castSucc,
                  v (Fin.last (r + 2)))) ∘ β) = v := by
                ext i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp [unpack, β, Fin.snoc]
                · refine Fin.lastCases ?_ (fun k => ?_) j
                  · simp [unpack, β, Fin.snoc]
                  · have hk' : (k : ℕ) ≤ r := Nat.le_of_lt_succ k.isLt
                    have hk'' : (k : ℕ) < r + 3 := by omega
                    simp [unpack, β, Fin.init, Fin.snoc, hk', hk'']
              rwa [hunp]
          · rintro ⟨z, hz1, hz2, hX'⟩
            simp only [α₁, α₂, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.snoc_last, Fin.snoc_castSucc] at hz1 hz2
            have hunp : unpack q (Fin.snoc v z ∘ β) = v := by
              ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [unpack, β, Fin.snoc, hz2]
              · refine Fin.lastCases ?_ (fun k => ?_) j
                · simp [unpack, β, Fin.snoc, hz1]
                · have hk' : (k : ℕ) ≤ r := Nat.le_of_lt_succ k.isLt
                  have hk'' : (k : ℕ) < r + 3 := by omega
                  simp [unpack, β, Fin.init, Fin.snoc, hk', hk'']
            rwa [← hunp]
        have hL := hX_repr p X
        have hstepJ : J.map (r + 3) (by omega)
            (le_trans (by exact_mod_cast Nat.le_succ (r + 3)) hn1) X =
            proj (pullback α₁ (J.map 2 (by omega) h2 (relGraph π₁)) ∩
              (pullback α₂ (J.map 2 (by omega) h2 (relGraph π₂)) ∩
                pullback β (J.map (r + 2) hk (le_trans (by exact_mod_cast Nat.le_succ (r + 2)) hk1) X'))) := by
          conv_lhs => rw [hL]
          rw [J.map_proj (r + 3) (by omega) hn1, J.map_inter, J.map_inter,
            J.map_pullback, J.map_pullback, J.map_pullback]
        have hstepJc : Jc.map (r + 3) (by omega) le_top X =
            proj (pullback α₁ (Jc.map 2 (by omega) le_top (relGraph π₁)) ∩
              (pullback α₂ (Jc.map 2 (by omega) le_top (relGraph π₂)) ∩
                pullback β (Jc.map (r + 2) hk le_top X'))) := by
          conv_lhs => rw [hL]
          rw [Jc.map_proj (r + 3) (by omega) le_top, Jc.map_inter, Jc.map_inter,
            Jc.map_pullback, Jc.map_pullback, Jc.map_pullback]
        rw [hstepJ, hstepJc, J.codedAPI_map2 h2 hT7 p, J.codedAPI_map2 h2 hT7 p, ih hk hk1 X']

/-- Corollary: Any two `AllArityAPI`s agreeing at arity `2` agree at all arities `n ≥ 1`. -/
theorem all_arity_eq_of_binary_eq (J₁ J₂ : AllArityAPI κ lam) (p : Dom κ × Dom κ ≃ Dom κ)
    (heq2 : ∀ R : Set (Fin 2 → Dom κ), J₁.map 2 (by omega) le_top R = J₂.map 2 (by omega) le_top R) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (X : Set (Fin n → Dom κ)),
      J₁.map n hn le_top X = J₂.map n hn le_top X := by
  have h1 : ∀ Y : Set (Dom κ), J₁.map1 le_top Y = J₂.map1 le_top Y := by
    intro Y
    ext a
    have hdiag := congrArg (fun S => ![a, a] ∈ S) (heq2 (relDiag Y))
    rw [J₁.map_diag le_top Y, J₂.map_diag le_top Y] at hdiag
    simpa [relDiag] using hdiag
  have hlift : ∀ h : Dom κ → Dom κ,
      J₁.liftFn le_top (J₁.arity_ge_three_satisfies_T7 le_top) h =
      J₂.liftFn le_top (J₂.arity_ge_three_satisfies_T7 le_top) h := by
    intro h
    funext a
    have hs := J₁.liftFn_spec le_top (J₁.arity_ge_three_satisfies_T7 le_top) h a
    rw [heq2] at hs
    exact (J₂.mem_map_graph_iff le_top (J₂.arity_ge_three_satisfies_T7 le_top) h _).mp hs
  have hpair : J₁.liftPair le_top (J₁.arity_ge_three_satisfies_T7 le_top) p =
      J₂.liftPair le_top (J₂.arity_ge_three_satisfies_T7 le_top) p := by
    apply Equiv.symm_bijective.injective
    ext w
    · exact congrArg Subtype.val (congrFun (hlift (fun z => (p.symm z).1)) w)
    · exact congrArg Subtype.val (congrFun (hlift (fun z => (p.symm z).2)) w)
  intro n hn X
  rw [J₁.arity_ge_three_eq_coded_below_top le_top p n hn le_top X,
      J₂.arity_ge_three_eq_coded_below_top le_top p n hn le_top X]
  change (tupleCode (J₁.liftPair le_top (J₁.arity_ge_three_satisfies_T7 le_top) p) n hn) ⁻¹'
      (J₁.map1 le_top ((tupleCode p n hn) '' X)) =
    (tupleCode (J₂.liftPair le_top (J₂.arity_ge_three_satisfies_T7 le_top) p) n hn) ⁻¹'
      (J₂.map1 le_top ((tupleCode p n hn) '' X))
  rw [hpair, h1]

end ArityAPI

/-! ### Section 3: Theorem A (Arity-2 Counterexample — Binary API Without Arity-3 Extension) -/

section TheoremA

variable {κ lam : Ordinal.{0}}

theorem ArityAPI.map1_union {N : ℕ∞} (J : ArityAPI κ lam N) (h1 : (1 : ℕ∞) ≤ N)
    (X Y : Set (Dom κ)) :
    J.map1 h1 (X ∪ Y) = J.map1 h1 X ∪ J.map1 h1 Y := by
  have h : X ∪ Y = (Xᶜ ∩ Yᶜ)ᶜ := by ext x; simp; tauto
  rw [h, J.map1_compl h1, J.map1_inter h1, J.map1_compl h1, J.map1_compl h1]
  ext x; simp; tauto

/-- Under any `ArityAPI` of arity `≥ 2`, singletons of ordinals `< κ` are fixed by `map1`. -/
theorem ArityAPI.map1_singleton {N : ℕ∞} (J : ArityAPI κ lam N) (h2 : (2 : ℕ∞) ≤ N) (β : Dom κ) :
    J.map1 (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) {β} =
      {w : Dom lam | w.1 = β.1} := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  let c1 : Fin 1 → Fin 2 := ![1]
  have hsing : ∀ {α : Ordinal.{0}} (b : Ordinal.{0}) (hb : b < α),
      ({x : Dom α | x.1 = b} : Set (Dom α)) =
        ({x : Dom α | x.1 < b})ᶜ ∩
          {x : Dom α | ¬ ∃ y : Dom α, ¬ (y.1 < b) ∧ y < x} := by
    intro α b hb
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_exists, not_and]
    constructor
    · intro hxb
      refine ⟨by rw [hxb]; exact lt_irrefl b, fun y hy hlt => hy (hxb ▸ hlt)⟩
    · rintro ⟨hnlt, hmin⟩
      rcases lt_trichotomy x.1 b with h | h | h
      · exact absurd h hnlt
      · exact h
      · exact absurd h (hmin ⟨b, hb⟩ (lt_irrefl b))
  have h1sing : ({v : Fin 1 → Dom κ | v 0 = β} : Set (Fin 1 → Dom κ)) =
      ({v : Fin 1 → Dom κ | v 0 < β})ᶜ ∩
        (proj (pullback c1 ({v : Fin 1 → Dom κ | v 0 < β})ᶜ ∩
          relTransp (relLt (Dom κ))))ᶜ := by
    ext v
    have hcomp1 : ∀ y, Fin.snoc v y ∘ c1 = ![y] := fun y => by
      funext i; fin_cases i; exact Fin.snoc_last (α := fun _ => Dom κ) y v
    have hsnoc0 : ∀ y : Dom κ, Fin.snoc (α := fun _ => Dom κ) v y (0 : Fin 2) = v 0 := fun y =>
      Fin.snoc_castSucc (α := fun _ => Dom κ) y v (0 : Fin 1)
    have hsnoc1 : ∀ y : Dom κ, Fin.snoc (α := fun _ => Dom κ) v y (1 : Fin 2) = y := fun y =>
      Fin.snoc_last (α := fun _ => Dom κ) y v
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, proj, pullback, relTransp, relLt,
      hcomp1, hsnoc0, hsnoc1, Matrix.cons_val_zero]
    have hs := congrArg (fun S => v 0 ∈ S) (hsing β.1 β.2)
    simpa [Subtype.ext_iff] using hs
  have hlam_sing : ({v : Fin 1 → Dom lam | (v 0).1 = β.1} : Set (Fin 1 → Dom lam)) =
      ({v : Fin 1 → Dom lam | (v 0).1 < β.1})ᶜ ∩
        (proj (pullback c1 ({v : Fin 1 → Dom lam | (v 0).1 < β.1})ᶜ ∩
          relTransp (relLt (Dom lam))))ᶜ := by
    ext v
    have hcomp1 : ∀ y : Dom lam, Fin.snoc v y ∘ c1 = ![y] := fun y => by
      funext i; fin_cases i; exact Fin.snoc_last (α := fun _ => Dom lam) y v
    have hsnoc0 : ∀ y : Dom lam, Fin.snoc (α := fun _ => Dom lam) v y (0 : Fin 2) = v 0 := fun y =>
      Fin.snoc_castSucc (α := fun _ => Dom lam) y v (0 : Fin 1)
    have hsnoc1 : ∀ y : Dom lam, Fin.snoc (α := fun _ => Dom lam) v y (1 : Fin 2) = y := fun y =>
      Fin.snoc_last (α := fun _ => Dom lam) y v
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, proj, pullback, relTransp, relLt,
      hcomp1, hsnoc0, hsnoc1, Matrix.cons_val_zero]
    constructor
    · intro hEq
      refine ⟨by rw [hEq]; exact lt_irrefl _, ?_⟩
      rintro ⟨y, hy, hlt⟩
      exact hy (hEq ▸ hlt)
    · rintro ⟨hnlt, hmin⟩
      rcases lt_trichotomy (v 0).1 β.1 with h | h | h
      · exact absurd h hnlt
      · exact h
      · exfalso
        have hβlam : β.1 < lam := lt_trans h (v 0).2
        exact hmin ⟨⟨β.1, hβlam⟩, lt_irrefl β.1, h⟩
  ext w
  change ![w] ∈ J.map 1 le_rfl h1 {v : Fin 1 → Dom κ | v 0 = β} ↔ w.1 = β.1
  rw [h1sing, J.map_inter, J.map_compl, J.map_compl, J.map_proj 1 le_rfl h2, J.map_inter,
    J.map_pullback 1 2 le_rfl (by omega) h1 h2, J.map_compl, J.map_transp h2, J.map_lt h2,
    J.map_init h1 β, ← hlam_sing]
  rfl

/-- If an arity-`≥ 2` API exists on `(κ, lam)` with `κ < lam`, then `κ` is closed under
ordinal successor: `β < κ → β + 1 < κ`. -/
theorem ArityAPI.succ_lt_of_lt {N : ℕ∞} (J : ArityAPI κ lam N) (h2 : (2 : ℕ∞) ≤ N)
    (hlt : κ < lam) (β : Dom κ) : β.1 + 1 < κ := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  by_contra hge
  have heq : β.1 + 1 = κ := le_antisymm (Order.succ_le_of_lt β.2) (not_lt.mp hge)
  have huniv : ({x : Dom κ | x < β} ∪ {β} : Set (Dom κ)) = Set.univ := by
    ext x
    simp only [mem_union, mem_setOf_eq, mem_singleton_iff, mem_univ, iff_true]
    have hx : x.1 ≤ β.1 := not_lt.mp fun h =>
      not_lt_of_ge (Order.succ_le_of_lt h) (by change x.1 < β.1 + 1; rw [heq]; exact x.2)
    rcases lt_or_eq_of_le hx with h | h
    · exact Or.inl h
    · exact Or.inr (Subtype.ext h)
  have hmap : J.map1 h1 {x : Dom κ | x < β} ∪ J.map1 h1 {β} = Set.univ := by
    rw [← J.map1_union h1, huniv, J.map1_univ h1]
  have hκ : (⟨κ, hlt⟩ : Dom lam) ∈ J.map1 h1 {x : Dom κ | x < β} ∪ J.map1 h1 {β} := by
    rw [hmap]; trivial
  rcases hκ with hlt' | heq'
  · have hinit := congrArg (fun S => ![⟨κ, hlt⟩] ∈ S) (J.map_init h1 β)
    have : κ < β.1 := hinit.mp hlt'
    exact not_lt_of_ge (le_of_lt β.2) this
  · rw [J.map1_singleton h2 β] at heq'
    exact ne_of_gt β.2 heq'

/-- For any `J` of arity `≥ 2` with `κ < lam`, the 1-type at `κ` contains every tail `{x | β < x}`. -/
theorem ArityAPI.tail_mem_typeOf_kappa {N : ℕ∞} (J : ArityAPI κ lam N) (h2 : (2 : ℕ∞) ≤ N)
    (hlt : κ < lam) (β : Dom κ) :
    {x : Dom κ | β < x} ∈
      (J.typeOf le_rfl (le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2) ![⟨κ, hlt⟩]).map
        (fun v => v 0) := by
  have h1 : (1 : ℕ∞) ≤ N := le_trans (by exact_mod_cast (show 1 ≤ 2 by omega)) h2
  change (⟨κ, hlt⟩ : Dom lam) ∈ J.map1 h1 {x : Dom κ | β < x}
  have hcompl : ({x : Dom κ | β < x} : Set (Dom κ)) = ({x | x < β} ∪ {β})ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
    constructor
    · intro h; exact ⟨not_lt_of_gt h, ne_of_gt h⟩
    · rintro ⟨h1', h2'⟩; exact lt_of_le_of_ne (not_lt.mp h1') (Ne.symm h2')
  rw [hcompl, J.map1_compl h1, J.map1_union h1, J.map1_singleton h2 β]
  rintro (h1' | h2')
  · have hinit := congrArg (fun S => ![⟨κ, hlt⟩] ∈ S) (J.map_init h1 β)
    have : κ < β.1 := hinit.mp h1'
    exact not_lt_of_ge (le_of_lt β.2) this
  · exact ne_of_gt β.2 h2'

/-- Natural offset of an ordinal `a` in `[κ, κ + ω)`. -/
noncomputable def natOff (κ a : Ordinal.{0}) (h1 : κ ≤ a) (h2 : a < κ + Ordinal.omega0) : ℕ :=
  (Ordinal.lt_omega0.mp (lt_of_add_lt_add_left (by rwa [Ordinal.add_sub_cancel_of_le h1]))).choose

theorem add_natOff (κ a : Ordinal.{0}) (h1 : κ ≤ a) (h2 : a < κ + Ordinal.omega0) :
    κ + (natOff κ a h1 h2 : Ordinal.{0}) = a := by
  have hspec := (Ordinal.lt_omega0.mp
    (lt_of_add_lt_add_left (by rwa [Ordinal.add_sub_cancel_of_le h1]))).choose_spec
  unfold natOff
  rw [← hspec, Ordinal.add_sub_cancel_of_le h1]

theorem natOff_add_nat (κ : Ordinal.{0}) (n : ℕ) :
    natOff κ (κ + n) le_self_add
      ((add_lt_add_iff_left κ).mpr (Ordinal.natCast_lt_omega0 n)) = n := by
  have h := add_natOff κ (κ + n) le_self_add
    ((add_lt_add_iff_left κ).mpr (Ordinal.natCast_lt_omega0 n))
  exact Nat.cast_injective (add_left_cancel h)

/-- Helper point `κ + n` inside `Dom lam` when `κ + ω ≤ lam`. -/
def κPlus (hlam : κ + Ordinal.omega0 ≤ lam) (n : ℕ) : Dom lam :=
  ⟨κ + n, lt_of_lt_of_le ((add_lt_add_iff_left κ).mpr (Ordinal.natCast_lt_omega0 n)) hlam⟩

/-- Order-preserving bijection `θ : Option (Dom lam) ≃ Dom lam` inserting `none` (`κ*`)
immediately between `κ` and `κ + 1`, shifting `[κ + 1, κ + ω)` up by `1`. -/
noncomputable def dupTheta (hlam : κ + Ordinal.omega0 ≤ lam) : Option (Dom lam) ≃ Dom lam where
  toFun s := match s with
    | none => κPlus hlam 1
    | some x =>
      if h : κ < x.1 ∧ x.1 < κ + Ordinal.omega0 then
        κPlus hlam (natOff κ x.1 (le_of_lt h.1) h.2 + 1)
      else x
  invFun y :=
    if h : κ < y.1 ∧ y.1 < κ + Ordinal.omega0 then
      if natOff κ y.1 (le_of_lt h.1) h.2 = 1 then none
      else some (κPlus hlam (natOff κ y.1 (le_of_lt h.1) h.2 - 1))
    else some y
  left_inv s := by
    cases s with
    | none =>
      have h1 : κ < (κPlus hlam 1).1 ∧ (κPlus hlam 1).1 < κ + Ordinal.omega0 :=
        ⟨by simp [κPlus], by simp [κPlus]⟩
      dsimp only
      rw [dif_pos h1]
      have hoff : natOff κ (κPlus hlam 1).1 (le_of_lt h1.1) h1.2 = 1 := natOff_add_nat κ 1
      rw [hoff]; simp
    | some x =>
      dsimp only
      by_cases h : κ < x.1 ∧ x.1 < κ + Ordinal.omega0
      · rw [dif_pos h]
        let n := natOff κ x.1 (le_of_lt h.1) h.2
        have hn : 1 ≤ n := by
          by_contra hn0
          have h0 : n = 0 := by omega
          have hx := add_natOff κ x.1 (le_of_lt h.1) h.2
          rw [show natOff κ x.1 (le_of_lt h.1) h.2 = 0 from h0, Nat.cast_zero, add_zero] at hx
          exact ne_of_gt h.1 hx.symm
        have h' : κ < (κPlus hlam (n + 1)).1 ∧ (κPlus hlam (n + 1)).1 < κ + Ordinal.omega0 := by
          refine ⟨?_, ?_⟩
          · simp only [κPlus]
            have hpos : (0 : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by
              exact_mod_cast Nat.succ_pos n
            exact lt_add_of_pos_right κ hpos
          · simp only [κPlus]; exact (add_lt_add_iff_left κ).mpr (Ordinal.natCast_lt_omega0 (n + 1))
        rw [dif_pos h']
        have hoff : natOff κ (κPlus hlam (n + 1)).1 (le_of_lt h'.1) h'.2 = n + 1 :=
          natOff_add_nat κ (n + 1)
        have hne : n + 1 ≠ 1 := by omega
        rw [hoff, if_neg hne, Nat.add_sub_cancel]
        congr 1
        apply Subtype.ext
        exact add_natOff κ x.1 (le_of_lt h.1) h.2
      · rw [dif_neg h, dif_neg h]
  right_inv y := by
    dsimp only
    by_cases h : κ < y.1 ∧ y.1 < κ + Ordinal.omega0
    · rw [dif_pos h]
      let n := natOff κ y.1 (le_of_lt h.1) h.2
      have hn : 1 ≤ n := by
        by_contra hn0
        have h0 : n = 0 := by omega
        have hy := add_natOff κ y.1 (le_of_lt h.1) h.2
        rw [show natOff κ y.1 (le_of_lt h.1) h.2 = 0 from h0, Nat.cast_zero, add_zero] at hy
        exact ne_of_gt h.1 hy.symm
      by_cases hn1 : n = 1
      · rw [if_pos hn1]
        dsimp only
        apply Subtype.ext
        have hy := add_natOff κ y.1 (le_of_lt h.1) h.2
        rw [show natOff κ y.1 (le_of_lt h.1) h.2 = 1 from hn1] at hy
        exact hy
      · rw [if_neg hn1]
        dsimp only
        have hn2 : 2 ≤ n := by omega
        have h' : κ < (κPlus hlam (n - 1)).1 ∧ (κPlus hlam (n - 1)).1 < κ + Ordinal.omega0 := by
          refine ⟨?_, ?_⟩
          · simp only [κPlus]
            have hpos : (0 : Ordinal.{0}) < ((n - 1 : ℕ) : Ordinal.{0}) := by
              exact_mod_cast (show 0 < n - 1 by omega)
            exact lt_add_of_pos_right κ hpos
          · simp only [κPlus]
            exact (add_lt_add_iff_left κ).mpr (Ordinal.natCast_lt_omega0 (n - 1))
        rw [dif_pos h']
        have hoff : natOff κ (κPlus hlam (n - 1)).1 (le_of_lt h'.1) h'.2 = n - 1 :=
          natOff_add_nat κ (n - 1)
        rw [hoff, Nat.sub_add_cancel hn]
        apply Subtype.ext
        exact add_natOff κ y.1 (le_of_lt h.1) h.2
    · rw [dif_neg h]
      dsimp only
      rw [dif_neg h]

/-- Projection `ρ : Option (Dom lam) → Dom lam` sending `none` (`κ*`) to `κ` and `some x` to `x`. -/
def dupRho (hlam : κ + Ordinal.omega0 ≤ lam) : Option (Dom lam) → Dom lam
  | none => κPlus hlam 0
  | some x => x

theorem dupTheta_lt_iff_dupRho (hlam : κ + Ordinal.omega0 ≤ lam) (s t : Option (Dom lam))
    (hne1 : ¬ (s = some (κPlus hlam 0) ∧ t = none))
    (hne2 : ¬ (s = none ∧ t = some (κPlus hlam 0))) :
    dupTheta hlam s < dupTheta hlam t ↔ dupRho hlam s < dupRho hlam t := by
  have hθ_le : ∀ x : Dom lam, x.1 ≤ κ → dupTheta hlam (some x) = x := fun x hx => by
    have hnot : ¬ (κ < x.1 ∧ x.1 < κ + Ordinal.omega0) := fun h => not_lt_of_ge hx h.1
    simp [dupTheta, hnot]
  have hθ_ge : ∀ x : Dom lam, κ + Ordinal.omega0 ≤ x.1 → dupTheta hlam (some x) = x := fun x hx => by
    have hnot : ¬ (κ < x.1 ∧ x.1 < κ + Ordinal.omega0) := fun h => not_lt_of_ge hx h.2
    simp [dupTheta, hnot]
  have hθ_mid : ∀ x : Dom lam, (h : κ < x.1 ∧ x.1 < κ + Ordinal.omega0) →
      (dupTheta hlam (some x)).1 = κ + ((natOff κ x.1 (le_of_lt h.1) h.2 + 1 : ℕ) : Ordinal.{0}) :=
    fun x h => by simp [dupTheta, h, κPlus]
  have hθ_mid_gt1 : ∀ x : Dom lam, κ < x.1 ∧ x.1 < κ + Ordinal.omega0 →
      κ + 1 < (dupTheta hlam (some x)).1 := by
    intro x h
    rw [hθ_mid x h]
    have hn : 1 ≤ natOff κ x.1 (le_of_lt h.1) h.2 := by
      by_contra h0
      have hz : natOff κ x.1 (le_of_lt h.1) h.2 = 0 := by omega
      have hx := add_natOff κ x.1 (le_of_lt h.1) h.2
      rw [hz, Nat.cast_zero, add_zero] at hx
      exact ne_of_gt h.1 hx.symm
    have hlt : (1 : Ordinal.{0}) < ((natOff κ x.1 (le_of_lt h.1) h.2 + 1 : ℕ) : Ordinal.{0}) := by
      exact_mod_cast (show 1 < natOff κ x.1 (le_of_lt h.1) h.2 + 1 by omega)
    exact (add_lt_add_iff_left κ).mpr hlt
  have hθ_mid_ltω : ∀ x : Dom lam, κ < x.1 ∧ x.1 < κ + Ordinal.omega0 →
      (dupTheta hlam (some x)).1 < κ + Ordinal.omega0 := by
    intro x h
    rw [hθ_mid x h]
    exact (add_lt_add_iff_left κ).mpr (Ordinal.natCast_lt_omega0 _)
  cases s with
  | none =>
    cases t with
    | none => simp [dupRho]
    | some y =>
      have hyne : y.1 ≠ κ := fun h => hne2 ⟨rfl, congrArg some (Subtype.ext (by simpa [κPlus] using h))⟩
      simp only [dupRho, κPlus, Nat.cast_zero, add_zero]
      change (κ + (1 : ℕ) : Ordinal.{0}) < (dupTheta hlam (some y)).1 ↔ κ < y.1
      rw [Nat.cast_one]
      rcases lt_trichotomy y.1 κ with hlt | heq | hgt
      · rw [hθ_le y (le_of_lt hlt)]
        constructor
        · intro h; exact absurd (lt_trans (lt_add_of_pos_right κ zero_lt_one) h) (not_lt_of_gt hlt)
        · intro h; exact absurd h (not_lt_of_gt hlt)
      · exact absurd heq hyne
      · by_cases hω : y.1 < κ + Ordinal.omega0
        · exact ⟨fun _ => hgt, fun _ => hθ_mid_gt1 y ⟨hgt, hω⟩⟩
        · rw [hθ_ge y (not_lt.mp hω)]
          have h1ltω : κ + 1 < κ + Ordinal.omega0 :=
            (add_lt_add_iff_left κ).mpr (by simp)
          exact ⟨fun _ => hgt, fun _ => lt_of_lt_of_le h1ltω (not_lt.mp hω)⟩
  | some x =>
    cases t with
    | none =>
      have hxne : x.1 ≠ κ := fun h => hne1 ⟨congrArg some (Subtype.ext (by simpa [κPlus] using h)), rfl⟩
      simp only [dupRho, κPlus, Nat.cast_zero, add_zero]
      change (dupTheta hlam (some x)).1 < (κ + (1 : ℕ) : Ordinal.{0}) ↔ x.1 < κ
      rw [Nat.cast_one]
      rcases lt_trichotomy x.1 κ with hlt | heq | hgt
      · rw [hθ_le x (le_of_lt hlt)]
        exact ⟨fun _ => hlt, fun _ => lt_trans hlt (lt_add_of_pos_right κ zero_lt_one)⟩
      · exact absurd heq hxne
      · by_cases hω : x.1 < κ + Ordinal.omega0
        · exact ⟨fun h => absurd (lt_trans (hθ_mid_gt1 x ⟨hgt, hω⟩) h) (lt_irrefl _),
            fun h => absurd h (not_lt_of_gt hgt)⟩
        · rw [hθ_ge x (not_lt.mp hω)]
          have h1ltω : κ + 1 < κ + Ordinal.omega0 :=
            (add_lt_add_iff_left κ).mpr (by simp)
          exact ⟨fun h => absurd (lt_of_lt_of_le (lt_trans h h1ltω) (not_lt.mp hω)) (lt_irrefl _),
            fun h => absurd h (not_lt_of_gt hgt)⟩
    | some y =>
      simp only [dupRho]
      change (dupTheta hlam (some x)).1 < (dupTheta hlam (some y)).1 ↔ x.1 < y.1
      by_cases hx1 : x.1 ≤ κ
      · rw [hθ_le x hx1]
        by_cases hy1 : y.1 ≤ κ
        · rw [hθ_le y hy1]
        · have hygt : κ < y.1 := not_le.mp hy1
          by_cases hy2 : y.1 < κ + Ordinal.omega0
          · have h1 := lt_of_le_of_lt hx1 (lt_trans (lt_add_of_pos_right κ zero_lt_one) (hθ_mid_gt1 y ⟨hygt, hy2⟩))
            exact ⟨fun _ => lt_of_le_of_lt hx1 hygt, fun _ => h1⟩
          · rw [hθ_ge y (not_lt.mp hy2)]
      · have hxgt : κ < x.1 := not_le.mp hx1
        by_cases hx2 : x.1 < κ + Ordinal.omega0
        · by_cases hy1 : y.1 ≤ κ
          · rw [hθ_le y hy1]
            have hgt' := lt_of_le_of_lt hy1 (lt_trans (lt_add_of_pos_right κ zero_lt_one) (hθ_mid_gt1 x ⟨hxgt, hx2⟩))
            exact ⟨fun h => absurd (lt_trans hgt' h) (lt_irrefl _),
              fun h => absurd (lt_of_lt_of_le h hy1) (not_lt_of_gt hxgt)⟩
          · have hygt : κ < y.1 := not_le.mp hy1
            by_cases hy2 : y.1 < κ + Ordinal.omega0
            · rw [hθ_mid x ⟨hxgt, hx2⟩, hθ_mid y ⟨hygt, hy2⟩]
              have hxe := add_natOff κ x.1 (le_of_lt hxgt) hx2
              have hye := add_natOff κ y.1 (le_of_lt hygt) hy2
              constructor
              · intro h
                have hlt : natOff κ x.1 (le_of_lt hxgt) hx2 + 1 < natOff κ y.1 (le_of_lt hygt) hy2 + 1 := by
                  exact_mod_cast lt_of_add_lt_add_left h
                rw [← hxe, ← hye]
                exact (add_lt_add_iff_left κ).mpr (by exact_mod_cast Nat.lt_of_succ_lt_succ hlt)
              · intro h
                rw [← hxe, ← hye] at h
                have hlt : natOff κ x.1 (le_of_lt hxgt) hx2 < natOff κ y.1 (le_of_lt hygt) hy2 := by
                  exact_mod_cast lt_of_add_lt_add_left h
                exact (add_lt_add_iff_left κ).mpr (by exact_mod_cast Nat.succ_lt_succ hlt)
            · rw [hθ_ge y (not_lt.mp hy2)]
              exact ⟨fun _ => lt_of_lt_of_le hx2 (not_lt.mp hy2),
                fun _ => lt_of_lt_of_le (hθ_mid_ltω x ⟨hxgt, hx2⟩) (not_lt.mp hy2)⟩
        · rw [hθ_ge x (not_lt.mp hx2)]
          by_cases hy1 : y.1 ≤ κ
          · rw [hθ_le y hy1]
          · have hygt : κ < y.1 := not_le.mp hy1
            by_cases hy2 : y.1 < κ + Ordinal.omega0
            · exact ⟨fun h => absurd (lt_of_lt_of_le (lt_trans h (hθ_mid_ltω y ⟨hygt, hy2⟩)) (not_lt.mp hx2)) (lt_irrefl _),
                fun h => absurd (lt_of_lt_of_le (lt_trans h hy2) (not_lt.mp hx2)) (lt_irrefl _)⟩
            · rw [hθ_ge y (not_lt.mp hy2)]

/-- **Theorem A (Construction)**: Given `J : AllArityAPI κ lam` with `κ + ω ≤ lam`,
duplicating `κ` into `κ < κ*` with 2-type `U ⊗ U` produces a valid `BinaryAPI κ lam`
(`ArityAPI κ lam 2`) satisfying `(T1)–(T6)` up to arity `2`. -/
noncomputable def dupBinaryAPI (J : AllArityAPI κ lam) (hlam : κ + Ordinal.omega0 ≤ lam) :
    BinaryAPI κ lam := by
  have hκlt : κ < lam := lt_of_lt_of_le (lt_add_of_pos_right κ Ordinal.omega0_pos) hlam
  let κPt : Dom lam := κPlus hlam 0
  have hκPt_val : κPt = ⟨κ, hκlt⟩ := Subtype.ext (by simp [κPt, κPlus])
  let U : Ultrafilter (Dom κ) :=
    (J.typeOf le_rfl le_top ![κPt]).map (fun v => v 0)
  have hU_univ : Set.univ ∈ U := U.univ_sets
  have hU_mem : ∀ X : Set (Dom κ), X ∈ U ↔ κPt ∈ J.map1 le_top X := fun X => Iff.rfl
  have hU_tail : ∀ β : Dom κ, {x : Dom κ | β < x} ∈ U := fun β => by
    rw [hU_mem, hκPt_val]
    exact J.tail_mem_typeOf_kappa le_top hκlt β
  let θ := dupTheta hlam
  let ρ := dupRho hlam
  let pairUF : Option (Dom lam) → Option (Dom lam) → Ultrafilter (Fin 2 → Dom κ) :=
    fun s t =>
      if s = some κPt ∧ t = none then
        Ultrafilter.ofComplNotMemIff
          { sets := {R | {x : Dom κ | {y : Dom κ | ![x, y] ∈ R} ∈ U} ∈ U}
            univ_sets := by simp [hU_univ]
            sets_of_superset := fun hR hsub =>
              U.sets_of_superset hR (fun x hx => U.sets_of_superset hx (fun y hy => hsub hy))
            inter_sets := fun hR hS => by
              have hi := U.inter_sets hR hS
              refine U.sets_of_superset hi (fun x ⟨hx1, hx2⟩ => ?_)
              exact U.inter_sets hx1 hx2 }
          (fun R => by
            change {x | {y | ![x, y] ∈ Rᶜ} ∈ U} ∉ U ↔ {x | {y | ![x, y] ∈ R} ∈ U} ∈ U
            have hset : {x : Dom κ | {y : Dom κ | ![x, y] ∈ Rᶜ} ∈ U} =
                ({x : Dom κ | {y : Dom κ | ![x, y] ∈ R} ∈ U})ᶜ := by
              ext x
              simp only [mem_setOf_eq, mem_compl_iff]
              exact Ultrafilter.compl_mem_iff_notMem
            rw [hset, Ultrafilter.compl_mem_iff_notMem, not_not])
      else if s = none ∧ t = some κPt then
        Ultrafilter.ofComplNotMemIff
          { sets := {R | {y : Dom κ | {x : Dom κ | ![x, y] ∈ R} ∈ U} ∈ U}
            univ_sets := by simp [hU_univ]
            sets_of_superset := fun hR hsub =>
              U.sets_of_superset hR (fun y hy => U.sets_of_superset hy (fun x hx => hsub hx))
            inter_sets := fun hR hS => by
              have hi := U.inter_sets hR hS
              refine U.sets_of_superset hi (fun y ⟨hy1, hy2⟩ => ?_)
              exact U.inter_sets hy1 hy2 }
          (fun R => by
            change {y | {x | ![x, y] ∈ Rᶜ} ∈ U} ∉ U ↔ {y | {x | ![x, y] ∈ R} ∈ U} ∈ U
            have hset : {y : Dom κ | {x : Dom κ | ![x, y] ∈ Rᶜ} ∈ U} =
                ({y : Dom κ | {x : Dom κ | ![x, y] ∈ R} ∈ U})ᶜ := by
              ext y
              simp only [mem_setOf_eq, mem_compl_iff]
              exact Ultrafilter.compl_mem_iff_notMem
            rw [hset, Ultrafilter.compl_mem_iff_notMem, not_not])
      else
        J.typeOf (by omega) le_top ![ρ s, ρ t]
  let mapFn : ∀ (n : ℕ), 1 ≤ n → (n : ℕ∞) ≤ 2 → Set (Fin n → Dom κ) → Set (Fin n → Dom lam) :=
    fun n hn hN X =>
      match n, hn, hN, X with
      | 1, _, _, X => {w | ![ρ (θ.symm (w 0))] ∈ J.map 1 le_rfl le_top X}
      | 2, _, _, R => {w | R ∈ pairUF (θ.symm (w 0)) (θ.symm (w 1))}
      | 0, hn, _, _ => absurd hn (by omega)
      | n + 3, _, hN, _ => absurd (show n + 3 ≤ 2 by exact_mod_cast hN) (by omega)
  have hmap1_eq : ∀ X : Set (Fin 1 → Dom κ),
      mapFn 1 le_rfl (by decide) X = {w | ![ρ (θ.symm (w 0))] ∈ J.map 1 le_rfl le_top X} :=
    fun _ => rfl
  have hmap2_eq : ∀ R : Set (Fin 2 → Dom κ),
      mapFn 2 (by omega) le_rfl R = {w | R ∈ pairUF (θ.symm (w 0)) (θ.symm (w 1))} :=
    fun _ => rfl
  have hU_set1 : ∀ X : Set (Fin 1 → Dom κ),
      {x : Dom κ | ![x] ∈ X} ∈ U ↔ ![κPt] ∈ J.map 1 le_rfl le_top X := fun X => by
    have hX : {v : Fin 1 → Dom κ | v 0 ∈ {x : Dom κ | ![x] ∈ X}} = X := by
      ext v; simp [show ![v 0] = v by ext i; fin_cases i; rfl]
    change ![κPt] ∈ J.map 1 le_rfl le_top {v : Fin 1 → Dom κ | v 0 ∈ {x : Dom κ | ![x] ∈ X}} ↔ _
    rw [hX]
  have hdiag_pair : ∀ (s t : Option (Dom lam)) (R : Set (Fin 2 → Dom κ)),
      {v : Fin 2 → Dom κ | ![v 0, v 0] ∈ R} ∈ pairUF s t ↔
        ![ρ s, ρ s] ∈ J.map 2 (by omega) le_top R := by
    intro s t R
    have hdiag_set : {x : Dom κ | ![x, x] ∈ R} ∈ U ↔ ![κPt, κPt] ∈ J.map 2 (by omega) le_top R := by
      let δ : Fin 2 → Fin 1 := ![0, 0]
      have hpull : pullback δ R = {v : Fin 1 → Dom κ | ![v 0, v 0] ∈ R} := by
        ext v
        have : v ∘ δ = ![v 0, v 0] := by ext i; fin_cases i <;> rfl
        simp [pullback, this]
      have hJ := congrArg (fun S => ![κPt] ∈ S) (J.map_pullback 2 1 (by omega) le_rfl le_top le_top δ R)
      have hcomp : ![κPt] ∘ δ = ![κPt, κPt] := by ext i; fin_cases i <;> rfl
      rw [hpull, pullback, mem_setOf_eq, hcomp] at hJ
      exact iff_of_eq hJ
    dsimp only [pairUF]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩
      change {x | {y : Dom κ | ![x, x] ∈ R} ∈ U} ∈ U ↔ ![κPt, κPt] ∈ J.map 2 (by omega) le_top R
      have hconst : {x : Dom κ | {y : Dom κ | ![x, x] ∈ R} ∈ U} = {x : Dom κ | ![x, x] ∈ R} := by
        ext x
        by_cases hx : ![x, x] ∈ R
        · simp [hx, hU_univ]
        · simp [hx, Ultrafilter.empty_notMem]
      rw [hconst, hdiag_set]
    · rcases h2 with ⟨rfl, rfl⟩
      change {y : Dom κ | {x : Dom κ | ![x, x] ∈ R} ∈ U} ∈ U ↔ ![κPt, κPt] ∈ J.map 2 (by omega) le_top R
      have hconst : {y : Dom κ | {x : Dom κ | ![x, x] ∈ R} ∈ U} =
          if {x : Dom κ | ![x, x] ∈ R} ∈ U then Set.univ else ∅ := by
        ext y; split_ifs with h <;> simp [h]
      rw [hconst]
      split_ifs with h
      · exact ⟨fun _ => hdiag_set.mp h, fun _ => U.univ_sets⟩
      · exact ⟨fun h' => absurd h' Ultrafilter.empty_notMem, fun h' => absurd (hdiag_set.mpr h') h⟩
    · have hJ := congrArg (fun S => ![ρ s, ρ t] ∈ S)
        (J.map_pullback 2 2 (by omega) (by omega) le_top le_top ![0, 0] R)
      have hpull : pullback (![0, 0] : Fin 2 → Fin 2) R = {v : Fin 2 → Dom κ | ![v 0, v 0] ∈ R} := by
        ext v
        have : v ∘ (![0, 0] : Fin 2 → Fin 2) = ![v 0, v 0] := by ext i; fin_cases i <;> rfl
        simp [pullback, this]
      have hcomp : ![ρ s, ρ t] ∘ (![0, 0] : Fin 2 → Fin 2) = ![ρ s, ρ s] := by
        ext i; fin_cases i <;> rfl
      rw [hpull, pullback, mem_setOf_eq, hcomp] at hJ
      exact iff_of_eq hJ
  have hdiag1_pair : ∀ (s t : Option (Dom lam)) (R : Set (Fin 2 → Dom κ)),
      {v : Fin 2 → Dom κ | ![v 1, v 1] ∈ R} ∈ pairUF s t ↔
        ![ρ t, ρ t] ∈ J.map 2 (by omega) le_top R := by
    intro s t R
    have hdiag_set : {x : Dom κ | ![x, x] ∈ R} ∈ U ↔ ![κPt, κPt] ∈ J.map 2 (by omega) le_top R := by
      let δ : Fin 2 → Fin 1 := ![0, 0]
      have hpull : pullback δ R = {v : Fin 1 → Dom κ | ![v 0, v 0] ∈ R} := by
        ext v
        have : v ∘ δ = ![v 0, v 0] := by ext i; fin_cases i <;> rfl
        simp [pullback, this]
      have hJ := congrArg (fun S => ![κPt] ∈ S) (J.map_pullback 2 1 (by omega) le_rfl le_top le_top δ R)
      have hcomp : ![κPt] ∘ δ = ![κPt, κPt] := by ext i; fin_cases i <;> rfl
      rw [hpull, pullback, mem_setOf_eq, hcomp] at hJ
      exact iff_of_eq hJ
    dsimp only [pairUF]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩
      change {x : Dom κ | {y : Dom κ | ![y, y] ∈ R} ∈ U} ∈ U ↔ ![κPt, κPt] ∈ J.map 2 (by omega) le_top R
      have hconst : {x : Dom κ | {y : Dom κ | ![y, y] ∈ R} ∈ U} =
          if {y : Dom κ | ![y, y] ∈ R} ∈ U then Set.univ else ∅ := by
        ext x; split_ifs with h <;> simp [h]
      rw [hconst]
      split_ifs with h
      · exact ⟨fun _ => hdiag_set.mp h, fun _ => U.univ_sets⟩
      · exact ⟨fun h' => absurd h' Ultrafilter.empty_notMem, fun h' => absurd (hdiag_set.mpr h') h⟩
    · rcases h2 with ⟨rfl, rfl⟩
      change {y : Dom κ | {x : Dom κ | ![y, y] ∈ R} ∈ U} ∈ U ↔ ![κPt, κPt] ∈ J.map 2 (by omega) le_top R
      have hconst : {y : Dom κ | {x : Dom κ | ![y, y] ∈ R} ∈ U} = {y : Dom κ | ![y, y] ∈ R} := by
        ext y
        by_cases hy : ![y, y] ∈ R
        · simp [hy, hU_univ]
        · simp [hy, Ultrafilter.empty_notMem]
      rw [hconst, hdiag_set]
    · have hJ := congrArg (fun S => ![ρ s, ρ t] ∈ S)
        (J.map_pullback 2 2 (by omega) (by omega) le_top le_top ![1, 1] R)
      have hpull : pullback (![1, 1] : Fin 2 → Fin 2) R = {v : Fin 2 → Dom κ | ![v 1, v 1] ∈ R} := by
        ext v
        have : v ∘ (![1, 1] : Fin 2 → Fin 2) = ![v 1, v 1] := by ext i; fin_cases i <;> rfl
        simp [pullback, this]
      have hcomp : ![ρ s, ρ t] ∘ (![1, 1] : Fin 2 → Fin 2) = ![ρ t, ρ t] := by
        ext i; fin_cases i <;> rfl
      rw [hpull, pullback, mem_setOf_eq, hcomp] at hJ
      exact iff_of_eq hJ
  refine
    { map := mapFn
      map_univ := fun n hn hN => by
        have hn2 : n = 1 ∨ n = 2 := by
          have : n ≤ 2 := by exact_mod_cast hN
          omega
        rcases hn2 with rfl | rfl
        · rw [hmap1_eq]; ext w; simp [J.map_univ]
        · rw [hmap2_eq]; ext w; exact ⟨fun _ => trivial, fun _ => (pairUF _ _).univ_sets⟩
      map_inter := fun n hn hN X Y => by
        have hn2 : n = 1 ∨ n = 2 := by
          have : n ≤ 2 := by exact_mod_cast hN
          omega
        rcases hn2 with rfl | rfl
        · rw [hmap1_eq, hmap1_eq, hmap1_eq]; ext w; simp [J.map_inter]
        · rw [hmap2_eq, hmap2_eq, hmap2_eq]; ext w; exact Filter.inter_mem_iff
      map_compl := fun n hn hN X => by
        have hn2 : n = 1 ∨ n = 2 := by
          have : n ≤ 2 := by exact_mod_cast hN
          omega
        rcases hn2 with rfl | rfl
        · rw [hmap1_eq, hmap1_eq]; ext w; simp [J.map_compl]
        · rw [hmap2_eq, hmap2_eq]; ext w; simp [Ultrafilter.compl_mem_iff_notMem]
      map_pullback := fun n m hn hm hNn hNm σ X => by
        have hn2 : n = 1 ∨ n = 2 := by
          have : n ≤ 2 := by exact_mod_cast hNn
          omega
        have hm2 : m = 1 ∨ m = 2 := by
          have : m ≤ 2 := by exact_mod_cast hNm
          omega
        rcases hn2 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · -- 1 → 1
          have hσ : σ = id := by funext i; fin_cases i; exact Subsingleton.elim _ _
          subst hσ; ext w; simp [pullback]
        · -- 1 → 2
          rw [hmap2_eq, hmap1_eq]
          have hσ : σ = ![0] ∨ σ = ![1] := by
            have h0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize ha : σ 0 = a; fin_cases a <;> simp
            rcases h0 with h0 | h1
            · left; funext i; fin_cases i; exact h0
            · right; funext i; fin_cases i; exact h1
          rcases hσ with rfl | rfl
          · ext w
            simp only [pullback, mem_setOf_eq]
            have hpull : {v : Fin 2 → Dom κ | v ∘ ![0] ∈ X} = {v : Fin 2 → Dom κ | ![v 0] ∈ X} := by
              ext v; simp [show v ∘ ![0] = ![v 0] by ext i; fin_cases i; rfl]
            have hcomp : w ∘ ![0] = ![w 0] := by ext i; fin_cases i; rfl
            rw [hpull, hcomp]
            dsimp only [pairUF]
            split_ifs with h1 h2
            · rcases h1 with ⟨hs, _⟩
              have hconst : {x : Dom κ | {y : Dom κ | ![x] ∈ X} ∈ U} = {x : Dom κ | ![x] ∈ X} := by
                ext x; by_cases hx : ![x] ∈ X <;> simp [hx, hU_univ, Ultrafilter.empty_notMem]
              change {x | {y : Dom κ | ![x] ∈ X} ∈ U} ∈ U ↔ ![ρ (θ.symm (w 0))] ∈ J.map 1 le_rfl le_top X
              rw [hconst, hs, hU_set1]; rfl
            · rcases h2 with ⟨hs, _⟩
              have hconst : {y : Dom κ | {x : Dom κ | ![x] ∈ X} ∈ U} =
                  if {x : Dom κ | ![x] ∈ X} ∈ U then Set.univ else ∅ := by
                ext y; split_ifs with h <;> simp [h]
              change {y : Dom κ | {x : Dom κ | ![x] ∈ X} ∈ U} ∈ U ↔ ![ρ (θ.symm (w 0))] ∈ J.map 1 le_rfl le_top X
              rw [hconst, hs]
              split_ifs with h
              · exact ⟨fun _ => (hU_set1 X).mp h, fun _ => U.univ_sets⟩
              · exact ⟨fun h' => absurd h' Ultrafilter.empty_notMem, fun h' => absurd ((hU_set1 X).mpr h') h⟩
            · have hJ := congrArg (fun S => ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∈ S)
                (J.map_pullback 1 2 le_rfl (by omega) le_top le_top ![0] X)
              have hcomp2 : ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∘ ![0] = ![ρ (θ.symm (w 0))] := by
                ext i; fin_cases i; rfl
              rw [pullback, hpull, pullback, mem_setOf_eq, hcomp2] at hJ
              exact iff_of_eq hJ
          · ext w
            simp only [pullback, mem_setOf_eq]
            have hpull : {v : Fin 2 → Dom κ | v ∘ ![1] ∈ X} = {v : Fin 2 → Dom κ | ![v 1] ∈ X} := by
              ext v; simp [show v ∘ ![1] = ![v 1] by ext i; fin_cases i; rfl]
            have hcomp : w ∘ ![1] = ![w 1] := by ext i; fin_cases i; rfl
            rw [hpull, hcomp]
            dsimp only [pairUF]
            split_ifs with h1 h2
            · rcases h1 with ⟨_, ht⟩
              have hconst : {x : Dom κ | {y : Dom κ | ![y] ∈ X} ∈ U} =
                  if {y : Dom κ | ![y] ∈ X} ∈ U then Set.univ else ∅ := by
                ext x; split_ifs with h <;> simp [h]
              change {x : Dom κ | {y : Dom κ | ![y] ∈ X} ∈ U} ∈ U ↔ ![ρ (θ.symm (w 1))] ∈ J.map 1 le_rfl le_top X
              rw [hconst, ht]
              split_ifs with h
              · exact ⟨fun _ => (hU_set1 X).mp h, fun _ => U.univ_sets⟩
              · exact ⟨fun h' => absurd h' Ultrafilter.empty_notMem, fun h' => absurd ((hU_set1 X).mpr h') h⟩
            · rcases h2 with ⟨_, ht⟩
              have hconst : {y : Dom κ | {x : Dom κ | ![y] ∈ X} ∈ U} = {y : Dom κ | ![y] ∈ X} := by
                ext y; by_cases hy : ![y] ∈ X <;> simp [hy, hU_univ, Ultrafilter.empty_notMem]
              change {y | {x : Dom κ | ![y] ∈ X} ∈ U} ∈ U ↔ ![ρ (θ.symm (w 1))] ∈ J.map 1 le_rfl le_top X
              rw [hconst, ht, hU_set1]; rfl
            · have hJ := congrArg (fun S => ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∈ S)
                (J.map_pullback 1 2 le_rfl (by omega) le_top le_top ![1] X)
              have hcomp2 : ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∘ ![1] = ![ρ (θ.symm (w 1))] := by
                ext i; fin_cases i; rfl
              rw [pullback, hpull, pullback, mem_setOf_eq, hcomp2] at hJ
              exact iff_of_eq hJ
        · -- 2 → 1
          rw [hmap1_eq, hmap2_eq]
          have hσ : σ = ![0, 0] := by funext i; exact Subsingleton.elim _ _
          subst hσ
          ext w
          simp only [pullback, mem_setOf_eq]
          have hcomp : w ∘ (![0, 0] : Fin 2 → Fin 1) = ![w 0, w 0] := by ext i; fin_cases i <;> rfl
          rw [hcomp]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hne1 : ¬ (θ.symm (w 0) = some κPt ∧ θ.symm (w 0) = none) := fun ⟨h1, h2⟩ => by
            rw [h1] at h2; cases h2
          have hne2 : ¬ (θ.symm (w 0) = none ∧ θ.symm (w 0) = some κPt) := fun ⟨h1, h2⟩ => by
            rw [h1] at h2; cases h2
          dsimp only [pairUF]
          rw [if_neg hne1, if_neg hne2]
          have hJ := congrArg (fun S => ![ρ (θ.symm (w 0))] ∈ S)
            (J.map_pullback 2 1 (by omega) le_rfl le_top le_top ![0, 0] X)
          have hcomp2 : ![ρ (θ.symm (w 0))] ∘ (![0, 0] : Fin 2 → Fin 1) =
              ![ρ (θ.symm (w 0)), ρ (θ.symm (w 0))] := by ext i; fin_cases i <;> rfl
          simp only [pullback, mem_setOf_eq, hcomp2] at hJ
          exact iff_of_eq hJ
        · -- 2 → 2
          rw [hmap2_eq, hmap2_eq]
          have hσ : σ = ![0, 1] ∨ σ = ![1, 0] ∨ σ = ![0, 0] ∨ σ = ![1, 1] := by
            have h0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize ha : σ 0 = a; fin_cases a <;> simp
            have h1 : σ 1 = 0 ∨ σ 1 = 1 := by generalize hb : σ 1 = b; fin_cases b <;> simp
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
            · left; funext i; fin_cases i <;> simp [h0, h1]
            · right; left; funext i; fin_cases i <;> simp [h0, h1]
            · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
          rcases hσ with rfl | rfl | rfl | rfl
          · ext w
            have hX : pullback (![0, 1] : Fin 2 → Fin 2) X = X := by
              ext v
              have hv : v ∘ (![0, 1] : Fin 2 → Fin 2) = v := by ext i; fin_cases i <;> rfl
              simp [pullback, hv]
            have hw : w ∘ (![0, 1] : Fin 2 → Fin 2) = w := by ext i; fin_cases i <;> rfl
            simp only [pullback, mem_setOf_eq] at hX ⊢
            rw [hX, hw]
          · ext w
            simp only [pullback, mem_setOf_eq]
            have hpull : {v : Fin 2 → Dom κ | v ∘ (![1, 0] : Fin 2 → Fin 2) ∈ X} = relTransp X := by
              ext v
              have : v ∘ (![1, 0] : Fin 2 → Fin 2) = ![v 1, v 0] := by ext i; fin_cases i <;> rfl
              simp [relTransp, this]
            have hw : w ∘ (![1, 0] : Fin 2 → Fin 2) = ![w 1, w 0] := by ext i; fin_cases i <;> rfl
            rw [hpull, hw]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            dsimp only [pairUF]
            by_cases h1 : θ.symm (w 0) = some κPt ∧ θ.symm (w 1) = none
            · rcases h1 with ⟨hs, ht⟩
              have h1' : ¬ (θ.symm (w 1) = some κPt ∧ θ.symm (w 0) = none) := by rw [ht]; simp
              have h2' : θ.symm (w 1) = none ∧ θ.symm (w 0) = some κPt := ⟨ht, hs⟩
              rw [if_pos ⟨hs, ht⟩, if_neg h1', if_pos h2']
              rfl
            · by_cases h2 : θ.symm (w 0) = none ∧ θ.symm (w 1) = some κPt
              · rcases h2 with ⟨hs, ht⟩
                have h1' : θ.symm (w 1) = some κPt ∧ θ.symm (w 0) = none := ⟨ht, hs⟩
                rw [if_neg h1, if_pos ⟨hs, ht⟩, if_pos h1']
                rfl
              · have h1' : ¬ (θ.symm (w 1) = some κPt ∧ θ.symm (w 0) = none) :=
                  fun ⟨a, b⟩ => h2 ⟨b, a⟩
                have h2' : ¬ (θ.symm (w 1) = none ∧ θ.symm (w 0) = some κPt) :=
                  fun ⟨a, b⟩ => h1 ⟨b, a⟩
                rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']
                change ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∈ J.map 2 (by omega) le_top (relTransp X) ↔
                  ![ρ (θ.symm (w 1)), ρ (θ.symm (w 0))] ∈ J.map 2 (by omega) le_top X
                rw [J.map_transp le_top]
                rfl
          · ext w
            simp only [pullback, mem_setOf_eq]
            have hpull : {v : Fin 2 → Dom κ | v ∘ (![0, 0] : Fin 2 → Fin 2) ∈ X} =
                {v : Fin 2 → Dom κ | ![v 0, v 0] ∈ X} := by
              ext v
              have : v ∘ (![0, 0] : Fin 2 → Fin 2) = ![v 0, v 0] := by ext i; fin_cases i <;> rfl
              simp [this]
            have hw : w ∘ (![0, 0] : Fin 2 → Fin 2) = ![w 0, w 0] := by ext i; fin_cases i <;> rfl
            rw [hpull, hw, hdiag_pair]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have hne1 : ¬ (θ.symm (w 0) = some κPt ∧ θ.symm (w 0) = none) := fun ⟨a, b⟩ => by rw [a] at b; cases b
            have hne2 : ¬ (θ.symm (w 0) = none ∧ θ.symm (w 0) = some κPt) := fun ⟨a, b⟩ => by rw [a] at b; cases b
            dsimp only [pairUF]
            rw [if_neg hne1, if_neg hne2]
            rfl
          · ext w
            simp only [pullback, mem_setOf_eq]
            have hpull : {v : Fin 2 → Dom κ | v ∘ (![1, 1] : Fin 2 → Fin 2) ∈ X} =
                {v : Fin 2 → Dom κ | ![v 1, v 1] ∈ X} := by
              ext v
              have : v ∘ (![1, 1] : Fin 2 → Fin 2) = ![v 1, v 1] := by ext i; fin_cases i <;> rfl
              simp [this]
            have hw : w ∘ (![1, 1] : Fin 2 → Fin 2) = ![w 1, w 1] := by ext i; fin_cases i <;> rfl
            rw [hpull, hw, hdiag1_pair]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have hne1 : ¬ (θ.symm (w 1) = some κPt ∧ θ.symm (w 1) = none) := fun ⟨a, b⟩ => by rw [a] at b; cases b
            have hne2 : ¬ (θ.symm (w 1) = none ∧ θ.symm (w 1) = some κPt) := fun ⟨a, b⟩ => by rw [a] at b; cases b
            dsimp only [pairUF]
            rw [if_neg hne1, if_neg hne2]
            rfl
      map_eq := fun _ => by
        rw [hmap2_eq]
        ext w
        simp only [mem_setOf_eq, relId]
        dsimp only [pairUF]
        split_ifs with h1 h2
        · rcases h1 with ⟨hs, ht⟩
          have hneq : w 0 ≠ w 1 := fun h => by rw [h, ht] at hs; cases hs
          have hnot : {x : Dom κ | {y : Dom κ | x = y} ∈ U} ∉ U := by
            have hempty : {x : Dom κ | {y : Dom κ | x = y} ∈ U} = ∅ := by
              ext x
              simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
              intro hmem
              have hdisj := U.inter_sets hmem (hU_tail x)
              have hbot : ({y : Dom κ | x = y} ∩ {y : Dom κ | x < y}) = ∅ := by
                ext y; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
                rintro ⟨rfl, hlt⟩; exact lt_irrefl x hlt
              rw [hbot] at hdisj
              exact Ultrafilter.empty_notMem hdisj
            rw [hempty]; exact Ultrafilter.empty_notMem
          exact ⟨fun h => absurd h hnot, fun h => absurd h hneq⟩
        · rcases h2 with ⟨hs, ht⟩
          have hneq : w 0 ≠ w 1 := fun h => by rw [h, ht] at hs; cases hs
          have hnot : {y : Dom κ | {x : Dom κ | x = y} ∈ U} ∉ U := by
            have hempty : {y : Dom κ | {x : Dom κ | x = y} ∈ U} = ∅ := by
              ext y
              simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
              intro hmem
              have hdisj := U.inter_sets hmem (hU_tail y)
              have hbot : ({x : Dom κ | x = y} ∩ {x : Dom κ | y < x}) = ∅ := by
                ext x; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
                rintro ⟨rfl, hlt⟩; exact lt_irrefl x hlt
              rw [hbot] at hdisj
              exact Ultrafilter.empty_notMem hdisj
            rw [hempty]; exact Ultrafilter.empty_notMem
          exact ⟨fun h => absurd h hnot, fun h => absurd h hneq⟩
        · change ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∈ J.map 2 (by omega) le_top (relId (Dom κ)) ↔ w 0 = w 1
          rw [J.map_eq le_top]
          change ρ (θ.symm (w 0)) = ρ (θ.symm (w 1)) ↔ w 0 = w 1
          constructor
          · intro heq
            apply θ.symm.injective
            cases hs : θ.symm (w 0) with
            | none =>
              cases ht : θ.symm (w 1) with
              | none => rfl
              | some y =>
                rw [hs, ht] at heq
                have hy : y = κPt := heq.symm
                exfalso; exact h2 ⟨hs, by rw [ht, hy]⟩
            | some x =>
              cases ht : θ.symm (w 1) with
              | none =>
                rw [hs, ht] at heq
                have hx : x = κPt := heq
                exfalso; exact h1 ⟨by rw [hs, hx], ht⟩
              | some y =>
                rw [hs, ht] at heq
                exact congrArg some heq
          · intro heq; rw [heq]
      map_proj := fun n hn hN X => by
        have hn1 : n = 1 := by
          have : n + 1 ≤ 2 := by exact_mod_cast hN
          omega
        subst hn1
        have hsnoc_eq : ∀ {α : Type 1} (u : Fin 1 → α) (y : α), Fin.snoc u y = ![u 0, y] := by
          intro α u y
          funext i; fin_cases i
          · exact show Fin.snoc (α := fun _ => α) u y (Fin.castSucc (0 : Fin 1)) = u 0 from
              Fin.snoc_castSucc (α := fun _ => α) y u (0 : Fin 1)
          · exact Fin.snoc_last (α := fun _ => α) y u
        rw [hmap1_eq, hmap2_eq]
        ext w
        dsimp only [mem_setOf_eq]
        constructor
        · intro hw
          rw [J.map_proj 1 le_rfl le_top] at hw
          obtain ⟨y, hy⟩ := hw
          rw [hsnoc_eq] at hy
          simp only [Matrix.cons_val_zero] at hy
          by_cases hsn : θ.symm (w 0) = none ∧ y = κPt
          · refine ⟨θ none, ?_⟩
            rw [hsnoc_eq]
            simp only [mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.symm_apply_apply]
            dsimp only [pairUF]
            have hne1 : ¬ (θ.symm (w 0) = some κPt ∧ none = (none : Option (Dom lam))) := by
              rw [hsn.1]; simp
            have hne2 : ¬ (θ.symm (w 0) = none ∧ none = some κPt) := by simp
            rw [if_neg hne1, if_neg hne2]
            change ![ρ (θ.symm (w 0)), ρ none] ∈ J.map 2 (by omega) le_top X
            simpa [ρ, dupRho, hsn.2] using hy
          · refine ⟨θ (some y), ?_⟩
            rw [hsnoc_eq]
            simp only [mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.symm_apply_apply]
            dsimp only [pairUF]
            have hne1 : ¬ (θ.symm (w 0) = some κPt ∧ some y = none) := by simp
            have hne2 : ¬ (θ.symm (w 0) = none ∧ some y = some κPt) := fun ⟨a, b⟩ =>
              hsn ⟨a, Option.some.inj b⟩
            rw [if_neg hne1, if_neg hne2]
            exact hy
        · rintro ⟨y, hy⟩
          rw [hsnoc_eq] at hy
          simp only [mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hy
          dsimp only [pairUF] at hy
          split_ifs at hy with h1 h2
          · rcases h1 with ⟨hs, _⟩
            rw [hs]
            change ![κPt] ∈ J.map 1 le_rfl le_top (proj X)
            rw [← hU_set1 (proj X)]
            refine U.sets_of_superset hy (fun x hx => ?_)
            obtain ⟨z, hz⟩ := U.nonempty_of_mem hx
            exact ⟨z, by simpa [hsnoc_eq] using hz⟩
          · rcases h2 with ⟨hs, _⟩
            rw [hs]
            change ![κPt] ∈ J.map 1 le_rfl le_top (proj X)
            rw [← hU_set1 (proj X)]
            obtain ⟨z, hz⟩ := U.nonempty_of_mem hy
            refine U.sets_of_superset hz (fun x hx => ?_)
            exact ⟨z, by simpa [hsnoc_eq] using hx⟩
          · rw [J.map_proj 1 le_rfl le_top]
            refine ⟨ρ (θ.symm y), ?_⟩
            rw [hsnoc_eq]
            exact hy
      map_lt := fun _ => by
        rw [hmap2_eq]
        ext w
        simp only [mem_setOf_eq, relLt]
        dsimp only [pairUF]
        split_ifs with h1 h2
        · rcases h1 with ⟨hs, ht⟩
          have hltw : w 0 < w 1 := by
            have hw0 : w 0 = θ (some κPt) := by rw [← hs, Equiv.apply_symm_apply]
            have hw1 : w 1 = θ none := by rw [← ht, Equiv.apply_symm_apply]
            rw [hw0, hw1]
            change (dupTheta hlam (some κPt)).1 < (dupTheta hlam none).1
            simp [dupTheta, κPt, κPlus]
          have hmem : {x : Dom κ | {y : Dom κ | x < y} ∈ U} ∈ U := by
            have : {x : Dom κ | {y : Dom κ | x < y} ∈ U} = Set.univ := by
              ext x; simp [hU_tail x]
            rw [this]; exact U.univ_sets
          exact ⟨fun _ => hltw, fun _ => hmem⟩
        · rcases h2 with ⟨hs, ht⟩
          have hnotlt : ¬ (w 0 < w 1) := by
            have hw0 : w 0 = θ none := by rw [← hs, Equiv.apply_symm_apply]
            have hw1 : w 1 = θ (some κPt) := by rw [← ht, Equiv.apply_symm_apply]
            rw [hw0, hw1]
            change ¬ ((dupTheta hlam none).1 < (dupTheta hlam (some κPt)).1)
            have hθn : (dupTheta hlam none).1 = κ + 1 := by simp [dupTheta, κPlus]
            have hθk : (dupTheta hlam (some κPt)).1 = κ := by
              have hnot : ¬ (κ < κPt.1 ∧ κPt.1 < κ + Ordinal.omega0) := by simp [κPt, κPlus]
              change (if h : κ < κPt.1 ∧ κPt.1 < κ + Ordinal.omega0 then _ else κPt).1 = κ
              rw [dif_neg hnot]; simp [κPt, κPlus]
            rw [hθn, hθk]
            exact not_lt_of_ge (le_of_lt (lt_add_of_pos_right κ zero_lt_one))
          have hnotmem : {y : Dom κ | {x : Dom κ | x < y} ∈ U} ∉ U := by
            have hempty : {y : Dom κ | {x : Dom κ | x < y} ∈ U} = ∅ := by
              ext y
              simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
              intro hmem
              have hdisj := U.inter_sets hmem (hU_tail y)
              have hbot : ({x : Dom κ | x < y} ∩ {x : Dom κ | y < x}) = ∅ := by
                ext x; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
                rintro ⟨h1', h2'⟩; exact lt_asymm h1' h2'
              rw [hbot] at hdisj
              exact Ultrafilter.empty_notMem hdisj
            rw [hempty]; exact Ultrafilter.empty_notMem
          exact ⟨fun h => absurd h hnotmem, fun h => absurd h hnotlt⟩
        · change ![ρ (θ.symm (w 0)), ρ (θ.symm (w 1))] ∈ J.map 2 (by omega) le_top (relLt (Dom κ)) ↔
            w 0 < w 1
          rw [J.map_lt le_top]
          change ρ (θ.symm (w 0)) < ρ (θ.symm (w 1)) ↔ w 0 < w 1
          have hiff := dupTheta_lt_iff_dupRho hlam (θ.symm (w 0)) (θ.symm (w 1)) h1 h2
          simpa [θ] using hiff.symm
      map_init := fun _ β => by
        rw [hmap1_eq]
        ext w
        simp only [mem_setOf_eq]
        rw [J.map_init le_top β]
        change (ρ (θ.symm (w 0))).1 < β.1 ↔ (w 0).1 < β.1
        by_cases hw : (w 0).1 ≤ κ
        · have hnot : ¬ (κ < (w 0).1 ∧ (w 0).1 < κ + Ordinal.omega0) := fun h => not_lt_of_ge hw h.1
          have hinv : θ.symm (w 0) = some (w 0) := by simp [θ, dupTheta, hnot]
          rw [hinv]; rfl
        · have hwgt : κ < (w 0).1 := not_le.mp hw
          have hnotw : ¬ ((w 0).1 < β.1) := not_lt_of_ge (le_of_lt (lt_trans β.2 hwgt))
          have hge : κ ≤ (ρ (θ.symm (w 0))).1 := by
            by_cases hω : (w 0).1 < κ + Ordinal.omega0
            · have hinv : θ.symm (w 0) =
                  if natOff κ (w 0).1 (le_of_lt hwgt) hω = 1 then none
                  else some (κPlus hlam (natOff κ (w 0).1 (le_of_lt hwgt) hω - 1)) := by
                change (if h : κ < (w 0).1 ∧ (w 0).1 < κ + Ordinal.omega0 then
                  if natOff κ (w 0).1 (le_of_lt h.1) h.2 = 1 then none
                  else some (κPlus hlam (natOff κ (w 0).1 (le_of_lt h.1) h.2 - 1)) else some (w 0)) = _
                rw [dif_pos ⟨hwgt, hω⟩]
              rw [hinv]
              split_ifs
              · simp [ρ, dupRho, κPlus]
              · simp [ρ, dupRho, κPlus]
            · have hnot : ¬ (κ < (w 0).1 ∧ (w 0).1 < κ + Ordinal.omega0) := fun h => hω h.2
              have hinv : θ.symm (w 0) = some (w 0) := by
                change (if h : κ < (w 0).1 ∧ (w 0).1 < κ + Ordinal.omega0 then _ else some (w 0)) = some (w 0)
                rw [dif_neg hnot]
              rw [hinv]; exact le_of_lt hwgt
          have hnotρ : ¬ ((ρ (θ.symm (w 0))).1 < β.1) :=
            not_lt_of_ge (le_of_lt (lt_of_lt_of_le β.2 hge))
          exact iff_of_false hnotρ hnotw }

/-- Ordinal parity defined by well-founded recursion on `<`: `isEvenOrd (α + 1) ↔ ¬ isEvenOrd α`. -/
noncomputable def isEvenOrd : Ordinal.{0} → Prop :=
  WellFounded.fix Ordinal.lt_wf fun α rec =>
    (∀ β < α, ∃ γ, β < γ ∧ γ < α) ∨ (∃ β, ∃ h : β < α, (∀ γ, β < γ → α ≤ γ) ∧ ¬ rec β h)

theorem isEvenOrd_succ (α : Ordinal.{0}) : isEvenOrd (α + 1) ↔ ¬ isEvenOrd α := by
  conv_lhs => rw [isEvenOrd, WellFounded.fix_eq]
  constructor
  · rintro (hlim | ⟨β, hlt, hmax, hne⟩)
    · obtain ⟨γ, h1, h2⟩ := hlim α (lt_add_of_pos_right α zero_lt_one)
      exfalso
      exact not_lt_of_ge (Order.succ_le_of_lt h1) h2
    · have hβα : β = α := le_antisymm (not_lt.mp fun h => not_lt_of_ge (Order.succ_le_of_lt h) hlt)
        (by
          by_contra hlt'
          exact not_lt_of_ge (hmax α (not_le.mp hlt')) (lt_add_of_pos_right α zero_lt_one))
      subst hβα
      exact hne
  · intro hne
    right
    exact ⟨α, lt_add_of_pos_right α zero_lt_one, fun γ hγ => Order.succ_le_of_lt hγ, hne⟩

/-- Under any `BinaryAPI` satisfying `(T7)`, the ordinal successor function on `Dom κ` lifts to
ordinal successor on every `y : Dom lam` with `y.1 + 1 < lam`. -/
theorem liftFn_succ (J : BinaryAPI κ lam) (hT7 : SatisfiesT7 J le_rfl)
    (hsucc : ∀ x : Dom κ, x.1 + 1 < κ) (y : Dom lam) (hy : y.1 + 1 < lam) :
    (J.liftFn le_rfl hT7 (fun x => ⟨x.1 + 1, hsucc x⟩) y).1 = y.1 + 1 := by
  let succK : Dom κ → Dom κ := fun x => ⟨x.1 + 1, hsucc x⟩
  have hlt_sub : relGraph succK ⊆ relLt (Dom κ) := by
    intro v hv
    change (v 0).1 < (v 1).1
    have hv' : (v 1).1 = (v 0).1 + 1 := congrArg Subtype.val hv
    rw [hv']
    exact lt_add_of_pos_right (v 0).1 zero_lt_one
  have hlt_lam : relGraph (J.liftFn le_rfl hT7 succK) ⊆ relLt (Dom lam) := by
    rw [← J.map_graph_eq le_rfl hT7 succK, ← J.map_lt le_rfl]
    exact J.map_mono (n := 2) (by omega) le_rfl hlt_sub
  have hdisj : relGraph succK ∩ relComp (relLt (Dom κ)) (relLt (Dom κ)) = ∅ := by
    ext v
    simp only [mem_inter_iff, relGraph, relComp, relLt, mem_setOf_eq, mem_empty_iff_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, iff_false]
    rintro ⟨heq, z, hz1, hz2⟩
    have hv1 : (v 1).1 = (v 0).1 + 1 := congrArg Subtype.val heq
    have hle : (v 0).1 + 1 ≤ z.1 := Order.succ_le_of_lt hz1
    exact not_lt_of_ge hle (hv1 ▸ hz2)
  have hdisj_lam : relGraph (J.liftFn le_rfl hT7 succK) ∩
      relComp (relLt (Dom lam)) (relLt (Dom lam)) = ∅ := by
    rw [← J.map_graph_eq le_rfl hT7 succK, ← J.map_lt le_rfl, ← hT7, ← J.map_inter, hdisj,
      J.map_empty (n := 2) (by omega) le_rfl]
  have hy_lt : y.1 < (J.liftFn le_rfl hT7 succK y).1 :=
    hlt_lam (show ![y, J.liftFn le_rfl hT7 succK y] ∈ relGraph (J.liftFn le_rfl hT7 succK) from rfl)
  have hle1 : y.1 + 1 ≤ (J.liftFn le_rfl hT7 succK y).1 := Order.succ_le_of_lt hy_lt
  by_contra hne
  have hgt : y.1 + 1 < (J.liftFn le_rfl hT7 succK y).1 := lt_of_le_of_ne hle1 (Ne.symm hne)
  have hmem : ![y, J.liftFn le_rfl hT7 succK y] ∈
      relGraph (J.liftFn le_rfl hT7 succK) ∩ relComp (relLt (Dom lam)) (relLt (Dom lam)) := by
    refine ⟨rfl, ⟨y.1 + 1, hy⟩, ?_, ?_⟩
    · exact lt_add_of_pos_right y.1 zero_lt_one
    · exact hgt
  rw [hdisj_lam] at hmem
  exact hmem

/-- **Theorem A (Part 1)**: The unary part `J'₁` of `dupBinaryAPI` is NOT the unary part of ANY
`BinaryAPI` satisfying `(T7)`. -/
theorem arity_two_unary_not_from_T7 (J : AllArityAPI κ lam) (hlam : κ + Ordinal.omega0 ≤ lam) :
    ¬ ∃ (J2 : BinaryAPI κ lam), SatisfiesT7 J2 le_rfl ∧
      J2.map1 (by decide) = (dupBinaryAPI J hlam).map1 (by decide) := by
  rintro ⟨J2, hT7, hmap1⟩
  have hκlt : κ < lam := lt_of_lt_of_le (lt_add_of_pos_right κ Ordinal.omega0_pos) hlam
  have hsucc : ∀ x : Dom κ, x.1 + 1 < κ := fun x => J.succ_lt_of_lt le_top hκlt x
  let succK : Dom κ → Dom κ := fun x => ⟨x.1 + 1, hsucc x⟩
  let Ev : Set (Dom κ) := {x | isEvenOrd x.1}
  have hpre : succK ⁻¹' Ev = Evᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_setOf_eq, Ev, succK]
    exact isEvenOrd_succ x.1
  let κ0 : Dom lam := κPlus hlam 0
  let κ1 : Dom lam := κPlus hlam 1
  have hκ0_succ : κ0.1 + 1 < lam := by
    have : κ0.1 + 1 = κ1.1 := by simp [κ0, κ1, κPlus]
    rw [this]; exact κ1.2
  have hlift : J2.liftFn le_rfl hT7 succK κ0 = κ1 := by
    apply Subtype.ext
    rw [liftFn_succ J2 hT7 hsucc κ0 hκ0_succ]
    simp [κ0, κ1, κPlus]
  have hflip : κ0 ∉ J2.map1 (by decide) Ev ↔ κ1 ∈ J2.map1 (by decide) Ev := by
    have h1 := congrArg (fun S => κ0 ∈ S) (J2.map1_preimage le_rfl hT7 succK Ev)
    rw [hpre, J2.map1_compl (by decide)] at h1
    simp only [mem_compl_iff, mem_preimage, hlift] at h1
    exact iff_of_eq h1
  have hsame : κ0 ∈ (dupBinaryAPI J hlam).map1 (by decide) Ev ↔
      κ1 ∈ (dupBinaryAPI J hlam).map1 (by decide) Ev := by
    have hθ0 : (dupTheta hlam).symm κ0 = some κ0 := by
      have hnot : ¬ (κ < κ0.1 ∧ κ0.1 < κ + Ordinal.omega0) := by simp [κ0, κPlus]
      simp [dupTheta, hnot]
    have hθ1 : (dupTheta hlam).symm κ1 = none := by
      have h1' : κ < κ1.1 ∧ κ1.1 < κ + Ordinal.omega0 :=
        ⟨by simp [κ1, κPlus], by simp [κ1, κPlus]⟩
      change (if h : κ < κ1.1 ∧ κ1.1 < κ + Ordinal.omega0 then
        if natOff κ κ1.1 (le_of_lt h.1) h.2 = 1 then none
        else some (κPlus hlam (natOff κ κ1.1 (le_of_lt h.1) h.2 - 1)) else some κ1) = none
      rw [dif_pos h1']
      have hoff : natOff κ κ1.1 (le_of_lt h1'.1) h1'.2 = 1 := natOff_add_nat κ 1
      rw [hoff]; simp
    change ![dupRho hlam ((dupTheta hlam).symm κ0)] ∈ J.map 1 le_rfl le_top {v | v 0 ∈ Ev} ↔
      ![dupRho hlam ((dupTheta hlam).symm κ1)] ∈ J.map 1 le_rfl le_top {v | v 0 ∈ Ev}
    rw [hθ0, hθ1]
    rfl
  rw [← hmap1] at hsame
  tauto

/-- **Theorem A (Part 2)**: `dupBinaryAPI` itself violates `(T7)` and admits NO arity-3 extension. -/
theorem arity_two_violates_T7 (J : AllArityAPI κ lam) (hlam : κ + Ordinal.omega0 ≤ lam) :
    ¬ SatisfiesT7 (dupBinaryAPI J hlam) le_rfl := fun hT7 =>
  arity_two_unary_not_from_T7 J hlam ⟨dupBinaryAPI J hlam, hT7, rfl⟩

theorem arity_two_no_arity_three_extension (J : AllArityAPI κ lam)
    (hlam : κ + Ordinal.omega0 ≤ lam) :
    ¬ ∃ (K : ArityAPI κ lam 3),
      K.map1 (by decide) = (dupBinaryAPI J hlam).map1 (by decide) := by
  rintro ⟨K, hmap1⟩
  exact arity_two_unary_not_from_T7 J hlam
    ⟨K.restrict (by decide), K.arity_ge_three_satisfies_T7 le_rfl, hmap1⟩

end TheoremA

/-! ### Section 4: Theorem C (Top-Arity Non-Rigidity vs. Marginals for `N ≥ 3`) -/

section TheoremC

/-- The filter on `Fin N → α` generated by all `k`-marginals of an ultrafilter `U`. -/
def marginalFilter {α : Type*} {N : ℕ} (k : ℕ) (U : Ultrafilter (Fin N → α)) :
    Filter (Fin N → α) where
  sets := {S | ∃ A : (Fin k → Fin N) → Set (Fin k → α),
    (∀ τ, pullback τ (A τ) ∈ U) ∧ (⋂ τ, pullback τ (A τ)) ⊆ S}
  univ_sets := ⟨fun _ => Set.univ, fun _ => U.univ_sets, subset_univ _⟩
  sets_of_superset := fun ⟨A, hA, hsub⟩ hS => ⟨A, hA, Subset.trans hsub hS⟩
  inter_sets := fun ⟨A, hA, hsubA⟩ ⟨B, hB, hsubB⟩ =>
    ⟨fun τ => A τ ∩ B τ,
     fun τ => by
       have : pullback τ (A τ ∩ B τ) = pullback τ (A τ) ∩ pullback τ (B τ) := rfl
       rw [this]; exact U.inter_sets (hA τ) (hB τ),
     fun v hv => ⟨hsubA (mem_iInter.mpr fun τ => (mem_iInter.mp hv τ).1),
                  hsubB (mem_iInter.mpr fun τ => (mem_iInter.mp hv τ).2)⟩⟩

theorem ultrafilter_le_marginalFilter {α : Type*} {N : ℕ} (k : ℕ) (U : Ultrafilter (Fin N → α)) :
    (U : Filter (Fin N → α)) ≤ marginalFilter k U := by
  intro S ⟨A, hA, hsub⟩
  have hinter : (⋂ τ : Fin k → Fin N, pullback τ (A τ)) ∈ (U : Filter (Fin N → α)) :=
    Filter.iInter_mem.mpr hA
  exact U.sets_of_superset hinter hsub

/-- An ultrafilter `U` on `Fin N → α` is `k`-generated if it is uniquely determined among
ultrafilters on `Fin N → α` by all of its `k`-marginals `U.map (fun v => v ∘ τ)`. -/
def IsKGenerated {α : Type*} {N : ℕ} (k : ℕ) (U : Ultrafilter (Fin N → α)) : Prop :=
  ∀ W : Ultrafilter (Fin N → α),
    (∀ τ : Fin k → Fin N, W.map (fun v => v ∘ τ) = U.map (fun v => v ∘ τ)) → W = U

theorem le_marginalFilter_iff_same_marginals {α : Type*} {N : ℕ} (k : ℕ)
    (U W : Ultrafilter (Fin N → α)) :
    (W : Filter (Fin N → α)) ≤ marginalFilter k U ↔
      ∀ τ : Fin k → Fin N, W.map (fun v => v ∘ τ) = U.map (fun v => v ∘ τ) := by
  constructor
  · intro hle τ
    apply Ultrafilter.ext
    intro A
    constructor
    · intro hAW
      by_contra hAU
      have hAcU : Aᶜ ∈ U.map (fun v => v ∘ τ) := Ultrafilter.compl_mem_iff_notMem.mpr hAU
      have hAcW : pullback τ Aᶜ ∈ W := by
        apply hle
        refine ⟨fun σ => if h : σ = τ then Aᶜ else Set.univ, fun σ => ?_, fun v hv => ?_⟩
        · by_cases h : σ = τ
          · subst h; simp only [dite_true]; exact hAcU
          · simp only [dif_neg h]; exact U.univ_sets
        · have := mem_iInter.mp hv τ
          simpa using this
      have hAW' : pullback τ A ∈ W := hAW
      have hdisj : pullback τ A ∩ pullback τ Aᶜ = ∅ := by
        ext v; simp [pullback]
      have hbot := W.inter_sets hAW' hAcW
      rw [hdisj] at hbot
      exact Ultrafilter.empty_notMem hbot
    · intro hAU
      apply hle
      refine ⟨fun σ => if h : σ = τ then A else Set.univ, fun σ => ?_, fun v hv => ?_⟩
      · by_cases h : σ = τ
        · subst h; simp only [dite_true]; exact hAU
        · simp only [dif_neg h]; exact U.univ_sets
      · have := mem_iInter.mp hv τ
        simpa [pullback] using this
  · intro hsame S ⟨A, hA, hsub⟩
    have hAW : ∀ τ : Fin k → Fin N, pullback τ (A τ) ∈ W := fun τ => by
      have h1 : A τ ∈ U.map (fun v => v ∘ τ) := hA τ
      rw [← hsame τ] at h1
      exact h1
    have hinter : (⋂ τ : Fin k → Fin N, pullback τ (A τ)) ∈ (W : Filter (Fin N → α)) :=
      Filter.iInter_mem.mpr hAW
    exact W.sets_of_superset hinter hsub

/-- **Zorn Characterization of `k`-Generated Ultrafilters**: `U` is `k`-generated iff `U` equals
its `k`-marginal filter `marginalFilter k U`. -/
theorem isKGenerated_iff_eq_marginalFilter {α : Type*} {N : ℕ} (k : ℕ)
    (U : Ultrafilter (Fin N → α)) :
    IsKGenerated k U ↔ (U : Filter (Fin N → α)) = marginalFilter k U := by
  constructor
  · intro hgen
    apply le_antisymm (ultrafilter_le_marginalFilter k U)
    intro S hSU
    by_contra hSnot
    have hne : (marginalFilter k U ⊓ Filter.principal Sᶜ).NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro T hT
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : T ⊆ S := fun v hv => by
        by_contra hvS
        have : v ∈ T ∩ Sᶜ := ⟨hv, hvS⟩
        rw [hempty] at this
        exact this
      exact hSnot ((marginalFilter k U).sets_of_superset hT hsub)
    obtain ⟨W, hW⟩ := Ultrafilter.exists_le (marginalFilter k U ⊓ Filter.principal Sᶜ)
    have hWm : (W : Filter (Fin N → α)) ≤ marginalFilter k U := le_trans hW inf_le_left
    have hWS : Sᶜ ∈ W := le_trans hW inf_le_right (Filter.mem_principal_self Sᶜ)
    have hWU : W = U := hgen W ((le_marginalFilter_iff_same_marginals k U W).mp hWm)
    subst hWU
    exact (Ultrafilter.compl_mem_iff_notMem.mp hWS) hSU
  · intro heq W hsame
    have hle : (W : Filter (Fin N → α)) ≤ (U : Filter (Fin N → α)) := by
      rw [heq]
      exact (le_marginalFilter_iff_same_marginals k U W).mpr hsame
    exact Ultrafilter.coe_inj.mp (Ultrafilter.unique U hle)

theorem isKGenerated_mono {α : Type*} {N : ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    {U : Ultrafilter (Fin N → α)} (h : IsKGenerated k₁ U) : IsKGenerated k₂ U := by
  intro W hsame
  apply h W
  intro τ
  let ι : Fin k₁ → Fin k₂ := fun i => ⟨i.1, lt_of_lt_of_le i.2 hle⟩
  let r : Fin k₂ → Fin k₁ := fun j => if hj : j.1 < k₁ then ⟨j.1, hj⟩ else ⟨0, hk₁⟩
  have hri : r ∘ ι = id := by
    funext i; ext; simp [r, ι, i.2]
  have hτ : τ ∘ r ∘ ι = τ := by rw [hri]; rfl
  have h2 := hsame (τ ∘ r)
  have hmap : ∀ V : Ultrafilter (Fin N → α),
      V.map (fun v => v ∘ τ) = (V.map (fun v => v ∘ (τ ∘ r))).map (fun u => u ∘ ι) := fun V => by
    rw [Ultrafilter.map_map]
    congr 1
    funext v
    change v ∘ τ = (v ∘ (τ ∘ r)) ∘ ι
    ext i
    change v (τ i) = v (τ (r (ι i)))
    have : r (ι i) = i := congrFun hri i
    rw [this]
  rw [hmap W, hmap U, h2]

variable {κ lam : Ordinal.{0}}

/-- `a : Dom lam` lies in the `J`-definable hull of `t : Fin k → Dom lam` if some function
`f : (Fin k → Dom κ) → Dom κ` satisfies `f̃(t) = a` in `J`. -/
def InHull (J : AllArityAPI κ lam) {k : ℕ} (hk : 1 ≤ k) (t : Fin k → Dom lam) (a : Dom lam) : Prop :=
  ∃ f : (Fin k → Dom κ) → Dom κ,
    {v : Fin (k + 1) → Dom κ | v (Fin.last k) = f (v ∘ Fin.castSucc)} ∈
      J.typeOf (by omega) le_top (Fin.snoc t a)

/-- An `(m + 1)`-tuple `s` is `J`-independent if its coordinates are pairwise distinct and no
coordinate lies in the `J`-hull of the remaining `m` coordinates. -/
def IsIndependent (J : AllArityAPI κ lam) {m : ℕ} (hm : 1 ≤ m) (s : Fin (m + 1) → Dom lam) : Prop :=
  Function.Injective s ∧ ∀ i : Fin (m + 1), ¬ InHull J hm (s ∘ i.succAbove) (s i)

/-- If `a ∉ hull_J(t)`, then for every `X ∈ typeOf (Fin.snoc t a)`, there is a second witness
`y ≠ a` with `Fin.snoc t y ∈ J.map (k + 1) X`. -/
theorem exists_other_witness_of_not_inHull (J : AllArityAPI κ lam) {k : ℕ} (hk : 1 ≤ k)
    (t : Fin k → Dom lam) (a : Dom lam) (hnot : ¬ InHull J hk t a)
    (X : Set (Fin (k + 1) → Dom κ)) (hX : X ∈ J.typeOf (by omega) le_top (Fin.snoc t a)) :
    ∃ y : Dom lam, y ≠ a ∧ Fin.snoc t y ∈ J.map (k + 1) (by omega) le_top X := by
  by_contra hall
  push Not at hall
  have huniq : ∀ y : Dom lam, Fin.snoc t y ∈ J.map (k + 1) (by omega) le_top X → y = a :=
    fun y hy => by_contra fun hne => hall y hne hy
  -- Express "has two distinct witnesses" as an `(k + 2)`-ary projection
  let ι1 : Fin (k + 1) → Fin (k + 2) := Fin.castSucc
  let ι2 : Fin (k + 1) → Fin (k + 2) :=
    Fin.lastCases (Fin.last (k + 1)) (fun i => i.castSucc.castSucc)
  let ιeq : Fin 2 → Fin (k + 2) := ![Fin.castSucc (Fin.last k), Fin.last (k + 1)]
  let D : Set (Fin (k + 2) → Dom κ) :=
    pullback ι1 X ∩ pullback ι2 X ∩ (pullback ιeq (relId (Dom κ)))ᶜ
  let P : Set (Fin k → Dom κ) := proj (proj D)
  have hι1_snoc : ∀ {α : Type 1} (u : Fin k → α) (y1 y2 : α),
      Fin.snoc (Fin.snoc u y1) y2 ∘ ι1 = Fin.snoc u y1 := fun u y1 y2 => by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => _) y2 (Fin.snoc u y1) i
  have hι2_snoc : ∀ {α : Type 1} (u : Fin k → α) (y1 y2 : α),
      Fin.snoc (Fin.snoc u y1) y2 ∘ ι2 = Fin.snoc u y2 := fun u y1 y2 => by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, ι2, Fin.lastCases_last]
      exact (Fin.snoc_last (α := fun _ => _) y2 (Fin.snoc u y1)).trans
        (Fin.snoc_last (α := fun _ => _) y2 u).symm
    · simp only [Function.comp_apply, ι2, Fin.lastCases_castSucc]
      rw [Fin.snoc_castSucc (α := fun _ => _) y2 (Fin.snoc u y1) j.castSucc,
        Fin.snoc_castSucc (α := fun _ => _) y1 u j,
        Fin.snoc_castSucc (α := fun _ => _) y2 u j]
  have hιeq_snoc : ∀ {α : Type 1} (u : Fin k → α) (y1 y2 : α),
      Fin.snoc (Fin.snoc u y1) y2 ∘ ιeq = ![y1, y2] := by
    intro α u y1 y2
    funext i; fin_cases i
    · change Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) u y1) y2 (Fin.castSucc (Fin.last k)) = y1
      rw [Fin.snoc_castSucc (α := fun _ => α) y2 (Fin.snoc u y1) (Fin.last k),
        Fin.snoc_last (α := fun _ => α) y1 u]
    · change Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) u y1) y2 (Fin.last (k + 1)) = y2
      exact Fin.snoc_last (α := fun _ => α) y2 (Fin.snoc u y1)
  have ht_notP : t ∉ J.map k hk le_top P := by
    intro htP
    rw [J.map_proj k hk le_top, J.map_proj (k + 1) (by omega) le_top] at htP
    obtain ⟨y1, y2, hmem⟩ := htP
    have hD : J.map (k + 2) (by omega) le_top D =
        pullback ι1 (J.map (k + 1) (by omega) le_top X) ∩
        pullback ι2 (J.map (k + 1) (by omega) le_top X) ∩
        (pullback ιeq (relId (Dom lam)))ᶜ := by
      simp only [D]
      rw [J.map_inter, J.map_inter, J.map_compl,
        J.map_pullback (k + 1) (k + 2) (by omega) (by omega) le_top le_top ι1 X,
        J.map_pullback (k + 1) (k + 2) (by omega) (by omega) le_top le_top ι2 X,
        J.map_pullback 2 (k + 2) (by omega) (by omega) le_top le_top ιeq (relId (Dom κ)),
        J.map_eq le_top]
    rw [hD] at hmem
    rcases hmem with ⟨⟨h1, h2⟩, hne⟩
    simp only [pullback, mem_setOf_eq, mem_compl_iff, relId, hι1_snoc, hι2_snoc, hιeq_snoc,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 hne
    exact hne ((huniq y1 h1).trans (huniq y2 h2).symm)
  -- On X' := X ∩ pullback Fin.castSucc Pᶜ, each u has at most one witness z
  let X' : Set (Fin (k + 1) → Dom κ) := X ∩ pullback Fin.castSucc Pᶜ
  have hX'_mem : X' ∈ J.typeOf (by omega) le_top (Fin.snoc t a) := by
    change Fin.snoc t a ∈ J.map (k + 1) (by omega) le_top (X ∩ pullback Fin.castSucc Pᶜ)
    rw [J.map_inter, J.map_pullback k (k + 1) hk (by omega) le_top le_top Fin.castSucc Pᶜ,
      J.map_compl]
    refine ⟨hX, ?_⟩
    simp only [pullback, mem_setOf_eq, mem_compl_iff]
    have hcs : Fin.snoc t a ∘ Fin.castSucc = t := by
      funext i; exact Fin.snoc_castSucc (α := fun _ => _) a t i
    rwa [hcs]
  have hX'_func : ∀ (u : Fin k → Dom κ) (z1 z2 : Dom κ),
      Fin.snoc u z1 ∈ X' → Fin.snoc u z2 ∈ X' → z1 = z2 := by
    intro u z1 z2 hz1 hz2
    by_contra hne
    have huP : u ∈ P := by
      refine ⟨z1, z2, ?_⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [pullback, mem_setOf_eq, hι1_snoc]; exact hz1.1
      · simp only [pullback, mem_setOf_eq, hι2_snoc]; exact hz2.1
      · simp only [mem_compl_iff, pullback, mem_setOf_eq, relId, hιeq_snoc,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hne
    have hcs : Fin.snoc u z1 ∘ Fin.castSucc = u := by
      funext i; exact Fin.snoc_castSucc (α := fun _ => _) z1 u i
    exact (by simpa [pullback, hcs] using hz1.2 : u ∉ P) huP
  -- Extract a total function `f : (Fin k → Dom κ) → Dom κ` whose graph contains `X'`
  have hdomK : Nonempty (Dom κ) :=
    let ⟨v, _⟩ := (J.typeOf (by omega) le_top (Fin.snoc t a)).nonempty_of_mem hX
    ⟨v (Fin.last k)⟩
  let d0 : Dom κ := Classical.choice hdomK
  let f : (Fin k → Dom κ) → Dom κ := fun u =>
    if h : ∃ z, Fin.snoc u z ∈ X' then h.choose else d0
  have hsub : X' ⊆ {v : Fin (k + 1) → Dom κ | v (Fin.last k) = f (v ∘ Fin.castSucc)} := by
    intro v hv
    have hv_eq : Fin.snoc (v ∘ Fin.castSucc) (v (Fin.last k)) = v := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Fin.snoc_last (α := fun _ => _) (v (Fin.last k)) (v ∘ Fin.castSucc)
      · exact Fin.snoc_castSucc (α := fun _ => _) (v (Fin.last k)) (v ∘ Fin.castSucc) j
    have hex : ∃ z, Fin.snoc (v ∘ Fin.castSucc) z ∈ X' := ⟨v (Fin.last k), by rwa [hv_eq]⟩
    change v (Fin.last k) = f (v ∘ Fin.castSucc)
    dsimp only [f]
    rw [dif_pos hex]
    exact hX'_func (v ∘ Fin.castSucc) (v (Fin.last k)) hex.choose (by rwa [hv_eq]) hex.choose_spec
  exact hnot ⟨f, (J.typeOf (by omega) le_top (Fin.snoc t a)).sets_of_superset hX'_mem hsub⟩

/-- **Theorem C(i) (Top-Arity Perturbation & Non-Extendability, `N = m + 1 ≥ 3`)**:
Given `J : AllArityAPI κ lam`, `m ≥ 2` (so `N = m + 1 ≥ 3`), an infinite domain `Dom κ`,
and a `J`-independent `(m + 1)`-tuple `s` whose `(m + 1)`-type `U_s` is NOT `m`-generated,
there exists an arity-`(m + 1)` API `J' : ArityAPI κ lam (m + 1)` that agrees with `J` on all
arities `n ≤ m`, differs from `J` at top arity `m + 1`, and admits NO arity-`(m + 2)` extension. -/
theorem top_arity_nonextendable_of_independent_nongenerated
    (J : AllArityAPI κ lam) (hκ : Ordinal.omega0 ≤ κ) {m : ℕ} (hm : 2 ≤ m)
    (s : Fin (m + 1) → Dom lam)
    (hind : IsIndependent J (by omega : 1 ≤ m) s)
    (hnogen : ¬ IsKGenerated m (J.typeOf (by omega : 1 ≤ m + 1) le_top s)) :
    ∃ (J' : ArityAPI κ lam (m + 1)),
      (∀ (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m),
        J'.map n hn (by exact_mod_cast Nat.le_succ_of_le hnm) = J.map n hn le_top) ∧
      J'.map (m + 1) (by omega) le_rfl ≠ J.map (m + 1) (by omega) le_top ∧
      ¬ ∃ (K : ArityAPI κ lam (m + 2)),
        K.map (m + 1) (by omega) (by exact_mod_cast Nat.le_succ (m + 1)) =
          J'.map (m + 1) (by omega) le_rfl ∧
        K.map 1 le_rfl (by exact_mod_cast (show 1 ≤ m + 2 by omega)) =
          J'.map 1 le_rfl (by exact_mod_cast (show 1 ≤ m + 1 by omega)) ∧
        K.map 2 (by omega) (by exact_mod_cast (show 2 ≤ m + 2 by omega)) =
          J'.map 2 (by omega) (by exact_mod_cast (show 2 ≤ m + 1 by omega)) := by
  let Us := J.typeOf (by omega : 1 ≤ m + 1) le_top s
  -- Pick W ≠ Us with the exact same m-marginals
  have hWex : ∃ W : Ultrafilter (Fin (m + 1) → Dom κ),
      W ≠ Us ∧ ∀ τ : Fin m → Fin (m + 1), W.map (fun v => v ∘ τ) = Us.map (fun v => v ∘ τ) := by
    by_contra hall
    push Not at hall
    exact hnogen (fun W hsame => by_contra fun hne => by
      obtain ⟨τ, hτ⟩ := hall W hne
      exact hτ (hsame τ))
  obtain ⟨W, hWne, hWmarg⟩ := hWex
  -- For any w : Fin (m + 1) → Dom lam, check if w is in the S_{m+1}-orbit of s
  let inOrbit (w : Fin (m + 1) → Dom lam) : Prop := ∃ σ : Equiv.Perm (Fin (m + 1)), w = s ∘ σ
  have horbit_uniq : ∀ {w : Fin (m + 1) → Dom lam} (σ₁ σ₂ : Equiv.Perm (Fin (m + 1))),
      w = s ∘ σ₁ → w = s ∘ σ₂ → σ₁ = σ₂ := fun σ₁ σ₂ h1 h2 =>
    Equiv.ext fun i => hind.1 (by change (s ∘ σ₁) i = (s ∘ σ₂) i; rw [← h1, ← h2])
  let topUF (w : Fin (m + 1) → Dom lam) : Ultrafilter (Fin (m + 1) → Dom κ) :=
    if h : inOrbit w then W.map (fun v => v ∘ h.choose)
    else J.typeOf (by omega : 1 ≤ m + 1) le_top w
  have htopUF_orbit : ∀ σ : Equiv.Perm (Fin (m + 1)),
      topUF (s ∘ σ) = W.map (fun v => v ∘ σ) := fun σ => by
    have h : inOrbit (s ∘ σ) := ⟨σ, rfl⟩
    simp only [topUF, dif_pos h]
    have heq : h.choose = σ := horbit_uniq h.choose σ h.choose_spec rfl
    rw [heq]
  have htopUF_not_orbit : ∀ w : Fin (m + 1) → Dom lam, ¬ inOrbit w →
      topUF w = J.typeOf (by omega : 1 ≤ m + 1) le_top w := fun w h => by
    simp only [topUF, dif_neg h]
  -- W and Us agree on pullbacks along ANY τ : Fin n → Fin (m + 1) with n ≤ m
  have hW_agree_small : ∀ {n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (τ : Fin n → Fin (m + 1))
      (X : Set (Fin n → Dom κ)),
      pullback τ X ∈ W ↔ pullback τ X ∈ Us := by
    intro n hn hnm τ X
    let ι : Fin n → Fin m := fun i => ⟨i.1, lt_of_lt_of_le i.2 hnm⟩
    let r : Fin m → Fin n := fun j => if hj : j.1 < n then ⟨j.1, hj⟩ else ⟨0, hn⟩
    have hri : r ∘ ι = id := by funext i; ext; simp [r, ι, i.2]
    have hτ : pullback τ X = pullback (τ ∘ r) (pullback ι X) := by
      ext v
      simp only [pullback, mem_setOf_eq]
      have : (v ∘ (τ ∘ r)) ∘ ι = v ∘ τ := by
        funext i; exact congrArg (fun x => v (τ x)) (congrFun hri i)
      rw [this]
    rw [hτ]
    have hsame := congrArg (fun V => pullback ι X ∈ V) (hWmarg (τ ∘ r))
    exact iff_of_eq hsame
  -- Define J' agreeing with J below m + 1 and using topUF at m + 1
  let mapFn' : ∀ (n : ℕ), 1 ≤ n → (n : ℕ∞) ≤ (m + 1 : ℕ) →
      Set (Fin n → Dom κ) → Set (Fin n → Dom lam) :=
    fun n hn _ X =>
      if h : n = m + 1 then
        h ▸ {w : Fin (m + 1) → Dom lam | (h ▸ X) ∈ topUF w}
      else J.map n hn le_top X
  have hmap_lt : ∀ (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (X : Set (Fin n → Dom κ)),
      mapFn' n hn (by exact_mod_cast Nat.le_succ_of_le hnm) X = J.map n hn le_top X := by
    intro n hn hnm X
    have hne : n ≠ m + 1 := by omega
    simp only [mapFn', dif_neg hne]
  have hmap_top : ∀ X : Set (Fin (m + 1) → Dom κ),
      mapFn' (m + 1) (by omega) le_rfl X = {w | X ∈ topUF w} := fun X => by
    simp only [mapFn', dif_pos rfl]
  let J' : ArityAPI κ lam (m + 1) :=
    { map := mapFn'
      map_univ := fun n hn hN => by
        have hle : n ≤ m + 1 := by exact_mod_cast hN
        by_cases htop : n = m + 1
        · subst htop; rw [hmap_top]; ext w; exact ⟨fun _ => trivial, fun _ => (topUF w).univ_sets⟩
        · rw [hmap_lt n hn (by omega)]; exact J.map_univ n hn le_top
      map_inter := fun n hn hN X Y => by
        have hle : n ≤ m + 1 := by exact_mod_cast hN
        by_cases htop : n = m + 1
        · subst htop; rw [hmap_top, hmap_top, hmap_top]; ext w; exact Filter.inter_mem_iff
        · rw [hmap_lt n hn (by omega), hmap_lt n hn (by omega), hmap_lt n hn (by omega)]
          exact J.map_inter n hn le_top X Y
      map_compl := fun n hn hN X => by
        have hle : n ≤ m + 1 := by exact_mod_cast hN
        by_cases htop : n = m + 1
        · subst htop; rw [hmap_top, hmap_top]; ext w; exact Ultrafilter.compl_mem_iff_notMem
        · rw [hmap_lt n hn (by omega), hmap_lt n hn (by omega)]
          exact J.map_compl n hn le_top X
      map_pullback := fun n k hn hk hNn hNk τ X => by
        have hlen : n ≤ m + 1 := by exact_mod_cast hNn
        have hlek : k ≤ m + 1 := by exact_mod_cast hNk
        by_cases hn_top : n = m + 1 <;> by_cases hk_top : k = m + 1
        · -- m + 1 → m + 1
          subst hn_top; subst hk_top
          rw [hmap_top, hmap_top]
          ext w
          simp only [pullback, mem_setOf_eq]
          by_cases hbij : Function.Bijective τ
          · let eτ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective τ hbij
            have hτe : τ = eτ := rfl
            by_cases horb : inOrbit w
            · obtain ⟨σ, rfl⟩ := horb
              have horb2 : inOrbit ((s ∘ σ) ∘ τ) := ⟨σ * eτ, by funext i; rfl⟩
              rw [htopUF_orbit σ]
              have hcomp : (s ∘ σ) ∘ τ = s ∘ (σ * eτ) := by funext i; rfl
              rw [hcomp, htopUF_orbit (σ * eτ)]
              rfl
            · have horb2 : ¬ inOrbit (w ∘ τ) := by
                rintro ⟨σ, hσ⟩
                apply horb
                refine ⟨σ * eτ.symm, ?_⟩
                funext i
                have := congrFun hσ (eτ.symm i)
                simpa [hτe] using this
              rw [htopUF_not_orbit w horb, htopUF_not_orbit (w ∘ τ) horb2]
              have hJ := congrArg (fun S => w ∈ S)
                (J.map_pullback (m + 1) (m + 1) (by omega) (by omega) le_top le_top τ X)
              exact iff_of_eq hJ
          · -- τ is not bijective, hence not injective and not surjective
            have hnsurj : ¬ Function.Surjective τ := fun hsurj =>
              hbij ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
            have hninj : ¬ Function.Injective τ := fun hinj =>
              hbij ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
            have horb2 : ¬ inOrbit (w ∘ τ) := by
              rintro ⟨σ, hσ⟩
              apply hninj
              intro a b hab
              apply σ.injective
              apply hind.1
              have ha := congrFun hσ a
              have hb := congrFun hσ b
              change (s ∘ σ) a = (s ∘ σ) b
              rw [← ha, ← hb]
              simp only [Function.comp_apply, hab]
            rw [htopUF_not_orbit (w ∘ τ) horb2]
            -- Factor τ through Fin m by omitting a missed point j₀
            obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), ∀ i, τ i ≠ j₀ := by
              by_contra h; push Not at h; exact hnsurj h
            let τ' : Fin (m + 1) → Fin m := fun i =>
              (Fin.exists_succAbove_eq (hj₀ i)).choose
            have hτ_fac : τ = j₀.succAbove ∘ τ' := by
              funext i
              exact (Fin.exists_succAbove_eq (hj₀ i)).choose_spec.symm
            by_cases horb : inOrbit w
            · obtain ⟨σ, rfl⟩ := horb
              rw [htopUF_orbit σ]
              have hpull_eq : pullback (σ ∘ τ) X = pullback (σ ∘ j₀.succAbove) (pullback τ' X) := by
                ext v; simp only [pullback, mem_setOf_eq, hτ_fac]; rfl
              change pullback τ X ∈ W.map (fun v => v ∘ σ) ↔ _
              have h1 : pullback τ X ∈ W.map (fun v => v ∘ σ) ↔ pullback (σ ∘ τ) X ∈ W := Iff.rfl
              rw [h1, hpull_eq, hW_agree_small (by omega : 1 ≤ m) le_rfl (σ ∘ j₀.succAbove) (pullback τ' X),
                ← hpull_eq]
              have hJ := congrArg (fun S => (s ∘ σ) ∈ S)
                (J.map_pullback (m + 1) (m + 1) (by omega) (by omega) le_top le_top τ X)
              have hJσ := congrArg (fun S => s ∈ S)
                (J.map_pullback (m + 1) (m + 1) (by omega) (by omega) le_top le_top σ (pullback τ X))
              have hcomp_pull : pullback σ (pullback τ X) = pullback (σ ∘ τ) X := rfl
              rw [hcomp_pull] at hJσ
              exact (iff_of_eq hJσ).trans (iff_of_eq hJ)
            · rw [htopUF_not_orbit w horb]
              have hJ := congrArg (fun S => w ∈ S)
                (J.map_pullback (m + 1) (m + 1) (by omega) (by omega) le_top le_top τ X)
              exact iff_of_eq hJ
        · -- m + 1 → k (k ≤ m)
          subst hn_top
          rw [hmap_lt k hk (by omega), hmap_top]
          ext w
          simp only [pullback, mem_setOf_eq]
          have horb : ¬ inOrbit (w ∘ τ) := by
            rintro ⟨σ, hσ⟩
            have hinj : Function.Injective τ := fun a b hab => by
              apply σ.injective
              apply hind.1
              have ha := congrFun hσ a
              have hb := congrFun hσ b
              change (s ∘ σ) a = (s ∘ σ) b
              rw [← ha, ← hb]
              simp only [Function.comp_apply, hab]
            have hcard := Fintype.card_le_of_injective τ hinj
            simp only [Fintype.card_fin] at hcard
            omega
          rw [htopUF_not_orbit (w ∘ τ) horb]
          have hJ := congrArg (fun S => w ∈ S)
            (J.map_pullback (m + 1) k (by omega) hk le_top le_top τ X)
          exact iff_of_eq hJ
        · -- n → m + 1 (n ≤ m)
          subst hk_top
          rw [hmap_top, hmap_lt n hn (by omega)]
          ext w
          simp only [pullback, mem_setOf_eq]
          by_cases horb : inOrbit w
          · obtain ⟨σ, rfl⟩ := horb
            rw [htopUF_orbit σ]
            change pullback τ X ∈ W.map (fun v => v ∘ σ) ↔ _
            have h1 : pullback τ X ∈ W.map (fun v => v ∘ σ) ↔ pullback (σ ∘ τ) X ∈ W := Iff.rfl
            rw [h1, hW_agree_small hn (by omega) (σ ∘ τ) X]
            have hJ := congrArg (fun S => s ∈ S)
              (J.map_pullback n (m + 1) hn (by omega) le_top le_top (σ ∘ τ) X)
            exact iff_of_eq hJ
          · rw [htopUF_not_orbit w horb]
            have hJ := congrArg (fun S => w ∈ S)
              (J.map_pullback n (m + 1) hn (by omega) le_top le_top τ X)
            exact iff_of_eq hJ
        · -- n → k (both ≤ m)
          rw [hmap_lt k hk (by omega), hmap_lt n hn (by omega)]
          exact J.map_pullback n k hn hk le_top le_top τ X
      map_eq := fun _ => by
        rw [hmap_lt 2 (by omega) hm]
        exact J.map_eq le_top
      map_proj := fun n hn hN X => by
        have hle : n + 1 ≤ m + 1 := by exact_mod_cast hN
        by_cases htop : n = m
        · rcases htop.symm with rfl
          rw [hmap_lt m (by omega) le_rfl, hmap_top]
          ext w
          constructor
          · intro hw
            rw [J.map_proj m (by omega) le_top] at hw
            obtain ⟨y, hy⟩ := hw
            by_cases horb : inOrbit (Fin.snoc w y)
            · -- Fin.snoc w y = s ∘ σ: use independence of s to find y' ≠ y with Fin.snoc w y' ∈ J.map X
              obtain ⟨σ, hσ⟩ := horb
              let i₀ : Fin (m + 1) := σ (Fin.last m)
              -- Relate w to s ∘ i₀.succAbove via a permutation π of Fin m
              have hσ_ne : ∀ j : Fin m, σ j.castSucc ≠ i₀ := fun j h => by
                have := σ.injective h
                exact (Fin.castSucc_lt_last j).ne this
              let πf : Fin m → Fin m := fun j => (Fin.exists_succAbove_eq (hσ_ne j)).choose
              have hπf_spec : ∀ j : Fin m, i₀.succAbove (πf j) = σ j.castSucc := fun j =>
                (Fin.exists_succAbove_eq (hσ_ne j)).choose_spec
              have hπ_inj : Function.Injective πf := fun j1 j2 h => by
                have h1 : σ j1.castSucc = σ j2.castSucc := by
                  rw [← hπf_spec j1, ← hπf_spec j2, h]
                exact Fin.castSucc_inj.mp (σ.injective h1)
              let π : Equiv.Perm (Fin m) :=
                Equiv.ofBijective πf ⟨hπ_inj, Finite.injective_iff_surjective.mp hπ_inj⟩
              let πext : Equiv.Perm (Fin (m + 1)) :=
                { toFun := Fin.lastCases (Fin.last m) (fun j => (π j).castSucc)
                  invFun := Fin.lastCases (Fin.last m) (fun j => (π.symm j).castSucc)
                  left_inv := fun k => Fin.lastCases (by simp) (fun j => by simp) k
                  right_inv := fun k => Fin.lastCases (by simp) (fun j => by simp) k }
              have hsnoc_π : ∀ z : Dom lam,
                  Fin.snoc w z = Fin.snoc (s ∘ i₀.succAbove) z ∘ πext := fun z => by
                funext k
                refine Fin.lastCases ?_ (fun j => ?_) k
                · simp only [Function.comp_apply, πext, Equiv.coe_fn_mk, Fin.lastCases_last]
                  rw [Fin.snoc_last (α := fun _ => _) z w,
                    Fin.snoc_last (α := fun _ => _) z (s ∘ i₀.succAbove)]
                · simp only [Function.comp_apply, πext, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
                  rw [Fin.snoc_castSucc (α := fun _ => _) z w j,
                    Fin.snoc_castSucc (α := fun _ => _) z (s ∘ i₀.succAbove) (π j)]
                  have hwj : w j = s (σ j.castSucc) := by
                    have := congrFun hσ j.castSucc
                    rwa [Fin.snoc_castSucc (α := fun _ => _) y w j] at this
                  rw [hwj, ← hπf_spec j]
                  rfl
              have hy_eq : y = s i₀ := by
                have := congrFun hσ (Fin.last m)
                rwa [Fin.snoc_last (α := fun _ => _) y w] at this
              have hpull_mem : pullback πext X ∈
                  J.typeOf (by omega : 1 ≤ m + 1) le_top (Fin.snoc (s ∘ i₀.succAbove) (s i₀)) := by
                have hJ := congrArg (fun S => Fin.snoc (s ∘ i₀.succAbove) (s i₀) ∈ S)
                  (J.map_pullback (m + 1) (m + 1) (by omega) (by omega) le_top le_top πext X)
                change Fin.snoc (s ∘ i₀.succAbove) (s i₀) ∈ J.map (m + 1) (by omega) le_top (pullback πext X)
                rw [hJ]
                simp only [pullback, mem_setOf_eq]
                rw [← hsnoc_π (s i₀), ← hy_eq]
                exact hy
              obtain ⟨y', hy'ne, hy'mem⟩ :=
                exists_other_witness_of_not_inHull J (by omega : 1 ≤ m) (s ∘ i₀.succAbove) (s i₀)
                  (hind.2 i₀) (pullback πext X) hpull_mem
              have hy'X : Fin.snoc w y' ∈ J.map (m + 1) (by omega) le_top X := by
                have hJ := congrArg (fun S => Fin.snoc (s ∘ i₀.succAbove) y' ∈ S)
                  (J.map_pullback (m + 1) (m + 1) (by omega) (by omega) le_top le_top πext X)
                rw [hJ] at hy'mem
                simpa [pullback, ← hsnoc_π y'] using hy'mem
              have hnotorb' : ¬ inOrbit (Fin.snoc w y') := by
                rintro ⟨σ', hσ'⟩
                have hσ_eq : σ' = σ := by
                  have hrest : ∀ j : Fin m, σ' j.castSucc = σ j.castSucc := fun j => by
                    apply hind.1
                    have h1 := congrFun hσ' j.castSucc
                    have h2 := congrFun hσ j.castSucc
                    rw [Fin.snoc_castSucc (α := fun _ => _) y' w j] at h1
                    rw [Fin.snoc_castSucc (α := fun _ => _) y w j] at h2
                    exact h1.symm.trans h2
                  refine Equiv.ext fun k => Fin.lastCases ?_ (fun j => hrest j) k
                  by_contra hne
                  -- σ' (last m) must equal σ (last m) since both are bijections agreeing on castSucc
                  have hmem : σ' (Fin.last m) = σ (Fin.last m) := by
                    obtain ⟨a, ha⟩ := σ.surjective (σ' (Fin.last m))
                    refine Fin.lastCases ?_ (fun j => ?_) a ha
                    · intro h; exact h.symm
                    · intro h
                      have : σ' j.castSucc = σ' (Fin.last m) := (hrest j).trans h
                      exact absurd (σ'.injective this) (Fin.castSucc_lt_last j).ne
                  exact hne hmem
                have hy'eq : y' = s i₀ := by
                  have := congrFun hσ' (Fin.last m)
                  rw [Fin.snoc_last (α := fun _ => _) y' w, hσ_eq] at this
                  exact this
                exact hy'ne hy'eq
              refine ⟨y', ?_⟩
              change X ∈ topUF (Fin.snoc w y')
              rw [htopUF_not_orbit _ hnotorb']
              exact hy'X
            · refine ⟨y, ?_⟩
              change X ∈ topUF (Fin.snoc w y)
              rw [htopUF_not_orbit _ horb]
              exact hy
          · rintro ⟨y, hy⟩
            have hsub : X ⊆ pullback Fin.castSucc (proj X) := fun v hv => by
              refine ⟨v (Fin.last m), ?_⟩
              have hv_eq : Fin.snoc (v ∘ Fin.castSucc) (v (Fin.last m)) = v := by
                funext i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · exact Fin.snoc_last (α := fun _ => _) (v (Fin.last m)) (v ∘ Fin.castSucc)
                · exact Fin.snoc_castSucc (α := fun _ => _) (v (Fin.last m)) (v ∘ Fin.castSucc) j
              rwa [hv_eq]
            have hmem : pullback Fin.castSucc (proj X) ∈ topUF (Fin.snoc w y) :=
              (topUF (Fin.snoc w y)).sets_of_superset hy hsub
            by_cases horb : inOrbit (Fin.snoc w y)
            · obtain ⟨σ, hσ⟩ := horb
              rw [hσ, htopUF_orbit σ] at hmem
              have h1 : pullback (σ ∘ Fin.castSucc) (proj X) ∈ W := hmem
              rw [hW_agree_small (by omega : 1 ≤ m) le_rfl (σ ∘ Fin.castSucc) (proj X)] at h1
              change s ∈ J.map (m + 1) (by omega) le_top (pullback (σ ∘ Fin.castSucc) (proj X)) at h1
              have hJ := congrArg (fun S => s ∈ S)
                (J.map_pullback m (m + 1) (by omega) (by omega) le_top le_top (σ ∘ Fin.castSucc) (proj X))
              rw [hJ] at h1
              have hcs : s ∘ (σ ∘ Fin.castSucc) = w := by
                funext j
                have := congrFun hσ j.castSucc
                rw [Fin.snoc_castSucc (α := fun _ => _) y w j] at this
                exact this.symm
              simpa [pullback, hcs] using h1
            · rw [htopUF_not_orbit _ horb] at hmem
              change Fin.snoc w y ∈ J.map (m + 1) (by omega) le_top (pullback Fin.castSucc (proj X)) at hmem
              have hJ := congrArg (fun S => Fin.snoc w y ∈ S)
                (J.map_pullback m (m + 1) (by omega) (by omega) le_top le_top Fin.castSucc (proj X))
              rw [hJ] at hmem
              have hcs : Fin.snoc w y ∘ Fin.castSucc = w := by
                funext j; exact Fin.snoc_castSucc (α := fun _ => _) y w j
              simpa [pullback, hcs] using hmem
        · rw [hmap_lt n hn (by omega), hmap_lt (n + 1) (by omega) (by omega)]
          exact J.map_proj n hn le_top X
      map_lt := fun _ => by
        rw [hmap_lt 2 (by omega) hm]
        exact J.map_lt le_top
      map_init := fun _ β => by
        rw [hmap_lt 1 le_rfl (by omega)]
        exact J.map_init le_top β }
  refine ⟨J', fun n hn hnm => by funext X; exact hmap_lt n hn hnm X, ?_, ?_⟩
  · intro heq
    apply hWne
    apply Ultrafilter.ext
    intro X
    have h1 := iff_of_eq (congrArg (fun f => s ∈ f X) heq)
    change s ∈ mapFn' (m + 1) (by omega) le_rfl X ↔ s ∈ J.map (m + 1) (by omega) le_top X at h1
    rw [hmap_top] at h1
    have htop_s : topUF s = W := by
      have h := htopUF_orbit (1 : Equiv.Perm (Fin (m + 1)))
      exact h.trans (by simp)
    rw [mem_setOf_eq, htop_s] at h1
    exact h1
  · rintro ⟨K, hKm1, hK1, hK2⟩
    obtain ⟨p⟩ := ArityAPI.exists_pairing_of_infinite hκ
    have hK3 : (3 : ℕ∞) ≤ ((m + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 3 ≤ m + 2 by omega)
    have hK2le : (2 : ℕ∞) ≤ ((m + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    let Kc : AllArityAPI κ lam := K.codedAPI hK2le (K.arity_ge_three_satisfies_T7 hK3) p
    have hK_below : K.map (m + 1) (by omega) (by exact_mod_cast Nat.le_succ (m + 1)) =
        Kc.map (m + 1) (by omega) le_top := by
      funext X
      exact K.arity_ge_three_eq_coded_below_top hK3 p (m + 1) (by omega)
        (by exact_mod_cast (show m + 1 + 1 ≤ m + 2 by omega)) X
    have hJ_eq_K :
        J.map (m + 1) (by omega) le_top = Kc.map (m + 1) (by omega) le_top := by
      funext X
      apply ArityAPI.all_arity_eq_of_binary_eq J Kc p
      intro R
      rw [K.codedAPI_map2 hK2le (K.arity_ge_three_satisfies_T7 hK3) p]
      have h2 := congrFun hK2 R
      change K.map 2 (by omega) hK2le R = mapFn' 2 (by omega) (by exact_mod_cast (show 2 ≤ m + 1 by omega)) R at h2
      rw [hmap_lt 2 (by omega) hm R] at h2
      exact h2.symm
    have htop_eq : J'.map (m + 1) (by omega) le_rfl = J.map (m + 1) (by omega) le_top :=
      hKm1.symm.trans (hK_below.trans hJ_eq_K.symm)
    -- Contradict W ≠ Us
    apply hWne
    apply Ultrafilter.ext
    intro X
    have h1 := iff_of_eq (congrArg (fun f => s ∈ f X) htop_eq)
    change s ∈ mapFn' (m + 1) (by omega) le_rfl X ↔ s ∈ J.map (m + 1) (by omega) le_top X at h1
    rw [hmap_top] at h1
    have htop_s : topUF s = W := by
      have h := htopUF_orbit (1 : Equiv.Perm (Fin (m + 1)))
      exact h.trans (by simp)
    rw [mem_setOf_eq, htop_s] at h1
    exact h1

/-- **Theorem C(ii) (Necessity for Top-Arity Discrepancy, `N = m + 1 ≥ 3`)**:
Let `J : ArityAPI κ lam (m + 1)` with `m ≥ 2` (`N = m + 1 ≥ 3`) on an infinite `Dom κ`, and let
`Jc := ArityAPI.codedAPI (J.restrict ...) ... p` be its unique coded `AllArityAPI` extension.
If `s : Fin (m + 1) → Dom lam` has `J.typeOf s ≠ Jc.typeOf s`, then:
1. `Jc.typeOf s` is NOT `m`-generated (`¬ IsKGenerated m (Jc.typeOf s)`);
2. `s` has pairwise distinct coordinates (`Function.Injective s`);
3. No coordinate `s i` lies in the `Jc`-hull of `≤ m - 1` (`= N - 2`) other coordinates. -/
theorem top_arity_diff_necessary
    {m : ℕ} (hm : 2 ≤ m) (J : ArityAPI κ lam (m + 1)) (p : Dom κ × Dom κ ≃ Dom κ)
    (s : Fin (m + 1) → Dom lam)
    (hdiff : J.typeOf (by omega : 1 ≤ m + 1) le_rfl s ≠
      (J.codedAPI (by exact_mod_cast (show 2 ≤ m + 1 by omega))
        (J.arity_ge_three_satisfies_T7 (by exact_mod_cast (show 3 ≤ m + 1 by omega))) p).typeOf
          (by omega : 1 ≤ m + 1) le_top s) :
    let Jc := J.codedAPI (by exact_mod_cast (show 2 ≤ m + 1 by omega))
      (J.arity_ge_three_satisfies_T7 (by exact_mod_cast (show 3 ≤ m + 1 by omega))) p
    ¬ IsKGenerated m (Jc.typeOf (by omega : 1 ≤ m + 1) le_top s) ∧
    Function.Injective s ∧
    ∀ (i : Fin (m + 1)) (k : ℕ) (hk : 1 ≤ k) (_hkm : k + 1 ≤ m) (ι : Fin k → Fin (m + 1)),
      (∀ j, ι j ≠ i) → ¬ InHull Jc hk (s ∘ ι) (s i) := by
  intro Jc
  have hagree : ∀ (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m),
      J.map n hn (by exact_mod_cast Nat.le_succ_of_le hnm) = Jc.map n hn le_top :=
    fun n hn hnm => by
      funext X
      exact J.arity_ge_three_eq_coded_below_top (by exact_mod_cast (show 3 ≤ m + 1 by omega)) p n hn
        (by exact_mod_cast Nat.succ_le_succ hnm) X
  have hsame_marg : ∀ τ : Fin m → Fin (m + 1),
      (J.typeOf (by omega : 1 ≤ m + 1) le_rfl s).map (fun v => v ∘ τ) =
      (Jc.typeOf (by omega : 1 ≤ m + 1) le_top s).map (fun v => v ∘ τ) := by
    intro τ
    apply Ultrafilter.ext
    intro A
    have h1 := congrArg (fun S => s ∈ S)
      (J.map_pullback m (m + 1) (by omega) (by omega)
        (by exact_mod_cast Nat.le_succ m) le_rfl τ A)
    have h2 := congrArg (fun S => s ∈ S)
      (Jc.map_pullback m (m + 1) (by omega) (by omega) le_top le_top τ A)
    have h3 := congrArg (fun f => s ∘ τ ∈ f A) (hagree m (by omega) le_rfl)
    exact (iff_of_eq h1).trans ((iff_of_eq h3).trans (iff_of_eq h2).symm)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Not m-generated
    intro hgen
    exact hdiff (hgen (J.typeOf (by omega : 1 ≤ m + 1) le_rfl s) hsame_marg)
  · -- (2) s is injective
    intro a b hab
    by_contra hne
    -- Factor s through Fin m by collapsing b onto a
    let τ : Fin (m + 1) → Fin m := fun j =>
      if h : j = b then (Fin.exists_succAbove_eq hne).choose
      else (Fin.exists_succAbove_eq h).choose
    have hfac : s = (s ∘ b.succAbove) ∘ τ := by
      funext j
      simp only [Function.comp_apply, τ]
      split_ifs with h
      · subst h
        rw [(Fin.exists_succAbove_eq hne).choose_spec]
        exact hab.symm
      · rw [(Fin.exists_succAbove_eq h).choose_spec]
    apply hdiff
    apply Ultrafilter.ext
    intro X
    have h1 := congrArg (fun S => (s ∘ b.succAbove) ∈ S)
      (J.map_pullback (m + 1) m (by omega) (by omega) le_rfl (by exact_mod_cast Nat.le_succ m) τ X)
    have h2 := congrArg (fun S => (s ∘ b.succAbove) ∈ S)
      (Jc.map_pullback (m + 1) m (by omega) (by omega) le_top le_top τ X)
    have h3 := congrArg (fun f => (s ∘ b.succAbove) ∈ f (pullback τ X)) (hagree m (by omega) le_rfl)
    simp only [pullback, mem_setOf_eq, ← hfac] at h1 h2
    exact (iff_of_eq h1).symm.trans ((iff_of_eq h3).trans (iff_of_eq h2))
  · -- (3) No coordinate s i in Jc-hull of ≤ m - 1 other coordinates
    rintro i k hk hkm ι hιne ⟨f, hf⟩
    let ρ : Fin (k + 1) → Fin (m + 1) := Fin.lastCases i ι
    have hρ_s : s ∘ ρ = Fin.snoc (s ∘ ι) (s i) := by
      funext j
      refine Fin.lastCases ?_ (fun r => ?_) j
      · simp only [Function.comp_apply, ρ, Fin.lastCases_last]
        exact (Fin.snoc_last (α := fun _ => _) (s i) (s ∘ ι)).symm
      · simp only [Function.comp_apply, ρ, Fin.lastCases_castSucc]
        exact (Fin.snoc_castSucc (α := fun _ => _) (s i) (s ∘ ι) r).symm
    let G : Set (Fin (k + 1) → Dom κ) :=
      {u | u (Fin.last k) = f (u ∘ Fin.castSucc)}
    -- Since k + 1 ≤ m, J and Jc agree on G at arity k + 1, so pullback ρ G ∈ J.typeOf s too!
    have hG_Jc : s ∘ ρ ∈ Jc.map (k + 1) (by omega) le_top G := by rwa [hρ_s]
    have hG_J : s ∘ ρ ∈ J.map (k + 1) (by omega) (by exact_mod_cast Nat.le_succ_of_le hkm) G := by
      rwa [hagree (k + 1) (by omega) hkm]
    have hpullG_J : pullback ρ G ∈ J.typeOf (by omega : 1 ≤ m + 1) le_rfl s := by
      have hJ := congrArg (fun S => s ∈ S)
        (J.map_pullback (k + 1) (m + 1) (by omega) (by omega)
          (by exact_mod_cast Nat.le_succ_of_le hkm) le_rfl ρ G)
      exact hJ.mpr hG_J
    have hpullG_Jc : pullback ρ G ∈ Jc.typeOf (by omega : 1 ≤ m + 1) le_top s := by
      have hJc := congrArg (fun S => s ∈ S)
        (Jc.map_pullback (k + 1) (m + 1) (by omega) (by omega) le_top le_top ρ G)
      exact hJc.mpr hG_Jc
    -- Now every X : Set (Fin (m + 1) → Dom κ) agrees with pullback i.succAbove X' on pullback ρ G
    let ι' : Fin k → Fin m := fun r => (Fin.exists_succAbove_eq (hιne r)).choose
    have hι'_spec : ∀ r, i.succAbove (ι' r) = ι r := fun r =>
      (Fin.exists_succAbove_eq (hιne r)).choose_spec
    apply hdiff
    apply Ultrafilter.ext
    intro X
    let X' : Set (Fin m → Dom κ) :=
      {u | Function.update (fun j : Fin (m + 1) =>
              if h : j = i then f (u ∘ ι')
              else u (Fin.exists_succAbove_eq h).choose) i (f (u ∘ ι')) ∈ X}
    have heq_on_G : ∀ v : Fin (m + 1) → Dom κ, v ∈ pullback ρ G →
        (v ∈ X ↔ v ∈ pullback i.succAbove X') := fun v hv => by
      have hv_i : v i = f (v ∘ ι) := by
        have hlast : (v ∘ ρ) (Fin.last k) = v i := by simp [ρ]
        have hcs : (v ∘ ρ) ∘ Fin.castSucc = v ∘ ι := by
          funext r; simp [ρ]
        have hv' : (v ∘ ρ) (Fin.last k) = f ((v ∘ ρ) ∘ Fin.castSucc) := hv
        rwa [hlast, hcs] at hv'
      have hrecon : Function.update (fun j : Fin (m + 1) =>
              if h : j = i then f ((v ∘ i.succAbove) ∘ ι')
              else (v ∘ i.succAbove) (Fin.exists_succAbove_eq h).choose)
              i (f ((v ∘ i.succAbove) ∘ ι')) = v := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self]
          have hcomp : (v ∘ i.succAbove) ∘ ι' = v ∘ ι := by
            funext r; simp only [Function.comp_apply, hι'_spec r]
          rw [hcomp, hv_i]
        · simp only [Function.update_of_ne hj, dif_neg hj, Function.comp_apply]
          rw [(Fin.exists_succAbove_eq hj).choose_spec]
      simp only [pullback, mem_setOf_eq, X', hrecon]
    have hJ_iff : X ∈ J.typeOf (by omega : 1 ≤ m + 1) le_rfl s ↔
        pullback i.succAbove X' ∈ J.typeOf (by omega : 1 ≤ m + 1) le_rfl s := by
      constructor
      · intro hX
        exact (J.typeOf (by omega : 1 ≤ m + 1) le_rfl s).sets_of_superset
          ((J.typeOf (by omega : 1 ≤ m + 1) le_rfl s).inter_sets hX hpullG_J)
          (fun v ⟨hvX, hvG⟩ => (heq_on_G v hvG).mp hvX)
      · intro hX'
        exact (J.typeOf (by omega : 1 ≤ m + 1) le_rfl s).sets_of_superset
          ((J.typeOf (by omega : 1 ≤ m + 1) le_rfl s).inter_sets hX' hpullG_J)
          (fun v ⟨hvX', hvG⟩ => (heq_on_G v hvG).mpr hvX')
    have hJc_iff : X ∈ Jc.typeOf (by omega : 1 ≤ m + 1) le_top s ↔
        pullback i.succAbove X' ∈ Jc.typeOf (by omega : 1 ≤ m + 1) le_top s := by
      constructor
      · intro hX
        exact (Jc.typeOf (by omega : 1 ≤ m + 1) le_top s).sets_of_superset
          ((Jc.typeOf (by omega : 1 ≤ m + 1) le_top s).inter_sets hX hpullG_Jc)
          (fun v ⟨hvX, hvG⟩ => (heq_on_G v hvG).mp hvX)
      · intro hX'
        exact (Jc.typeOf (by omega : 1 ≤ m + 1) le_top s).sets_of_superset
          ((Jc.typeOf (by omega : 1 ≤ m + 1) le_top s).inter_sets hX' hpullG_Jc)
          (fun v ⟨hvX', hvG⟩ => (heq_on_G v hvG).mpr hvX')
    have hm_eq := congrArg (fun V => X' ∈ V) (hsame_marg i.succAbove)
    exact hJ_iff.trans ((iff_of_eq hm_eq).trans hJc_iff.symm)

end TheoremC

/-! ### Section 5: Theorem D (2-Generation of Pushforwards of Normal-Measure Powers) & Corollary D1 -/

section TheoremD

/-- A normal ultrafilter on `Dom κ`: contains all tail sets `{x | β < x}` and is closed under
diagonal intersections `{x | ∀ β < x, x ∈ F β}`. -/
structure IsNormalMeasure (κ : Ordinal.{0}) (U : Ultrafilter (Dom κ)) : Prop where
  tail : ∀ β : Dom κ, {x : Dom κ | β < x} ∈ U
  diagInter : ∀ F : Dom κ → Set (Dom κ), (∀ β, F β ∈ U) →
    {x : Dom κ | ∀ β < x, x ∈ F β} ∈ U

namespace IsNormalMeasure

variable {κ : Ordinal.{0}} {U : Ultrafilter (Dom κ)}

lemma nonempty_dom (_hU : IsNormalMeasure κ U) : Nonempty (Dom κ) := by
  obtain ⟨x, _⟩ := U.nonempty_of_mem U.univ_sets
  exact ⟨x⟩

lemma unbounded (hU : IsNormalMeasure κ U) {A : Set (Dom κ)} (hA : A ∈ U) (β : Dom κ) :
    ∃ x ∈ A, β < x := by
  obtain ⟨x, hxA, hxt⟩ := U.nonempty_of_mem (U.inter_sets hA (hU.tail β))
  exact ⟨x, hxA, hxt⟩

/-- Fodor's pressing-down lemma for a normal ultrafilter `U` on `Dom κ`. -/
theorem fodor (hU : IsNormalMeasure κ U) {A : Set (Dom κ)} (hA : A ∈ U)
    (f : Dom κ → Dom κ) (hreg : ∀ x ∈ A, f x < x) :
    ∃ β : Dom κ, {x ∈ A | f x = β} ∈ U := by
  by_contra h
  push Not at h
  have hF : ∀ β : Dom κ, {x : Dom κ | ¬ (x ∈ A ∧ f x = β)} ∈ U := fun β =>
    (Ultrafilter.compl_mem_iff_notMem.mpr (h β))
  have hD := hU.diagInter _ hF
  obtain ⟨x, hxD, hxA⟩ := U.nonempty_of_mem (U.inter_sets hD hA)
  exact hxD (f x) (hreg x hxA) ⟨hxA, rfl⟩

/-- Limit points of `H` in `Dom κ`: elements `x ∈ H` such that `H ∩ x` is cofinal in `x`. -/
def limPts (H : Set (Dom κ)) : Set (Dom κ) :=
  {x ∈ H | ∀ β < x, ∃ y ∈ H, β < y ∧ y < x}

lemma limPts_subset (H : Set (Dom κ)) : limPts H ⊆ H := fun _ hx => hx.1

lemma limPts_mem (hU : IsNormalMeasure κ U) {H : Set (Dom κ)} (hH : H ∈ U) :
    limPts H ∈ U := by
  by_contra hnot
  have hA : H \ limPts H ∈ U := U.inter_sets hH (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
  have hex : ∀ x ∈ H \ limPts H, ∃ β < x, ∀ y ∈ H, β < y → x ≤ y := by
    intro x ⟨hxH, hxnot⟩
    have h1 : ¬ ∀ β < x, ∃ y ∈ H, β < y ∧ y < x := fun hall => hxnot ⟨hxH, hall⟩
    push Not at h1
    exact h1
  let f : Dom κ → Dom κ := fun x =>
    if h : ∃ β < x, ∀ y ∈ H, β < y → x ≤ y then h.choose else x
  have hreg : ∀ x ∈ H \ limPts H, f x < x := by
    intro x hx
    have h := hex x hx
    simp only [f, dif_pos h]
    exact h.choose_spec.1
  obtain ⟨β₀, hB⟩ := hU.fodor hA f hreg
  obtain ⟨x₁, ⟨hx₁A, hx₁f⟩, hβx₁⟩ := hU.unbounded hB β₀
  obtain ⟨x₂, ⟨hx₂A, hx₂f⟩, hx₁x₂⟩ := hU.unbounded hB x₁
  have h₂ := hex x₂ hx₂A
  have hfx₂ : f x₂ = h₂.choose := by simp only [f, dif_pos h₂]
  have hno : ∀ y ∈ H, β₀ < y → x₂ ≤ y := by
    have hspec := h₂.choose_spec.2
    have hch : h₂.choose = β₀ := by rw [← hfx₂, hx₂f]
    rwa [hch] at hspec
  exact not_lt_of_ge (hno x₁ hx₁A.1 hβx₁) hx₁x₂

lemma limPts_iter_mem (hU : IsNormalMeasure κ U) {H : Set (Dom κ)} (hH : H ∈ U) :
    ∀ k : ℕ, (limPts^[k] H) ∈ U
  | 0 => hH
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hU.limPts_mem (hU.limPts_iter_mem hH k)

lemma limPts_iter_subset (H : Set (Dom κ)) : ∀ k : ℕ, limPts^[k] H ⊆ H
  | 0 => Set.Subset.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (limPts_subset _).trans (limPts_iter_subset H k)

/-- Strictly increasing `m`-tuples with all coordinates in `H`. -/
def incSet (H : Set (Dom κ)) (m : ℕ) : Set (Fin m → Dom κ) :=
  {t | StrictMono t ∧ ∀ i, t i ∈ H}

lemma exists_incSet_above (hU : IsNormalMeasure κ U) {H : Set (Dom κ)} (hH : H ∈ U) :
    ∀ (n : ℕ) (β : Dom κ), ∃ u ∈ incSet H n, ∀ i, β < u i
  | 0, _ => ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | n + 1, β => by
    obtain ⟨u, ⟨hu_sm, huH⟩, huβ⟩ := hU.exists_incSet_above hH n β
    let bound : Dom κ := if hn : 0 < n then u ⟨n - 1, by omega⟩ else β
    obtain ⟨x, hxH, hbx⟩ := hU.unbounded hH bound
    refine ⟨Fin.snoc u x, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      refine Fin.lastCases ?_ (fun j' => ?_) j hij
      · intro hij'
        have hi : i.1 < n := hij'
        let i' : Fin n := ⟨i.1, hi⟩
        have hieq : i = i'.castSucc := Fin.ext rfl
        rw [hieq, Fin.snoc_castSucc (α := fun _ => _) x u i', Fin.snoc_last (α := fun _ => _) x u]
        have hn : 0 < n := by omega
        have hle : u i' ≤ u ⟨n - 1, by omega⟩ := hu_sm.monotone (by
          change i'.1 ≤ n - 1; omega)
        have hbd : bound = u ⟨n - 1, by omega⟩ := dif_pos hn
        exact lt_of_le_of_lt hle (hbd ▸ hbx)
      · intro hij'
        have hi : i.1 < j'.1 := hij'
        let i' : Fin n := ⟨i.1, by omega⟩
        have hieq : i = i'.castSucc := Fin.ext rfl
        rw [hieq, Fin.snoc_castSucc (α := fun _ => _) x u i', Fin.snoc_castSucc (α := fun _ => _) x u j']
        exact hu_sm hi
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [Fin.snoc_last (α := fun _ => _) x u]; exact hxH
      · rw [Fin.snoc_castSucc (α := fun _ => _) x u i']; exact huH i'
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [Fin.snoc_last (α := fun _ => _) x u]
        by_cases hn : 0 < n
        · have hbd : bound = u ⟨n - 1, by omega⟩ := dif_pos hn
          exact lt_trans (huβ ⟨n - 1, by omega⟩) (hbd ▸ hbx)
        · have hbd : bound = β := dif_neg hn
          exact hbd ▸ hbx
      · rw [Fin.snoc_castSucc (α := fun _ => _) x u i']; exact huβ i'

/-- Iterated Fubini product `U^(m)` on `Fin m → Dom κ`, concentrated on strictly increasing
`m`-tuples (`incSet Set.univ m`). -/
noncomputable def rowbottomUF (U : Ultrafilter (Dom κ)) : (m : ℕ) → Ultrafilter (Fin m → Dom κ)
  | 0 => pure Fin.elim0
  | m + 1 => U.bind (fun x => (rowbottomUF U m).map (Fin.cons x))

lemma mem_rowbottomUF_succ (U : Ultrafilter (Dom κ)) (m : ℕ) (X : Set (Fin (m + 1) → Dom κ)) :
    X ∈ rowbottomUF U (m + 1) ↔ {x : Dom κ | {t | Fin.cons x t ∈ X} ∈ rowbottomUF U m} ∈ U :=
  Iff.rfl

lemma incSet_mem_rowbottomUF (hU : IsNormalMeasure κ U) :
    ∀ (m : ℕ) {H : Set (Dom κ)}, H ∈ U → incSet H m ∈ rowbottomUF U m
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, H, hH => by
    rw [mem_rowbottomUF_succ]
    refine U.sets_of_superset hH (fun x hx => ?_)
    have hH' : H ∩ {y | x < y} ∈ U := U.inter_sets hH (hU.tail x)
    refine (rowbottomUF U m).sets_of_superset (hU.incSet_mem_rowbottomUF m hH') (fun t ⟨ht_sm, htH⟩ => ?_)
    refine ⟨?_, ?_⟩
    · intro i j hij
      refine Fin.cases ?_ (fun i' => ?_) i hij
      · intro hij'
        refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j hij'
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (htH j').2
      · intro hij'
        refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun j' h => ?_) j hij'
        simp only [Fin.cons_succ]
        exact ht_sm (Fin.succ_lt_succ_iff.mp h)
    · intro i
      refine Fin.cases hx (fun i' => (htH i').1) i

/-- **Rowbottom's Theorem** (ultrafilter form): every set in `rowbottomUF U m` contains `[H]^m`
for some `H ∈ U`. -/
theorem normal_rowbottom (hU : IsNormalMeasure κ U) :
    ∀ (m : ℕ) {X : Set (Fin m → Dom κ)}, X ∈ rowbottomUF U m →
      ∃ H ∈ U, incSet H m ⊆ X
  | 0, X, hX => by
    refine ⟨Set.univ, U.univ_sets, fun t _ => ?_⟩
    have ht : t = Fin.elim0 := Subsingleton.elim _ _
    rwa [ht]
  | m + 1, X, hX => by
    rw [mem_rowbottomUF_succ] at hX
    let A : Set (Dom κ) := {x | {t | Fin.cons x t ∈ X} ∈ rowbottomUF U m}
    have hA : A ∈ U := hX
    have hex : ∀ x : Dom κ, ∃ Hx ∈ U, x ∈ A → incSet Hx m ⊆ {t | Fin.cons x t ∈ X} := by
      intro x
      by_cases hx : x ∈ A
      · obtain ⟨Hx, hHxU, hHxsub⟩ := hU.normal_rowbottom m hx
        exact ⟨Hx, hHxU, fun _ => hHxsub⟩
      · exact ⟨Set.univ, U.univ_sets, fun h => absurd h hx⟩
    let F : Dom κ → Set (Dom κ) := fun x => (hex x).choose
    have hFU : ∀ x, F x ∈ U := fun x => (hex x).choose_spec.1
    have hFsub : ∀ x ∈ A, incSet (F x) m ⊆ {t | Fin.cons x t ∈ X} := fun x hx =>
      (hex x).choose_spec.2 hx
    let D : Set (Dom κ) := {y | ∀ x < y, y ∈ F x}
    have hD : D ∈ U := hU.diagInter F hFU
    refine ⟨A ∩ D, U.inter_sets hA hD, fun t ⟨ht_sm, htAD⟩ => ?_⟩
    have hxA : t 0 ∈ A := (htAD 0).1
    have ht' : (t ∘ Fin.succ) ∈ incSet (F (t 0)) m := by
      refine ⟨fun i j hij => ht_sm (Fin.succ_lt_succ_iff.mpr hij), fun i => ?_⟩
      exact (htAD i.succ).2 (t 0) (ht_sm (Fin.succ_pos i))
    have hmem : Fin.cons (t 0) (t ∘ Fin.succ) ∈ X := hFsub (t 0) hxA ht'
    have hcons : Fin.cons (t 0) (t ∘ Fin.succ) = t := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    rwa [hcons] at hmem

/-- **Rowbottom's Theorem** (finite-coloring form): any finite coloring of `Fin m → Dom κ` is
constant on `incSet H m` for some `H ∈ U`. -/
theorem normal_rowbottom_color (hU : IsNormalMeasure κ U) (m : ℕ) {α : Type*} [Fintype α]
    (c : (Fin m → Dom κ) → α) :
    ∃ H ∈ U, ∃ k : α, ∀ t ∈ incSet H m, c t = k := by
  have hex_k : ∃ k : α, c ⁻¹' {k} ∈ rowbottomUF U m := by
    by_contra h
    push Not at h
    have hcompl : ∀ k : α, (c ⁻¹' {k})ᶜ ∈ rowbottomUF U m := fun k =>
      Ultrafilter.compl_mem_iff_notMem.mpr (h k)
    have hinter : (⋂ k ∈ (Finset.univ : Finset α), (c ⁻¹' {k})ᶜ) ∈ rowbottomUF U m :=
      (Filter.biInter_finset_mem Finset.univ).mpr (fun k _ => hcompl k)
    obtain ⟨t, ht⟩ := (rowbottomUF U m).nonempty_of_mem hinter
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_compl_iff,
      Set.mem_preimage, Set.mem_singleton_iff] at ht
    exact ht (c t) rfl
  obtain ⟨k, hk⟩ := hex_k
  obtain ⟨H, hHU, hHsub⟩ := hU.normal_rowbottom m hk
  exact ⟨H, hHU, k, fun t ht => hHsub ht⟩

/-- Extending a strictly increasing partial tuple on `S ⊆ Fin m` taking values in `limPts^[k] H₀`
(above a fixed floor `z₀`) to a full strictly increasing `m`-tuple in `incSet H₀ m`. -/
lemma extend_inc_from_subset (hU : IsNormalMeasure κ U) {H₀ : Set (Dom κ)} (hH₀ : H₀ ∈ U)
    (z₀ : Dom κ) (m : ℕ) :
    ∀ (k : ℕ) (S : Finset (Fin m)) (val : Fin m → Dom κ),
      (Finset.univ \ S).card ≤ k →
      (∀ i ∈ S, val i ∈ limPts^[k] H₀ ∧ z₀ < val i) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → val i < val j) →
      ∃ t ∈ incSet H₀ m, ∀ i ∈ S, t i = val i
  | 0, S, val, hcard, hval, hmono => by
    have hS : S = Finset.univ := by
      have hempty : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    refine ⟨val, ⟨fun i j hij => hmono i (hS ▸ Finset.mem_univ i) j (hS ▸ Finset.mem_univ j) hij,
      fun i => (hval i (hS ▸ Finset.mem_univ i)).1⟩, fun _ _ => rfl⟩
  | k + 1, S, val, hcard, hval, hmono => by
    by_cases hempty : Finset.univ \ S = ∅
    · have hS : S = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hi
        have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      refine ⟨val, ⟨fun i j hij => hmono i (hS ▸ Finset.mem_univ i) j (hS ▸ Finset.mem_univ j) hij,
        fun i => limPts_iter_subset H₀ (k + 1) (hval i (hS ▸ Finset.mem_univ i)).1⟩, fun _ _ => rfl⟩
    · obtain ⟨j₀, hj₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hj₀ : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀_mem).2
      let S_below : Finset (Fin m) := S.filter (· < j₀)
      let S_above : Finset (Fin m) := S.filter (j₀ < ·)
      let lo : Dom κ :=
        if h : S_below.Nonempty then val (S_below.max' h) else z₀
      have hlo_ge : z₀ ≤ lo := by
        by_cases h : S_below.Nonempty
        · simp only [lo, dif_pos h]
          exact le_of_lt (hval _ (Finset.mem_filter.mp (S_below.max'_mem h)).1).2
        · simp only [lo, dif_neg h]; exact le_rfl
      have hlo_below : ∀ i ∈ S, i < j₀ → val i ≤ lo := by
        intro i hiS hij
        have hi_mem : i ∈ S_below := Finset.mem_filter.mpr ⟨hiS, hij⟩
        have hne : S_below.Nonempty := ⟨i, hi_mem⟩
        simp only [lo, dif_pos hne]
        have hle : i ≤ S_below.max' hne := S_below.le_max' i hi_mem
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hmono i hiS _ (Finset.mem_filter.mp (S_below.max'_mem hne)).1 hlt)
      have hx_exists : ∃ x ∈ limPts^[k] H₀, lo < x ∧ ∀ i ∈ S, j₀ < i → x < val i := by
        by_cases ha : S_above.Nonempty
        · let hi_idx := S_above.min' ha
          have hhi_mem : hi_idx ∈ S_above := S_above.min'_mem ha
          have hhi_S : hi_idx ∈ S := (Finset.mem_filter.mp hhi_mem).1
          have hhi_gt : j₀ < hi_idx := (Finset.mem_filter.mp hhi_mem).2
          have hlo_lt_hi : lo < val hi_idx := by
            by_cases hb : S_below.Nonempty
            · simp only [lo, dif_pos hb]
              have hbm := Finset.mem_filter.mp (S_below.max'_mem hb)
              exact hmono _ hbm.1 hi_idx hhi_S (lt_trans hbm.2 hhi_gt)
            · simp only [lo, dif_neg hb]
              exact (hval hi_idx hhi_S).2
          have hhi_lim : val hi_idx ∈ limPts (limPts^[k] H₀) := by
            have := (hval hi_idx hhi_S).1
            rwa [Function.iterate_succ_apply'] at this
          obtain ⟨x, hxHk, hlo_x, hx_hi⟩ := hhi_lim.2 lo hlo_lt_hi
          refine ⟨x, hxHk, hlo_x, fun i hiS hji => ?_⟩
          have hi_ab : i ∈ S_above := Finset.mem_filter.mpr ⟨hiS, hji⟩
          have hle : hi_idx ≤ i := S_above.min'_le i hi_ab
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hx_hi
          · exact lt_trans hx_hi (hmono hi_idx hhi_S i hiS hlt)
        · obtain ⟨x, hxHk, hlo_x⟩ := hU.unbounded (hU.limPts_iter_mem hH₀ k) lo
          refine ⟨x, hxHk, hlo_x, fun i hiS hji => ?_⟩
          exact absurd ⟨i, Finset.mem_filter.mpr ⟨hiS, hji⟩⟩ ha
      obtain ⟨x, hxHk, hlo_x, hx_above⟩ := hx_exists
      let S' := insert j₀ S
      let val' := Function.update val j₀ x
      have hcard' : (Finset.univ \ S').card ≤ k := by
        have hsub : Finset.univ \ S' = (Finset.univ \ S).erase j₀ := by
          ext i; simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, not_or]
        rw [hsub, Finset.card_erase_of_mem hj₀_mem]
        omega
      have hval' : ∀ i ∈ S', val' i ∈ limPts^[k] H₀ ∧ z₀ < val' i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with hi_eq | hiS
        · rw [hi_eq]; simp only [val', Function.update_self]
          exact ⟨hxHk, lt_of_le_of_lt hlo_ge hlo_x⟩
        · have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hiS)
          simp only [val', Function.update_of_ne hne]
          have h1 := hval i hiS
          rw [Function.iterate_succ_apply'] at h1
          exact ⟨limPts_subset _ h1.1, h1.2⟩
      have hmono' : ∀ i ∈ S', ∀ j ∈ S', i < j → val' i < val' j := by
        intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hi_eq | hiS <;>
        rcases Finset.mem_insert.mp hj with hj_eq | hjS
        · rw [hi_eq, hj_eq] at hij; exact absurd hij (lt_irrefl _)
        · rw [hi_eq] at hij ⊢
          have hne : j ≠ j₀ := ne_of_gt hij
          simp only [val', Function.update_self, Function.update_of_ne hne]
          exact hx_above j hjS hij
        · rw [hj_eq] at hij ⊢
          have hne : i ≠ j₀ := ne_of_lt hij
          simp only [val', Function.update_self, Function.update_of_ne hne]
          exact lt_of_le_of_lt (hlo_below i hiS hij) hlo_x
        · have hni : i ≠ j₀ := fun h => hj₀ (h ▸ hiS)
          have hnj : j ≠ j₀ := fun h => hj₀ (h ▸ hjS)
          simp only [val', Function.update_of_ne hni, Function.update_of_ne hnj]
          exact hmono i hiS j hjS hij
      obtain ⟨t, ht_inc, ht_eq⟩ := hU.extend_inc_from_subset hH₀ z₀ m k S' val' hcard' hval' hmono'
      refine ⟨t, ht_inc, fun i hiS => ?_⟩
      have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hiS)
      have := ht_eq i (Finset.mem_insert_of_mem hiS)
      simpa only [val', Function.update_of_ne hne] using this

/-- Variant of `extend_inc_from_subset` that also keeps every newly filled coordinate strictly below
two reference tuples `s, t ∈ incSet (limPts^[k] H₀) m` agreeing with `val` on `S`. -/
lemma extend_inc_below_pair (hU : IsNormalMeasure κ U) {H₀ : Set (Dom κ)} (hH₀ : H₀ ∈ U)
    (z₀ : Dom κ) (m : ℕ) (s t : Fin m → Dom κ) (hs_sm : StrictMono s) (ht_sm : StrictMono t) :
    ∀ (k : ℕ) (S : Finset (Fin m)) (val : Fin m → Dom κ),
      (Finset.univ \ S).card ≤ k →
      (∀ i, s i ∈ limPts^[k] H₀ ∧ z₀ < s i) →
      (∀ i, t i ∈ limPts^[k] H₀ ∧ z₀ < t i) →
      (∀ i ∈ S, val i ∈ limPts^[k] H₀ ∧ z₀ < val i ∧ val i ≤ s i ∧ val i ≤ t i) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → val i < val j) →
      ∃ r ∈ incSet H₀ m, (∀ i ∈ S, r i = val i) ∧ (∀ i, r i ≤ s i ∧ r i ≤ t i)
  | 0, S, val, hcard, _, _, hval, hmono => by
    have hS : S = Finset.univ := by
      have hempty : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    refine ⟨val, ⟨fun i j hij => hmono i (hS ▸ Finset.mem_univ i) j (hS ▸ Finset.mem_univ j) hij,
      fun i => (hval i (hS ▸ Finset.mem_univ i)).1⟩, fun _ _ => rfl,
      fun i => ⟨(hval i (hS ▸ Finset.mem_univ i)).2.2.1, (hval i (hS ▸ Finset.mem_univ i)).2.2.2⟩⟩
  | k + 1, S, val, hcard, hsH, htH, hval, hmono => by
    by_cases hempty : Finset.univ \ S = ∅
    · have hS : S = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hi
        have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      refine ⟨val, ⟨fun i j hij => hmono i (hS ▸ Finset.mem_univ i) j (hS ▸ Finset.mem_univ j) hij,
        fun i => limPts_iter_subset H₀ (k + 1) (hval i (hS ▸ Finset.mem_univ i)).1⟩, fun _ _ => rfl,
        fun i => ⟨(hval i (hS ▸ Finset.mem_univ i)).2.2.1, (hval i (hS ▸ Finset.mem_univ i)).2.2.2⟩⟩
    · obtain ⟨j₀, hj₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hj₀ : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀_mem).2
      let S_below : Finset (Fin m) := S.filter (· < j₀)
      let S_above : Finset (Fin m) := S.filter (j₀ < ·)
      let lo : Dom κ :=
        if h : S_below.Nonempty then val (S_below.max' h) else z₀
      have hlo_ge : z₀ ≤ lo := by
        by_cases h : S_below.Nonempty
        · simp only [lo, dif_pos h]
          exact le_of_lt (hval _ (Finset.mem_filter.mp (S_below.max'_mem h)).1).2.1
        · simp only [lo, dif_neg h]; exact le_rfl
      have hlo_below : ∀ i ∈ S, i < j₀ → val i ≤ lo := by
        intro i hiS hij
        have hi_mem : i ∈ S_below := Finset.mem_filter.mpr ⟨hiS, hij⟩
        have hne : S_below.Nonempty := ⟨i, hi_mem⟩
        simp only [lo, dif_pos hne]
        have hle : i ≤ S_below.max' hne := S_below.le_max' i hi_mem
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hmono i hiS _ (Finset.mem_filter.mp (S_below.max'_mem hne)).1 hlt)
      have hlo_lt_s : lo < s j₀ := by
        by_cases hb : S_below.Nonempty
        · simp only [lo, dif_pos hb]
          have hbm := Finset.mem_filter.mp (S_below.max'_mem hb)
          exact lt_of_le_of_lt (hval _ hbm.1).2.2.1 (hs_sm hbm.2)
        · simp only [lo, dif_neg hb]; exact (hsH j₀).2
      have hlo_lt_t : lo < t j₀ := by
        by_cases hb : S_below.Nonempty
        · simp only [lo, dif_pos hb]
          have hbm := Finset.mem_filter.mp (S_below.max'_mem hb)
          exact lt_of_le_of_lt (hval _ hbm.1).2.2.2 (ht_sm hbm.2)
        · simp only [lo, dif_neg hb]; exact (htH j₀).2
      let hi_st : Dom κ := min (s j₀) (t j₀)
      have hhi_st_lim : hi_st ∈ limPts (limPts^[k] H₀) := by
        change min (s j₀) (t j₀) ∈ limPts (limPts^[k] H₀)
        rcases min_choice (s j₀) (t j₀) with h | h <;> rw [h]
        · have := (hsH j₀).1; rwa [Function.iterate_succ_apply'] at this
        · have := (htH j₀).1; rwa [Function.iterate_succ_apply'] at this
      have hlo_lt_hist : lo < hi_st := lt_min hlo_lt_s hlo_lt_t
      have hx_exists : ∃ x ∈ limPts^[k] H₀, lo < x ∧ x ≤ s j₀ ∧ x ≤ t j₀ ∧
          ∀ i ∈ S, j₀ < i → x < val i := by
        by_cases ha : S_above.Nonempty
        · let hi_idx := S_above.min' ha
          have hhi_mem : hi_idx ∈ S_above := S_above.min'_mem ha
          have hhi_S : hi_idx ∈ S := (Finset.mem_filter.mp hhi_mem).1
          have hhi_gt : j₀ < hi_idx := (Finset.mem_filter.mp hhi_mem).2
          have hlo_lt_hi : lo < val hi_idx := by
            by_cases hb : S_below.Nonempty
            · simp only [lo, dif_pos hb]
              have hbm := Finset.mem_filter.mp (S_below.max'_mem hb)
              exact hmono _ hbm.1 hi_idx hhi_S (lt_trans hbm.2 hhi_gt)
            · simp only [lo, dif_neg hb]
              exact (hval hi_idx hhi_S).2.1
          have hhi_lim : val hi_idx ∈ limPts (limPts^[k] H₀) := by
            have := (hval hi_idx hhi_S).1
            rwa [Function.iterate_succ_apply'] at this
          let hi : Dom κ := min hi_st (val hi_idx)
          have hhi_all : hi ∈ limPts (limPts^[k] H₀) := by
            change min hi_st (val hi_idx) ∈ limPts (limPts^[k] H₀)
            rcases min_choice hi_st (val hi_idx) with h | h <;> rw [h]
            · exact hhi_st_lim
            · exact hhi_lim
          obtain ⟨x, hxHk, hlo_x, hx_hi⟩ := hhi_all.2 lo (lt_min hlo_lt_hist hlo_lt_hi)
          have hx_st : x < hi_st := lt_of_lt_of_le hx_hi (min_le_left _ _)
          have hx_ab : x < val hi_idx := lt_of_lt_of_le hx_hi (min_le_right _ _)
          refine ⟨x, hxHk, hlo_x, le_of_lt (lt_of_lt_of_le hx_st (min_le_left _ _)),
            le_of_lt (lt_of_lt_of_le hx_st (min_le_right _ _)), fun i hiS hji => ?_⟩
          have hi_ab : i ∈ S_above := Finset.mem_filter.mpr ⟨hiS, hji⟩
          have hle : hi_idx ≤ i := S_above.min'_le i hi_ab
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hx_ab
          · exact lt_trans hx_ab (hmono hi_idx hhi_S i hiS hlt)
        · obtain ⟨x, hxHk, hlo_x, hx_st⟩ := hhi_st_lim.2 lo hlo_lt_hist
          refine ⟨x, hxHk, hlo_x, le_of_lt (lt_of_lt_of_le hx_st (min_le_left _ _)),
            le_of_lt (lt_of_lt_of_le hx_st (min_le_right _ _)), fun i hiS hji => ?_⟩
          exact absurd ⟨i, Finset.mem_filter.mpr ⟨hiS, hji⟩⟩ ha
      obtain ⟨x, hxHk, hlo_x, hx_s, hx_t, hx_above⟩ := hx_exists
      let S' := insert j₀ S
      let val' := Function.update val j₀ x
      have hcard' : (Finset.univ \ S').card ≤ k := by
        have hsub : Finset.univ \ S' = (Finset.univ \ S).erase j₀ := by
          ext i; simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, not_or]
        rw [hsub, Finset.card_erase_of_mem hj₀_mem]
        omega
      have hsH' : ∀ i, s i ∈ limPts^[k] H₀ ∧ z₀ < s i := fun i => by
        have h1 := hsH i; rw [Function.iterate_succ_apply'] at h1
        exact ⟨limPts_subset _ h1.1, h1.2⟩
      have htH' : ∀ i, t i ∈ limPts^[k] H₀ ∧ z₀ < t i := fun i => by
        have h1 := htH i; rw [Function.iterate_succ_apply'] at h1
        exact ⟨limPts_subset _ h1.1, h1.2⟩
      have hval' : ∀ i ∈ S', val' i ∈ limPts^[k] H₀ ∧ z₀ < val' i ∧ val' i ≤ s i ∧ val' i ≤ t i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with hi_eq | hiS
        · rw [hi_eq]; simp only [val', Function.update_self]
          exact ⟨hxHk, lt_of_le_of_lt hlo_ge hlo_x, hx_s, hx_t⟩
        · have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hiS)
          simp only [val', Function.update_of_ne hne]
          have h1 := hval i hiS; rw [Function.iterate_succ_apply'] at h1
          exact ⟨limPts_subset _ h1.1, h1.2⟩
      have hmono' : ∀ i ∈ S', ∀ j ∈ S', i < j → val' i < val' j := by
        intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hi_eq | hiS <;>
        rcases Finset.mem_insert.mp hj with hj_eq | hjS
        · rw [hi_eq, hj_eq] at hij; exact absurd hij (lt_irrefl _)
        · rw [hi_eq] at hij ⊢
          have hne : j ≠ j₀ := ne_of_gt hij
          simp only [val', Function.update_self, Function.update_of_ne hne]
          exact hx_above j hjS hij
        · rw [hj_eq] at hij ⊢
          have hne : i ≠ j₀ := ne_of_lt hij
          simp only [val', Function.update_self, Function.update_of_ne hne]
          exact lt_of_le_of_lt (hlo_below i hiS hij) hlo_x
        · have hni : i ≠ j₀ := fun h => hj₀ (h ▸ hiS)
          have hnj : j ≠ j₀ := fun h => hj₀ (h ▸ hjS)
          simp only [val', Function.update_of_ne hni, Function.update_of_ne hnj]
          exact hmono i hiS j hjS hij
      obtain ⟨r, hr_inc, hr_eq, hr_le⟩ :=
        hU.extend_inc_below_pair hH₀ z₀ m s t hs_sm ht_sm k S' val' hcard' hsH' htH' hval' hmono'
      refine ⟨r, hr_inc, fun i hiS => ?_, hr_le⟩
      have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hiS)
      have := hr_eq i (Finset.mem_insert_of_mem hiS)
      simpa only [val', Function.update_of_ne hne] using this

/-- **Erdős–Rado Canonicalization** for a normal ultrafilter `U` on `Dom κ`:
for any `f : (Fin m → Dom κ) → Dom κ`, there exist `H ∈ U` and a canonical coordinate set
`I : Finset (Fin m)` such that for all `s, t ∈ incSet H m`, `f s = f t ↔ ∀ i ∈ I, s i = t i`. -/
theorem normal_canon (hU : IsNormalMeasure κ U) (m : ℕ) (f : (Fin m → Dom κ) → Dom κ) :
    ∃ H ∈ U, ∃ I : Finset (Fin m),
      ∀ s ∈ incSet H m, ∀ t ∈ incSet H m, (f s = f t ↔ ∀ i ∈ I, s i = t i) := by
  -- Step 1: Homogenize joint order-type equality patterns on `Fin (2 * m) → Dom κ`.
  let P := {pq : (Fin m → Fin (2 * m)) × (Fin m → Fin (2 * m)) //
    StrictMono pq.1 ∧ StrictMono pq.2}
  letI : Fintype P := inferInstance
  let c : (Fin (2 * m) → Dom κ) → (P → Bool) := fun w pq =>
    decide (f (w ∘ pq.1.1) = f (w ∘ pq.1.2))
  obtain ⟨H₀, hH₀U, val, hval⟩ := hU.normal_rowbottom_color (2 * m) c
  have hval_iff : ∀ (w : Fin (2 * m) → Dom κ), w ∈ incSet H₀ (2 * m) →
      ∀ (p q : Fin m → Fin (2 * m)) (hp : StrictMono p) (hq : StrictMono q),
        (f (w ∘ p) = f (w ∘ q) ↔ val ⟨(p, q), hp, hq⟩ = true) := by
    intro w hw p q hp hq
    have hc := congrFun (hval w hw) ⟨(p, q), hp, hq⟩
    simp only [c] at hc
    rw [← hc, decide_eq_true_eq]
  -- Helper: any two tuples `s, t ∈ incSet H₀ m` embed into a single `w ∈ incSet H₀ (2 * m)`.
  have hembed : ∀ s ∈ incSet H₀ m, ∀ t ∈ incSet H₀ m,
      ∃ (w : Fin (2 * m) → Dom κ) (p q : Fin m → Fin (2 * m)),
        w ∈ incSet H₀ (2 * m) ∧ StrictMono p ∧ StrictMono q ∧ w ∘ p = s ∧ w ∘ q = t := by
    intro s ⟨hs_sm, hsH⟩ t ⟨ht_sm, htH⟩
    let S : Finset (Dom κ) := Finset.univ.image s ∪ Finset.univ.image t
    have hScard : S.card ≤ 2 * m := by
      have h1 : (Finset.univ.image s).card ≤ m :=
        (Finset.card_image_le).trans (by simp)
      have h2 : (Finset.univ.image t).card ≤ m :=
        (Finset.card_image_le).trans (by simp)
      exact (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨z₀⟩ := hU.nonempty_dom
    let bd : Dom κ := if h : S.Nonempty then S.max' h else z₀
    have hbd_ge : ∀ x ∈ S, x ≤ bd := by
      intro x hx
      have hne : S.Nonempty := ⟨x, hx⟩
      simp only [bd, dif_pos hne]
      exact S.le_max' x hx
    let d : ℕ := 2 * m - S.card
    obtain ⟨pad, ⟨hpad_sm, hpadH⟩, hpad_gt⟩ := hU.exists_incSet_above hH₀U d bd
    let T : Finset (Dom κ) := S ∪ Finset.univ.image pad
    have hdisj : Disjoint S (Finset.univ.image pad) := by
      rw [Finset.disjoint_left]
      intro x hxS hxP
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxP
      exact not_lt_of_ge (hbd_ge _ hxS) (hpad_gt r)
    have hTcard : T.card = 2 * m := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hpad_sm.injective,
        Finset.card_fin]
      omega
    let w : Fin (2 * m) → Dom κ := fun k => T.orderEmbOfFin hTcard k
    have hw_sm : StrictMono w := (T.orderEmbOfFin hTcard).strictMono
    have hw_H : ∀ k, w k ∈ H₀ := by
      intro k
      have hkT : w k ∈ T := T.orderEmbOfFin_mem hTcard k
      rcases Finset.mem_union.mp hkT with hS | hP
      · rcases Finset.mem_union.mp hS with hs' | ht'
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs'; exact hi ▸ hsH i
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht'; exact hi ▸ htH i
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hP; exact hr ▸ hpadH r
    have hrange : ∀ x ∈ T, ∃ k : Fin (2 * m), w k = x := by
      intro x hx
      have hmem : x ∈ Set.range (T.orderEmbOfFin hTcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact hmem
    have hsT : ∀ i : Fin m, s i ∈ T := fun i =>
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have htT : ∀ i : Fin m, t i ∈ T := fun i =>
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    let p : Fin m → Fin (2 * m) := fun i => (hrange (s i) (hsT i)).choose
    have hp_spec : ∀ i, w (p i) = s i := fun i => (hrange (s i) (hsT i)).choose_spec
    have hp_sm : StrictMono p := by
      intro i j hij
      by_contra hle
      have hge : p j ≤ p i := not_lt.mp hle
      exact not_lt_of_ge (hw_sm.monotone hge) (by rw [hp_spec i, hp_spec j]; exact hs_sm hij)
    let q : Fin m → Fin (2 * m) := fun i => (hrange (t i) (htT i)).choose
    have hq_spec : ∀ i, w (q i) = t i := fun i => (hrange (t i) (htT i)).choose_spec
    have hq_sm : StrictMono q := by
      intro i j hij
      by_contra hle
      have hge : q j ≤ q i := not_lt.mp hle
      exact not_lt_of_ge (hw_sm.monotone hge) (by rw [hq_spec i, hq_spec j]; exact ht_sm hij)
    exact ⟨w, p, q, ⟨hw_sm, hw_H⟩, hp_sm, hq_sm, funext hp_spec, funext hq_spec⟩
  -- Define the canonical coordinate set `I`.
  let inessential : Fin m → Prop := fun i =>
    ∀ s ∈ incSet H₀ m, ∀ t ∈ incSet H₀ m, (∀ j ≠ i, s j = t j) → f s = f t
  letI : DecidablePred inessential := Classical.decPred _
  let I : Finset (Fin m) := Finset.univ.filter (fun i => ¬ inessential i)
  -- Helper: if ANY single pair `s₁, s₂ ∈ incSet H₀ m` agrees off `i`, has `s₁ i < s₂ i`, and
  -- satisfies `f s₁ = f s₂`, then `inessential i`.
  have hiness_of_pair : ∀ (i : Fin m) (s₁ s₂ : Fin m → Dom κ),
      s₁ ∈ incSet H₀ m → s₂ ∈ incSet H₀ m → (∀ j ≠ i, s₁ j = s₂ j) → s₁ i < s₂ i →
      f s₁ = f s₂ → inessential i := by
    intro i s₁ s₂ hs₁ hs₂ hagree hlt hfeq
    have hm1 : 1 ≤ m := by have := i.isLt; omega
    -- Embed any `(a, b)` agreeing off `i` with `a i < b i` using the exact same `(p₀, q₀)`.
    let p₀ : Fin m → Fin (2 * m) := fun r =>
      Fin.castLE (by omega : m + 1 ≤ 2 * m) (i.succ.succAbove r)
    let q₀ : Fin m → Fin (2 * m) := fun r =>
      Fin.castLE (by omega : m + 1 ≤ 2 * m) (i.castSucc.succAbove r)
    have hp₀_sm : StrictMono p₀ := fun r₁ r₂ hr => by
      change (i.succ.succAbove r₁).1 < (i.succ.succAbove r₂).1
      exact Fin.succAbove_lt_succAbove_iff.mpr hr
    have hq₀_sm : StrictMono q₀ := fun r₁ r₂ hr => by
      change (i.castSucc.succAbove r₁).1 < (i.castSucc.succAbove r₂).1
      exact Fin.succAbove_lt_succAbove_iff.mpr hr
    have hsame_pat : ∀ (a b : Fin m → Dom κ), a ∈ incSet H₀ m → b ∈ incSet H₀ m →
        (∀ j ≠ i, a j = b j) → a i < b i →
        ∃ w ∈ incSet H₀ (2 * m), w ∘ p₀ = a ∧ w ∘ q₀ = b := by
      intro a b ⟨ha_sm, haH⟩ ⟨hb_sm, hbH⟩ hab hltab
      -- Build an `(m + 1)`-tuple `v` inserting `b i` right after `a i`, then pad to `2 * m`.
      let v : Fin (m + 1) → Dom κ := fun k =>
        if h : k.1 ≤ i.1 then a ⟨k.1, by omega⟩
        else b ⟨k.1 - 1, by omega⟩
      have hv_sm : StrictMono v := by
        intro k₁ k₂ hk
        by_cases h1 : k₁.1 ≤ i.1 <;> by_cases h2 : k₂.1 ≤ i.1
        · simp only [v, dif_pos h1, dif_pos h2]
          exact ha_sm hk
        · simp only [v, dif_pos h1, dif_neg h2]
          by_cases hk1i : k₁.1 = i.1
          · have hkeq : (⟨k₁.1, by omega⟩ : Fin m) = i := Fin.ext hk1i
            rw [hkeq]
            have hle : i.1 ≤ k₂.1 - 1 := by omega
            rcases eq_or_lt_of_le hle with heq | hlt'
            · have hkeq2 : (⟨k₂.1 - 1, by omega⟩ : Fin m) = i := Fin.ext heq.symm
              rw [hkeq2]; exact hltab
            · exact lt_trans hltab (hb_sm hlt')
          · have hlt1 : (⟨k₁.1, by omega⟩ : Fin m) < i := by change k₁.1 < i.1; omega
            have hne1 : (⟨k₁.1, by omega⟩ : Fin m) ≠ i := ne_of_lt hlt1
            rw [hab _ hne1]
            exact hb_sm (by change k₁.1 < k₂.1 - 1; omega)
        · omega
        · simp only [v, dif_neg h1, dif_neg h2]
          exact hb_sm (by change k₁.1 - 1 < k₂.1 - 1; omega)
      have hvH : ∀ k, v k ∈ H₀ := fun k => by
        by_cases h : k.1 ≤ i.1
        · simp only [v, dif_pos h]; exact haH _
        · simp only [v, dif_neg h]; exact hbH _
      have hv_p : ∀ r : Fin m, v (i.succ.succAbove r) = a r := by
        intro r
        by_cases hr : r.1 ≤ i.1
        · have hlt' : r.castSucc < i.succ := by change r.1 < i.1 + 1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
          simp only [v, Fin.val_castSucc, dif_pos hr]
        · have hge' : i.succ ≤ r.castSucc := by change i.1 + 1 ≤ r.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge']
          have hnot : ¬ (r.succ.1 ≤ i.1) := by simp; omega
          simp only [v, dif_neg hnot, Fin.val_succ, Nat.add_sub_cancel]
          exact (hab r (by intro h; subst h; omega)).symm
      have hv_q : ∀ r : Fin m, v (i.castSucc.succAbove r) = b r := by
        intro r
        by_cases hr : r.1 < i.1
        · have hlt' : r.castSucc < i.castSucc := by change r.1 < i.1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
          have hle' : r.castSucc.1 ≤ i.1 := by simp; omega
          simp only [v, dif_pos hle', Fin.val_castSucc]
          exact hab r (by intro h; subst h; omega)
        · have hge' : i.castSucc ≤ r.castSucc := by change i.1 ≤ r.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge']
          have hnot : ¬ (r.succ.1 ≤ i.1) := by simp; omega
          simp only [v, dif_neg hnot, Fin.val_succ, Nat.add_sub_cancel]
      -- Pad `v` from `m + 1` to `2 * m` above `v (Fin.last m)`
      obtain ⟨pad, ⟨hpad_sm, hpadH⟩, hpad_gt⟩ :=
        hU.exists_incSet_above hH₀U (2 * m - (m + 1)) (v (Fin.last m))
      let w : Fin (2 * m) → Dom κ := fun k =>
        if h : k.1 < m + 1 then v ⟨k.1, h⟩
        else pad ⟨k.1 - (m + 1), by omega⟩
      have hw_sm : StrictMono w := by
        intro k₁ k₂ hk
        by_cases h1 : k₁.1 < m + 1 <;> by_cases h2 : k₂.1 < m + 1
        · simp only [w, dif_pos h1, dif_pos h2]; exact hv_sm hk
        · simp only [w, dif_pos h1, dif_neg h2]
          exact lt_of_le_of_lt (hv_sm.monotone (Fin.le_last _)) (hpad_gt _)
        · omega
        · simp only [w, dif_neg h1, dif_neg h2]
          exact hpad_sm (by change k₁.1 - (m + 1) < k₂.1 - (m + 1); omega)
      have hwH : ∀ k, w k ∈ H₀ := fun k => by
        by_cases h : k.1 < m + 1
        · simp only [w, dif_pos h]; exact hvH _
        · simp only [w, dif_neg h]; exact hpadH _
      refine ⟨w, ⟨hw_sm, hwH⟩, ?_, ?_⟩
      · funext r
        simp only [Function.comp_apply, p₀, w, Fin.val_castLE, (i.succ.succAbove r).isLt, dif_pos]
        exact hv_p r
      · funext r
        simp only [Function.comp_apply, q₀, w, Fin.val_castLE, (i.castSucc.succAbove r).isLt, dif_pos]
        exact hv_q r
    obtain ⟨w₀, hw₀, hw₀p, hw₀q⟩ := hsame_pat s₁ s₂ hs₁ hs₂ hagree hlt
    have hval_true : val ⟨(p₀, q₀), hp₀_sm, hq₀_sm⟩ = true := by
      rw [← hval_iff w₀ hw₀ p₀ q₀ hp₀_sm hq₀_sm, hw₀p, hw₀q]
      exact hfeq
    intro a ha b hb hab
    rcases lt_trichotomy (a i) (b i) with hlt' | heq' | hgt'
    · obtain ⟨w, hw, hwp, hwq⟩ := hsame_pat a b ha hb hab hlt'
      rw [← hwp, ← hwq, hval_iff w hw p₀ q₀ hp₀_sm hq₀_sm]
      exact hval_true
    · have : a = b := funext fun j => by
        by_cases hj : j = i
        · subst hj; exact heq'
        · exact hab j hj
      rw [this]
    · obtain ⟨w, hw, hwp, hwq⟩ := hsame_pat b a hb ha (fun j hj => (hab j hj).symm) hgt'
      symm
      rw [← hwp, ← hwq, hval_iff w hw p₀ q₀ hp₀_sm hq₀_sm]
      exact hval_true
  -- Step 2: Strong induction on `i : ℕ`: if `val (p, q) = true` and `p i < q i`, then `inessential i`.
  have hshift_iness : ∀ (p q : Fin m → Fin (2 * m)) (hp : StrictMono p) (hq : StrictMono q),
      val ⟨(p, q), hp, hq⟩ = true →
      ∀ (n : ℕ) (hn : n < m), p ⟨n, hn⟩ < q ⟨n, hn⟩ → inessential ⟨n, hn⟩ := by
    intro p q hp hq hv n
    refine Nat.strong_induction_on n ?_
    intro n ih hn hpq
    let i : Fin m := ⟨n, hn⟩
    let k₀ : Fin (2 * m) := p i
    obtain ⟨z₀⟩ := hU.nonempty_dom
    obtain ⟨v, ⟨hv_sm, hvH⟩, _⟩ := hU.exists_incSet_above hH₀U (2 * m + 1) z₀
    let w₁ : Fin (2 * m) → Dom κ := v ∘ k₀.succ.succAbove
    let w₂ : Fin (2 * m) → Dom κ := v ∘ k₀.castSucc.succAbove
    have hw₁ : w₁ ∈ incSet H₀ (2 * m) :=
      ⟨hv_sm.comp (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h), fun k => hvH _⟩
    have hw₂ : w₂ ∈ incSet H₀ (2 * m) :=
      ⟨hv_sm.comp (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h), fun k => hvH _⟩
    have hw_eq : ∀ k : Fin (2 * m), k ≠ k₀ → w₁ k = w₂ k := by
      intro k hk
      simp only [w₁, w₂, Function.comp_apply]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have h1 : k.castSucc < k₀.succ := by change k.1 < k₀.1 + 1; exact Nat.lt_succ_of_lt hlt
        have h2 : k.castSucc < k₀.castSucc := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      · have h1 : k₀.succ ≤ k.castSucc := by change k₀.1 + 1 ≤ k.1; exact hgt
        have h2 : k₀.castSucc ≤ k.castSucc := le_of_lt hgt
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    have hw_lt : w₁ k₀ < w₂ k₀ := by
      simp only [w₁, w₂, Function.comp_apply]
      have h1 : k₀.castSucc < k₀.succ := Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ le_rfl]
      exact hv_sm h1
    have hs₁ : w₁ ∘ p ∈ incSet H₀ m := ⟨hw₁.1.comp hp, fun r => hw₁.2 _⟩
    have hs₂ : w₂ ∘ p ∈ incSet H₀ m := ⟨hw₂.1.comp hp, fun r => hw₂.2 _⟩
    have ht₁ : w₁ ∘ q ∈ incSet H₀ m := ⟨hw₁.1.comp hq, fun r => hw₁.2 _⟩
    have ht₂ : w₂ ∘ q ∈ incSet H₀ m := ⟨hw₂.1.comp hq, fun r => hw₂.2 _⟩
    have hf1 : f (w₁ ∘ p) = f (w₁ ∘ q) := (hval_iff w₁ hw₁ p q hp hq).mpr hv
    have hf2 : f (w₂ ∘ p) = f (w₂ ∘ q) := (hval_iff w₂ hw₂ p q hp hq).mpr hv
    have hfeq_t : f (w₁ ∘ q) = f (w₂ ∘ q) := by
      by_cases hex : ∃ j : Fin m, q j = k₀
      · obtain ⟨j, hj⟩ := hex
        have hji : j < i := by
          by_contra hle
          have hij : i ≤ j := not_lt.mp hle
          exact not_lt_of_ge (hq.monotone hij) (hj.symm ▸ hpq)
        have hpqj : p j < q j := lt_of_lt_of_eq (hp hji) hj.symm
        have hj_iness : inessential j := ih j.1 hji j.isLt hpqj
        exact hj_iness (w₁ ∘ q) ht₁ (w₂ ∘ q) ht₂ (fun r hr =>
          hw_eq (q r) (fun h => hr (hq.injective (h.trans hj.symm))))
      · push Not at hex
        have : w₁ ∘ q = w₂ ∘ q := funext fun r => hw_eq (q r) (hex r)
        rw [this]
    have hfeq_s : f (w₁ ∘ p) = f (w₂ ∘ p) := hf1.trans (hfeq_t.trans hf2.symm)
    exact hiness_of_pair i (w₁ ∘ p) (w₂ ∘ p) hs₁ hs₂
      (fun r hr => hw_eq (p r) (fun h => hr (hp.injective h))) hw_lt hfeq_s
  -- Step 3: Choose `H := limPts^[m] H₀ ∩ {x | z₀ < x} ∈ U` and prove both directions.
  obtain ⟨z₀⟩ := hU.nonempty_dom
  let H : Set (Dom κ) := limPts^[m] H₀ ∩ {x | z₀ < x}
  have hHU : H ∈ U := U.inter_sets (hU.limPts_iter_mem hH₀U m) (hU.tail z₀)
  refine ⟨H, hHU, I, fun s hs t ht => ⟨?_, ?_⟩⟩
  · -- Direction `→`: `f s = f t → ∀ i ∈ I, s i = t i`.
    intro hfeq i hiI
    have hni : ¬ inessential i := (Finset.mem_filter.mp hiI).2
    have hs₀ : s ∈ incSet H₀ m := ⟨hs.1, fun r => limPts_iter_subset H₀ m (hs.2 r).1⟩
    have ht₀ : t ∈ incSet H₀ m := ⟨ht.1, fun r => limPts_iter_subset H₀ m (ht.2 r).1⟩
    obtain ⟨w, p, q, hw, hp, hq, hwp, hwq⟩ := hembed s hs₀ t ht₀
    have hv : val ⟨(p, q), hp, hq⟩ = true := by
      rw [← hval_iff w hw p q hp hq, hwp, hwq]; exact hfeq
    have hv_sym : val ⟨(q, p), hq, hp⟩ = true := by
      rw [← hval_iff w hw q p hq hp, hwp, hwq]; exact hfeq.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpq : p i < q i := by
        by_contra hge
        exact not_lt_of_ge (hw.1.monotone (not_lt.mp hge)) (by
          have h1 := congrFun hwp i; have h2 := congrFun hwq i
          simp only [Function.comp_apply] at h1 h2; rwa [h1, h2])
      exact hni (hshift_iness p q hp hq hv i.1 i.isLt hpq)
    · have hqp : q i < p i := by
        by_contra hge
        exact not_lt_of_ge (hw.1.monotone (not_lt.mp hge)) (by
          have h1 := congrFun hwp i; have h2 := congrFun hwq i
          simp only [Function.comp_apply] at h1 h2; rwa [h1, h2])
      exact hni (hshift_iness q p hq hp hv_sym i.1 i.isLt hqp)
  · -- Direction `←`: `(∀ i ∈ I, s i = t i) → f s = f t`.
    intro hagree
    have hs₀ : s ∈ incSet H₀ m := ⟨hs.1, fun r => limPts_iter_subset H₀ m (hs.2 r).1⟩
    have ht₀ : t ∈ incSet H₀ m := ⟨ht.1, fun r => limPts_iter_subset H₀ m (ht.2 r).1⟩
    have hcard : (Finset.univ \ I).card ≤ m :=
      (Finset.card_le_card (Finset.sdiff_subset)).trans (by simp)
    obtain ⟨r, hr₀, hr_eq, hr_le⟩ :=
      hU.extend_inc_below_pair hH₀U z₀ m s t hs.1 ht.1 m I s hcard
        (fun i => hs.2 i) (fun i => ht.2 i)
        (fun i hi => ⟨(hs.2 i).1, (hs.2 i).2, le_rfl, le_of_eq (hagree i hi)⟩)
        (fun i _ j _ hij => hs.1 hij)
    -- Helper: for any `a ∈ incSet H₀ m` with `∀ i, r i ≤ a i` and `∀ i ∈ I, r i = a i`, `f a = f r`.
    have hstep : ∀ a ∈ incSet H₀ m, (∀ i, r i ≤ a i) → (∀ i ∈ I, r i = a i) → f a = f r := by
      intro a ha hle haI
      let hyb : ℕ → Fin m → Dom κ := fun k i => if i.1 < k then r i else a i
      have hhyb_inc : ∀ k, hyb k ∈ incSet H₀ m := fun k => by
        refine ⟨fun i j hij => ?_, fun i => by
          by_cases h : i.1 < k
          · simp only [hyb, if_pos h]; exact hr₀.2 i
          · simp only [hyb, if_neg h]; exact ha.2 i⟩
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [hyb, if_pos hi, if_pos hj]; exact hr₀.1 hij
        · simp only [hyb, if_pos hi, if_neg hj]; exact lt_of_le_of_lt (hle i) (ha.1 hij)
        · exact absurd (lt_trans (show i.1 < j.1 from hij) hj) hi
        · simp only [hyb, if_neg hi, if_neg hj]; exact ha.1 hij
      have hind : ∀ k ≤ m, f (hyb 0) = f (hyb k) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [ih (Nat.le_of_succ_le hk)]
          let idx : Fin m := ⟨k, hk⟩
          by_cases hidx : idx ∈ I
          · have heq : hyb k = hyb (k + 1) := by
              funext i
              by_cases h1 : i.1 < k
              · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
                simp only [hyb, if_pos h1, if_pos h2]
              · by_cases h2 : i.1 = k
                · have hieq : i = idx := Fin.ext h2
                  subst hieq
                  simp only [hyb, idx, lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
                  exact (haI idx hidx).symm
                · have h3 : ¬ (i.1 < k + 1) := by omega
                  simp only [hyb, if_neg h1, if_neg h3]
            rw [heq]
          · have hiness : inessential idx := by
              by_contra hnot
              exact hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            exact hiness (hyb k) (hhyb_inc k) (hyb (k + 1)) (hhyb_inc (k + 1)) (fun i hi => by
              have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
              by_cases h1 : i.1 < k
              · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
                simp only [hyb, if_pos h1, if_pos h2]
              · have h2 : ¬ (i.1 < k + 1) := by omega
                simp only [hyb, if_neg h1, if_neg h2])
      have h0 : hyb 0 = a := funext fun i => by simp [hyb]
      have hm_eq : hyb m = r := funext fun i => by simp [hyb, i.isLt]
      simpa only [h0, hm_eq] using hind m le_rfl
    have hfs := hstep s hs₀ (fun i => (hr_le i).1) hr_eq
    have hft := hstep t ht₀ (fun i => (hr_le i).2) (fun i hi => (hr_eq i hi).trans (hagree i hi))
    exact hfs.trans hft.symm

/-- **Theorem D (2-Generation of Pushforwards of Normal-Measure Finite Powers)**:
If `U` is a normal ultrafilter on `Dom κ`, `m, N : ℕ`, and `F : (Fin m → Dom κ) → (Fin N → Dom κ)`,
then the pushforward ultrafilter `V := (rowbottomUF U m).map F` on `Fin N → Dom κ` is
**2-generated** (`IsKGenerated 2 V`) — uniquely determined by its 2-marginals. -/
theorem normal_pushforward_two_generated (hU : IsNormalMeasure κ U) (m N : ℕ)
    (F : (Fin m → Dom κ) → (Fin N → Dom κ)) :
    IsKGenerated 2 ((rowbottomUF U m).map F) := by
  let V : Ultrafilter (Fin N → Dom κ) := (rowbottomUF U m).map F
  intro W hWmarg
  -- Since `W` and `V` are ultrafilters, it suffices to show `∀ X ∈ V, X ∈ W`.
  have hle : (W : Filter (Fin N → Dom κ)) ≤ (V : Filter (Fin N → Dom κ)) := by
    intro X hXV
    -- Step 1: Rowbottom on `F ⁻¹' X ∈ rowbottomUF U m`.
    obtain ⟨H_X, hHXU, hHXsub⟩ := hU.normal_rowbottom m hXV
    -- Step 2: Canonicalize each coordinate `a : Fin N`.
    have hcanon : ∀ a : Fin N, ∃ H_a ∈ U, ∃ I_a : Finset (Fin m),
        ∀ s ∈ incSet H_a m, ∀ t ∈ incSet H_a m,
          (F s a = F t a ↔ ∀ i ∈ I_a, s i = t i) :=
      fun a => hU.normal_canon m (fun t => F t a)
    let H_coord : Fin N → Set (Dom κ) := fun a => (hcanon a).choose
    have hH_coord_U : ∀ a, H_coord a ∈ U := fun a => (hcanon a).choose_spec.1
    let I : Fin N → Finset (Fin m) := fun a => (hcanon a).choose_spec.2.choose
    have hI_spec : ∀ a s, s ∈ incSet (H_coord a) m → ∀ t, t ∈ incSet (H_coord a) m →
        (F s a = F t a ↔ ∀ i ∈ I a, s i = t i) :=
      fun a => (hcanon a).choose_spec.2.choose_spec
    -- Step 3: Intersect `H_X` and all `H_coord a` into `H₀ ∈ U`.
    let H₀ : Set (Dom κ) := H_X ∩ (⋂ a ∈ (Finset.univ : Finset (Fin N)), H_coord a)
    have hH₀U : H₀ ∈ U :=
      U.inter_sets hHXU ((Filter.biInter_finset_mem Finset.univ).mpr (fun a _ => hH_coord_U a))
    have hH₀_X : H₀ ⊆ H_X := Set.inter_subset_left
    have hH₀_coord : ∀ a : Fin N, H₀ ⊆ H_coord a := fun a x hx =>
      (Set.mem_iInter₂.mp hx.2) a (Finset.mem_univ a)
    -- Step 4: Decoding functions `g a i : Dom κ → Dom κ` recovering `t i` from `F t a` on `incSet H₀ m`.
    let g : Fin N → Fin m → Dom κ → Dom κ := fun a i y =>
      if h : ∃ t ∈ incSet H₀ m, F t a = y then h.choose i else y
    have hg_spec : ∀ (t : Fin m → Dom κ), t ∈ incSet H₀ m →
        ∀ (a : Fin N), ∀ i ∈ I a, g a i (F t a) = t i := by
      intro t ht a i hi
      have hex : ∃ s ∈ incSet H₀ m, F s a = F t a := ⟨t, ht, rfl⟩
      simp only [g, dif_pos hex]
      have hs0 : hex.choose ∈ incSet H₀ m := hex.choose_spec.1
      have hs_a : hex.choose ∈ incSet (H_coord a) m := ⟨hs0.1, fun r => hH₀_coord a (hs0.2 r)⟩
      have ht_a : t ∈ incSet (H_coord a) m := ⟨ht.1, fun r => hH₀_coord a (ht.2 r)⟩
      exact ((hI_spec a hex.choose hs_a t ht_a).mp hex.choose_spec.2) i hi
    -- Step 5: Shrink `H₀` to `H' := limPts^[m] H₀ ∩ {x | z₀ < x} ∈ U`.
    obtain ⟨z₀⟩ := hU.nonempty_dom
    let H' : Set (Dom κ) := limPts^[m] H₀ ∩ {x | z₀ < x}
    have hH'U : H' ∈ U := U.inter_sets (hU.limPts_iter_mem hH₀U m) (hU.tail z₀)
    have hH'_sub : H' ⊆ H₀ := fun x hx => limPts_iter_subset H₀ m hx.1
    have hH'_inc : incSet H' m ∈ rowbottomUF U m := hU.incSet_mem_rowbottomUF m hH'U
    -- Helper: any 2-marginal pullback in `V` is in `W`.
    have h2marg : ∀ (τ : Fin 2 → Fin N) (A : Set (Fin 2 → Dom κ)),
        pullback τ A ∈ V → pullback τ A ∈ W := fun τ A hAV => by
      have h1 : A ∈ V.map (fun v => v ∘ τ) := hAV
      rw [← hWmarg τ] at h1
      exact h1
    -- Step 6: Build the finitely many 2-marginal sets in `W`.
    -- (a) Image sets: `M_img a := {y | ∃ t ∈ incSet H' m, F t a = y a}`.
    let M_img : Fin N → Set (Fin N → Dom κ) := fun a =>
      {y | ∃ t ∈ incSet H' m, F t a = y a}
    have hM_img_W : ∀ a : Fin N, M_img a ∈ W := fun a => by
      let τ : Fin 2 → Fin N := fun _ => a
      let A : Set (Fin 2 → Dom κ) := {u | ∃ t ∈ incSet H' m, F t a = u 0}
      have heq : M_img a = pullback τ A := rfl
      rw [heq]
      apply h2marg τ A
      exact (rowbottomUF U m).sets_of_superset hH'_inc (fun t ht => ⟨t, ht, rfl⟩)
    -- (b) Compatibility sets for `(a, b) : Fin N × Fin N`:
    let M_pair : (Fin N × Fin N) → Set (Fin N → Dom κ) := fun ab =>
      {y | (∀ i ∈ I ab.1, ∀ j ∈ I ab.2, i = j → g ab.1 i (y ab.1) = g ab.2 j (y ab.2)) ∧
           (∀ i ∈ I ab.1, ∀ j ∈ I ab.2, i < j → g ab.1 i (y ab.1) < g ab.2 j (y ab.2))}
    have hM_pair_W : ∀ ab : Fin N × Fin N, M_pair ab ∈ W := fun ⟨a, b⟩ => by
      let τ : Fin 2 → Fin N := ![a, b]
      let A : Set (Fin 2 → Dom κ) :=
        {u | (∀ i ∈ I a, ∀ j ∈ I b, i = j → g a i (u 0) = g b j (u 1)) ∧
             (∀ i ∈ I a, ∀ j ∈ I b, i < j → g a i (u 0) < g b j (u 1))}
      have heq : M_pair (a, b) = pullback τ A := rfl
      rw [heq]
      apply h2marg τ A
      refine (rowbottomUF U m).sets_of_superset hH'_inc (fun t ht => ?_)
      have ht0 : t ∈ incSet H₀ m := ⟨ht.1, fun r => hH'_sub (ht.2 r)⟩
      refine ⟨fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩
      · simp only [τ, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hg_spec t ht0 a i hi, hg_spec t ht0 b j hj, hij]
      · simp only [τ, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hg_spec t ht0 a i hi, hg_spec t ht0 b j hj]
        exact ht.1 hij
    -- Intersect all `M_img a` and `M_pair ab` into `M ∈ W`.
    let M : Set (Fin N → Dom κ) :=
      (⋂ a ∈ (Finset.univ : Finset (Fin N)), M_img a) ∩
      (⋂ ab ∈ (Finset.univ : Finset (Fin N × Fin N)), M_pair ab)
    have hMW : M ∈ W := W.inter_sets
      ((Filter.biInter_finset_mem Finset.univ).mpr (fun a _ => hM_img_W a))
      ((Filter.biInter_finset_mem Finset.univ).mpr (fun ab _ => hM_pair_W ab))
    -- Step 7: Show `M ⊆ X`.
    refine W.sets_of_superset hMW (fun y hy => ?_)
    have hy_img : ∀ a : Fin N, ∃ t ∈ incSet H' m, F t a = y a := fun a =>
      (Set.mem_iInter₂.mp hy.1) a (Finset.mem_univ a)
    have hy_eq : ∀ (a b : Fin N) (i : Fin m), i ∈ I a → i ∈ I b →
        g a i (y a) = g b i (y b) := fun a b i hi hj =>
      ((Set.mem_iInter₂.mp hy.2) (a, b) (Finset.mem_univ _)).1 i hi i hj rfl
    have hy_lt : ∀ (a b : Fin N) (i j : Fin m), i ∈ I a → j ∈ I b → i < j →
        g a i (y a) < g b j (y b) := fun a b i j hi hj hij =>
      ((Set.mem_iInter₂.mp hy.2) (a, b) (Finset.mem_univ _)).2 i hi j hj hij
    let S : Finset (Fin m) := Finset.univ.biUnion I
    let val : Fin m → Dom κ := fun i =>
      if h : ∃ a : Fin N, i ∈ I a then g h.choose i (y h.choose) else z₀
    have hval_coord : ∀ (a : Fin N) (i : Fin m), i ∈ I a → val i = g a i (y a) := by
      intro a i hi
      have hex : ∃ b : Fin N, i ∈ I b := ⟨a, hi⟩
      simp only [val, dif_pos hex]
      exact hy_eq hex.choose a i hex.choose_spec hi
    have hval_H' : ∀ i ∈ S, val i ∈ limPts^[m] H₀ ∧ z₀ < val i := by
      intro i hiS
      obtain ⟨a, _, hi⟩ := Finset.mem_biUnion.mp hiS
      rw [hval_coord a i hi]
      obtain ⟨t_a, ht_a, hFta⟩ := hy_img a
      have ht_a0 : t_a ∈ incSet H₀ m := ⟨ht_a.1, fun r => hH'_sub (ht_a.2 r)⟩
      rw [← hFta, hg_spec t_a ht_a0 a i hi]
      exact ht_a.2 i
    have hval_mono : ∀ i ∈ S, ∀ j ∈ S, i < j → val i < val j := by
      intro i hiS j hjS hij
      obtain ⟨a, _, hi⟩ := Finset.mem_biUnion.mp hiS
      obtain ⟨b, _, hj⟩ := Finset.mem_biUnion.mp hjS
      rw [hval_coord a i hi, hval_coord b j hj]
      exact hy_lt a b i j hi hj hij
    have hcard : (Finset.univ \ S).card ≤ m :=
      (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
    obtain ⟨t, ht0, ht_eq⟩ :=
      hU.extend_inc_from_subset hH₀U z₀ m m S val hcard hval_H' hval_mono
    have hFt : F t = y := by
      funext a
      obtain ⟨t_a, ht_a, hFta⟩ := hy_img a
      have ht_a0 : t_a ∈ incSet H₀ m := ⟨ht_a.1, fun r => hH'_sub (ht_a.2 r)⟩
      have ht_coord : t ∈ incSet (H_coord a) m := ⟨ht0.1, fun r => hH₀_coord a (ht0.2 r)⟩
      have hta_coord : t_a ∈ incSet (H_coord a) m := ⟨ht_a0.1, fun r => hH₀_coord a (ht_a0.2 r)⟩
      have hagree : ∀ i ∈ I a, t i = t_a i := fun i hi => by
        have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hi⟩
        rw [ht_eq i hiS, hval_coord a i hi, ← hFta, hg_spec t_a ht_a0 a i hi]
      rw [← hFta]
      exact (hI_spec a t ht_coord t_a hta_coord).mpr hagree
    have htX : t ∈ incSet H_X m := ⟨ht0.1, fun r => hH₀_X (ht0.2 r)⟩
    rw [← hFt]
    exact hHXsub htX
  exact Ultrafilter.coe_inj.mp (Ultrafilter.unique V hle)

end IsNormalMeasure

/-- **Corollary D1 (Automatic Top-Arity Genuineness under `[KUNEN-LU]`)**:
Let `m ≥ 2` (`N = m + 1 ≥ 3`), `J : ArityAPI κ lam (m + 1)`, `p : Dom κ × Dom κ ≃ Dom κ`, and
let `Jc` be the unique coded `AllArityAPI` extending `J` at arities `≤ m`.
Assume there is a normal ultrafilter `U` on `Dom κ` such that every top-arity `Jc`-type
`Jc.typeOf s` (`s : Fin (m + 1) → Dom lam`) is Rudin–Keisler below some finite power
`rowbottomUF U r` (the `[KUNEN-LU]` property for embeddings in `L[U]`).
Then `J` agrees with `Jc` at the top arity `m + 1` as well — hence `J` is genuine and extends
uniquely to an `AllArityAPI`. -/
theorem top_arity_genuine_of_kunen_rk
    {κ lam : Ordinal.{0}} {m : ℕ} (hm : 2 ≤ m)
    (J : ArityAPI κ lam (m + 1)) (p : Dom κ × Dom κ ≃ Dom κ)
    (U : Ultrafilter (Dom κ)) (hU : IsNormalMeasure κ U)
    (hRK : ∀ s : Fin (m + 1) → Dom lam,
      ∃ (r : ℕ) (F : (Fin r → Dom κ) → (Fin (m + 1) → Dom κ)),
        (J.codedAPI (by exact_mod_cast (show 2 ≤ m + 1 by omega))
          (J.arity_ge_three_satisfies_T7 (by exact_mod_cast (show 3 ≤ m + 1 by omega))) p).typeOf
            (by omega : 1 ≤ m + 1) le_top s = (IsNormalMeasure.rowbottomUF U r).map F) :
    let Jc := J.codedAPI (by exact_mod_cast (show 2 ≤ m + 1 by omega))
      (J.arity_ge_three_satisfies_T7 (by exact_mod_cast (show 3 ≤ m + 1 by omega))) p
    J.map (m + 1) (by omega) le_rfl = Jc.map (m + 1) (by omega) le_top := by
  intro Jc
  funext X
  ext s
  have htype_eq : J.typeOf (by omega : 1 ≤ m + 1) le_rfl s =
      Jc.typeOf (by omega : 1 ≤ m + 1) le_top s := by
    by_contra hdiff
    have hnotm : ¬ IsKGenerated m (Jc.typeOf (by omega : 1 ≤ m + 1) le_top s) :=
      (top_arity_diff_necessary hm J p s hdiff).1
    obtain ⟨r, F, hF⟩ := hRK s
    have h2gen : IsKGenerated 2 (Jc.typeOf (by omega : 1 ≤ m + 1) le_top s) := by
      rw [hF]
      exact hU.normal_pushforward_two_generated r (m + 1) F
    exact hnotm (isKGenerated_mono (by omega : 1 ≤ 2) hm h2gen)
  exact iff_of_eq (congrArg (fun V => X ∈ V) htype_eq)

end TheoremD

/-! ### Axiom Audit -/

#print axioms ArityAPI.arity_ge_three_satisfies_T7
#print axioms ArityAPI.arity_ge_three_eq_coded_below_top
#print axioms ArityAPI.all_arity_eq_of_binary_eq
#print axioms arity_two_violates_T7
#print axioms arity_two_no_arity_three_extension
#print axioms isKGenerated_iff_eq_marginalFilter
#print axioms top_arity_nonextendable_of_independent_nongenerated
#print axioms top_arity_diff_necessary
#print axioms IsNormalMeasure.normal_rowbottom
#print axioms IsNormalMeasure.normal_canon
#print axioms IsNormalMeasure.normal_pushforward_two_generated
#print axioms top_arity_genuine_of_kunen_rk

end LogicUnity.CrossRepo.FiniteArityReconstruction
