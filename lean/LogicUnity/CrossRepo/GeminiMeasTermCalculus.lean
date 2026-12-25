import LogicUnity.CrossRepo.RoadCrossRootMainMeasTermIter

/-!
# Unified Calculus for Finite Lists of Functions in Iterated Ultrapowers (Row 22)

Setting: `M : Measured Ω` with `[WellFoundedLT Ω]`, definable choice (`M.Choice`), and constants
(`M.Constants`), and its instantiation `inM hE H` / `KI hE H I` for a normal measure `V` on `κ`
at an ample level `L_δ[V]` (`NormalAt V (place c) (typeLT A)`).

No well-foundedness of the iterates `M.Iter I` (or `KI hE H I`) and no countable completeness
of `V` outside `L_δ[V]` are assumed.

## Main Results
1. **General setting**: finite function signatures `FinSig`, interpretations `Interp S M`,
   closed terms `Term S r`, signed patterns `Pattern S` with order, points (`seed` / `kpt`),
   and graphs of `F`, and syntactic term-presentations `TermPresented P r`.
2. **Term-generated patterns (positive theorem, any finite list `F`, any well-order `I`)**:
   - `termPresented_occurs_iff`: exact occurrence criterion (`I` has at least `r` elements and
     the canonical tuple in `M.Iter (FinU r)` is a copy).
   - `termPresented_has_least_copy` / `termPresented_least_copy_eq`: every occurring
     term-presented pattern has a unique pointwise least copy, obtained by applying `M.ext`
     along the initial `r`-embedding `σ₀ : Fin r → I` (using `Measured.shift` / `kmap_shift`).
   - `termPresented_least_compare_iff`: comparison of any two least-copy nodes is independent
     of the well-order `I` and equals a single `M.Al (max r₁ r₂)` statement on `F`.
   - `termHull_recovery`: every map on the term hull preserving seeds, order on seeds, and the
     graphs of `F` is uniquely `M.ext hσ` on the term hull.
3. **What the calculus sees of the measure (`TermDiag`)**:
   - `termDiag_determines_calculus`: two structures `(M₁, F₁)` and `(M₂, F₂)` with the same
     term-comparison diagram `TermLt` have the exact same occurring term-presented patterns
     and the exact same comparisons between least copies across all well-orders `I`.
   - `charFn_sees_measure`: conversely, for any definable `X ⊆ Ω` (and `a₀ < a₁`), the
     characteristic function `χ_X ∈ M.fn 1` gives a 3-node term-presented pattern whose
     occurrence along any nonempty well-order `I` is equivalent to `X ∈ M.D`.
4. **Sharp negative example (arbitrary patterns)**:
   - `swap_occurs` and `swap_no_least_copy`: for any `a₀ < a₁ < a₂ < a₃` in `Ω`, a single
     unary function `swapFn ∈ M.fn 1` and a purely positive 2-node pattern (`x₀ < x₁ ∧ f(x₀) = x₁`)
     have copies in `M.Iter I` for every linear order `I` (even empty), yet NO least copy.
5. **Direct instantiation to `L_δ[V]` (`KI hE H I`)**:
   - `knmIso` order-isomorphism `(inM hE H).Iter I ≃o KI hE H I` intertwining `seed`/`kpt`
     and `ext`/`kmap`, transferring all results directly to `KI hE H I` (`ki_termPresented_occurs_iff`,
     `ki_termPresented_has_least_copy`, `ki_termPresented_least_compare_iff`,
     `ki_termHull_recovery`, `ki_charFn_sees_measure`, `ki_unary_swap_no_least_copy`).
-/

namespace LogicUnity.CrossRepo.GeminiMeasTermCalculus

open Set Ordinal
open LogicUnity.CrossRepo.MainCoitPart

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Section 1: Universe-lifted `Fin`, basic `Measured` helpers, and seed range -/

/-- Universe-lifted `Fin r` so `M.ext` can map from `FinU.{v} r` into any `I : Type v`. -/
abbrev FinU (r : ℕ) : Type v := ULift.{v} (Fin r)

instance (r : ℕ) : LinearOrder (FinU.{v} r) :=
  LinearOrder.lift' ULift.down ULift.down_injective

section MeasuredHelpers
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

theorem ae_fin {I : Type v} [LinearOrder I] {n : ℕ} {T : Fin n → Set (I → Ω)}
    (h : ∀ i, M.ae (T i)) : M.ae {s | ∀ i, s ∈ T i} := by
  have hmem : (⋂ i : Fin n, T i) ∈ M.prod I :=
    (Filter.iInter_mem).mpr fun i => h i
  refine Filter.mem_of_superset hmem fun s hs i => ?_
  exact Set.mem_iInter.mp hs i

theorem ext_comp {I J K : Type v} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {σ : I → J} {τ : J → K} (hσ : StrictMono σ) (hτ : StrictMono τ) (p : M.Iter I) :
    M.ext hτ (M.ext hσ p) = M.ext (hτ.comp hσ) p := by
  rw [← M.el_nm p, M.ext_el, M.ext_el, M.ext_el]
  rfl

/-- A seed `M.seed j` lies in the range of `M.ext hσ` only if `j` is in the range of `σ`. -/
theorem ext_seed_range {I J : Type v} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) {x : M.Iter I} {j : J}
    (h : M.ext hσ x = M.seed j) : ∃ i, σ i = j ∧ x = M.seed i := by
  obtain ⟨i, e⟩ : ∃ i, σ i = j := by
    by_contra k
    push Not at k
    let t1 : J → J ×ₗ ULift.{v} Bool := fun y => toLex (y, ⟨false⟩)
    let t2 : J → J ×ₗ ULift.{v} Bool := fun y => toLex (y, ⟨decide (y = j)⟩)
    have h1 : StrictMono t1 := fun a b l => Prod.Lex.toLex_lt_toLex.mpr (.inl l)
    have h2 : StrictMono t2 := fun a b l => Prod.Lex.toLex_lt_toLex.mpr (.inl l)
    have ecomp : t1 ∘ σ = t2 ∘ σ := funext fun i => by
      simp [t1, t2, k i]
    have e : M.ext h1 (M.ext hσ x) = M.ext h2 (M.ext hσ x) := by
      rw [ext_comp, ext_comp]
      have h1' : M.ext (h1.comp hσ) x =
          M.el (fun s => M.nm x (s ∘ (t1 ∘ σ))) (M.names_map (h1.comp hσ) (M.nm_mem x)) := rfl
      have h2' : M.ext (h2.comp hσ) x =
          M.el (fun s => M.nm x (s ∘ (t2 ∘ σ))) (M.names_map (h2.comp hσ) (M.nm_mem x)) := rfl
      rw [h1', h2']
      exact M.el_congr (by rw [ecomp]) _ _
    rw [h, M.ext_seed, M.ext_seed] at e
    have hlt : t1 j < t2 j :=
      Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, show (⟨false⟩ : ULift.{v} Bool) < ⟨decide (j = j)⟩ by
        simp⟩)
    exact (M.seed_strict hlt).ne e
  subst e
  exact ⟨i, rfl, (M.ext_strict hσ).injective (h.trans (M.ext_seed hσ i).symm)⟩

theorem ext_isSeed_iff {I J : Type v} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) (x : M.Iter I) :
    (∃ j, M.ext hσ x = M.seed j) ↔ ∃ i, x = M.seed i := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, -, hi⟩ := ext_seed_range M hσ hj
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, M.ext_seed hσ i⟩

/-- Definable piecewise-constant / if-then-else function in `M.fn n`. -/
theorem ite_mem_fn (ch : M.Choice) {n : ℕ} {R : Set (Fin n → Ω)} [DecidablePred (· ∈ R)]
    (hR : R ∈ M.rel n)
    {f g : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) (hg : g ∈ M.fn n) :
    (fun s => if s ∈ R then f s else g s) ∈ M.fn n := by
  let proj : Fin n → (Fin (n + 1) → Ω) → Ω := fun i u => u i.castSucc
  have hproj : ∀ i, proj i ∈ M.fn (n + 1) := fun i => M.coord i.castSucc
  have hR' : {u : Fin (n + 1) → Ω | (fun i => proj i u) ∈ R} ∈ M.rel (n + 1) :=
    M.pull hR hproj
  have hf' : (fun u : Fin (n + 1) → Ω => f (fun i => proj i u)) ∈ M.fn (n + 1) :=
    M.comp hf hproj
  have hg' : (fun u : Fin (n + 1) → Ω => g (fun i => proj i u)) ∈ M.fn (n + 1) :=
    M.comp hg hproj
  let A : Set (Fin (n + 1) → Ω) :=
    {u | (fun i => proj i u) ∈ R} ∩ {u | u (Fin.last n) = f (fun i => proj i u)}
  let B : Set (Fin (n + 1) → Ω) :=
    {u | (fun i => proj i u) ∈ R}ᶜ ∩ {u | u (Fin.last n) = g (fun i => proj i u)}
  have hA : A ∈ M.rel (n + 1) := M.inter hR' (M.eq_mem (M.coord (Fin.last n)) hf')
  have hB : B ∈ M.rel (n + 1) := M.inter (M.compl hR') (M.eq_mem (M.coord (Fin.last n)) hg')
  have hAB : A ∪ B ∈ M.rel (n + 1) := by
    have : A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ := by
      ext u; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]; tauto
    rw [this]
    exact M.compl (M.inter (M.compl hA) (M.compl hB))
  obtain ⟨h, hh, eh⟩ := ch hAB
  have heq : h = fun s => if s ∈ R then f s else g s := by
    funext s
    have hsn_proj : (fun i : Fin n => proj i (sn s (if s ∈ R then f s else g s))) = s := by
      funext i; exact Fin.snoc_castSucc ..
    have hmem : sn s (if s ∈ R then f s else g s) ∈ A ∪ B := by
      by_cases hs : s ∈ R
      · left
        refine ⟨?_, ?_⟩
        · change (fun i => proj i _) ∈ R; rw [hsn_proj]; exact hs
        · change sn s (if s ∈ R then f s else g s) (Fin.last n) = f (fun i => proj i _)
          rw [hsn_proj]; simp only [sn, Fin.snoc_last, if_pos hs]
      · right
        refine ⟨?_, ?_⟩
        · change (fun i => proj i _) ∉ R; rw [hsn_proj]; exact hs
        · change sn s (if s ∈ R then f s else g s) (Fin.last n) = g (fun i => proj i _)
          rw [hsn_proj]; simp only [sn, Fin.snoc_last, if_neg hs]
    have hres := eh s (if s ∈ R then f s else g s) hmem
    have hsn_proj' : (fun i : Fin n => proj i (sn s (h s))) = s := by
      funext i; exact Fin.snoc_castSucc ..
    rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change (fun i => proj i _) ∈ R at h1
      change sn s (h s) (Fin.last n) = f (fun i => proj i _) at h2
      rw [hsn_proj'] at h1 h2
      simp only [sn, Fin.snoc_last] at h2
      rw [if_pos h1, h2]
    · change (fun i => proj i _) ∉ R at h1
      change sn s (h s) (Fin.last n) = g (fun i => proj i _) at h2
      rw [hsn_proj'] at h1 h2
      simp only [sn, Fin.snoc_last] at h2
      rw [if_neg h1, h2]
  exact heq ▸ hh

end MeasuredHelpers

/-! ### Section 2: Finite Function Signatures, Terms, Patterns, and Positive Calculus Theorems -/

/-- A finite list of function symbols with their arities. -/
structure FinSig where
  k : ℕ
  arity : Fin k → ℕ

/-- An interpretation of a finite signature by functions of a measured structure `M`. -/
structure Interp (S : FinSig) {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) where
  fn : ∀ r : Fin S.k, (Fin (S.arity r) → Ω) → Ω
  mem : ∀ r : Fin S.k, fn r ∈ M.fn (S.arity r)

/-- Closed terms in `r` variables over a finite function signature `S`. -/
inductive Term (S : FinSig) (r : ℕ) : Type
  | var : Fin r → Term S r
  | app (sym : Fin S.k) (args : Fin (S.arity sym) → Term S r) : Term S r

/-- Evaluation of a term on `Ω`. -/
def evalΩ {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r : ℕ} : Term S r → (Fin r → Ω) → Ω
  | .var i, s => s i
  | .app sym args, s => F.fn sym fun j => evalΩ F (args j) s

theorem evalΩ_mem {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r : ℕ} : ∀ t : Term S r, evalΩ F t ∈ M.fn r
  | .var i => M.coord i
  | .app sym args => M.comp (n := r) (m := S.arity sym) (F.mem sym) fun j => evalΩ_mem F (args j)

/-- Action of a function symbol of `F` on `M.Iter I`. -/
noncomputable def applyFn {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I]
    (sym : Fin S.k) (args : Fin (S.arity sym) → M.Iter I) : M.Iter I :=
  M.el (fun s => F.fn sym fun i => M.nm (args i) s)
    (M.comp_names (F.mem sym) (fun i => M.nm (args i)) (fun i => M.nm_mem (args i)))

theorem applyFn_el {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] (sym : Fin S.k)
    (f : Fin (S.arity sym) → (I → Ω) → Ω) (hf : ∀ i, f i ∈ M.names I) :
    applyFn F sym (fun i => M.el (f i) (hf i)) =
      M.el (fun s => F.fn sym fun i => f i s) (M.comp_names (F.mem sym) f hf) := by
  refine M.el_eq.mpr ?_
  refine AE.mono (ae_fin M fun i => M.nm_el (hf i)) fun s hs => ?_
  dsimp only [Set.mem_setOf_eq] at hs ⊢
  congr 1
  funext i
  exact hs i

theorem ext_applyFn {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I J : Type v} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) (sym : Fin S.k)
    (args : Fin (S.arity sym) → M.Iter I) :
    M.ext hσ (applyFn F sym args) = applyFn F sym (fun i => M.ext hσ (args i)) := by
  rw [applyFn, M.ext_el]
  have h : ∀ i, M.ext hσ (args i) =
      M.el (fun s => M.nm (args i) (s ∘ σ)) (M.names_map hσ (M.nm_mem (args i))) :=
    fun _ => rfl
  conv_rhs => simp only [h]
  rw [applyFn_el]

/-- Evaluation of a term in `M.Iter I`. -/
noncomputable def evalIter {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {r : ℕ} :
    Term S r → (Fin r → M.Iter I) → M.Iter I
  | .var i, v => v i
  | .app sym args, v => applyFn F sym fun j => evalIter F (args j) v

theorem ext_evalIter {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I J : Type v} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) {r : ℕ} :
    ∀ (t : Term S r) (v : Fin r → M.Iter I),
      M.ext hσ (evalIter F t v) = evalIter F t (fun j => M.ext hσ (v j))
  | .var _, _ => rfl
  | .app sym args, v => by
      simp only [evalIter, ext_applyFn]
      congr 1; funext j; exact ext_evalIter F hσ (args j) v

theorem evalIter_seed {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {r : ℕ} (a : Fin r → I) :
    ∀ t : Term S r,
      evalIter F t (fun j => M.seed (a j)) =
        M.el (fun s => evalΩ F t (s ∘ a)) ⟨r, evalΩ F t, a, evalΩ_mem F t, rfl⟩
  | .var i => rfl
  | .app sym args => by
      simp only [evalIter]
      have h : ∀ j, evalIter F (args j) (fun i => M.seed (a i)) =
          M.el (fun s => evalΩ F (args j) (s ∘ a)) ⟨r, evalΩ F (args j), a, evalΩ_mem F (args j), rfl⟩ :=
        fun j => evalIter_seed F a (args j)
      simp only [h]
      rw [applyFn_el]
      exact M.el_congr rfl _ _

/-- A signed finite pattern with order, points (`seed`), and graphs of the functions in `S`. -/
structure Pattern (S : FinSig) where
  size : ℕ
  ltPos : List (Fin size × Fin size)
  ltNeg : List (Fin size × Fin size)
  ptPos : List (Fin size)
  ptNeg : List (Fin size)
  grPos : List (Σ sym : Fin S.k, (Fin (S.arity sym) → Fin size) × Fin size)
  grNeg : List (Σ sym : Fin S.k, (Fin (S.arity sym) → Fin size) × Fin size)

/-- A copy of a signed pattern `P` in `M.Iter I`. -/
def Copy {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] (P : Pattern S)
    (c : Fin P.size → M.Iter I) : Prop :=
  (∀ p ∈ P.ltPos, c p.1 < c p.2) ∧
  (∀ p ∈ P.ltNeg, ¬ c p.1 < c p.2) ∧
  (∀ v ∈ P.ptPos, ∃ i : I, c v = M.seed i) ∧
  (∀ v ∈ P.ptNeg, ¬ ∃ i : I, c v = M.seed i) ∧
  (∀ g ∈ P.grPos, applyFn F g.1 (c ∘ g.2.1) = c g.2.2) ∧
  (∀ g ∈ P.grNeg, applyFn F g.1 (c ∘ g.2.1) ≠ c g.2.2)

/-- `M.ext hσ` both preserves and reflects copies of every signed pattern `P`. -/
theorem copy_ext_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I J : Type v} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) (P : Pattern S) (c : Fin P.size → M.Iter I) :
    Copy F P (M.ext hσ ∘ c) ↔ Copy F P c := by
  have hlt : ∀ x y : M.Iter I, M.ext hσ x < M.ext hσ y ↔ x < y :=
    fun _ _ => (M.ext_strict hσ).lt_iff_lt
  have heq : ∀ x y : M.Iter I, M.ext hσ x = M.ext hσ y ↔ x = y :=
    fun _ _ => (M.ext_strict hσ).injective.eq_iff
  have hgr : ∀ (sym : Fin S.k) (args : Fin (S.arity sym) → Fin P.size) (out : Fin P.size),
      applyFn F sym ((M.ext hσ ∘ c) ∘ args) = M.ext hσ (c out) ↔
        applyFn F sym (c ∘ args) = c out := fun sym args out => by
    have : applyFn F sym ((M.ext hσ ∘ c) ∘ args) = M.ext hσ (applyFn F sym (c ∘ args)) :=
      (ext_applyFn F hσ sym (c ∘ args)).symm
    rw [this, heq]
  simp only [Copy, Function.comp_apply, hlt, ext_isSeed_iff M hσ, hgr, ne_eq]

def Occurs {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) (I : Type v) [LinearOrder I] (P : Pattern S) : Prop :=
  ∃ c : Fin P.size → M.Iter I, Copy F P c

def IsLeastCopy {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] (P : Pattern S)
    (c₀ : Fin P.size → M.Iter I) : Prop :=
  Copy F P c₀ ∧ ∀ c : Fin P.size → M.Iter I, Copy F P c → ∀ v, c₀ v ≤ c v

theorem IsLeastCopy.unique {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {P : Pattern S}
    {c₁ c₂ : Fin P.size → M.Iter I} (h₁ : IsLeastCopy F P c₁) (h₂ : IsLeastCopy F P c₂) :
    c₁ = c₂ :=
  funext fun v => le_antisymm (h₁.2 c₂ h₂.1 v) (h₂.2 c₁ h₁.1 v)

/-- Syntactic witness that node `v` is forced by `P.grPos` to equal `t` on the point nodes `pts`. -/
inductive SynthFrom {S : FinSig} (P : Pattern S) {r : ℕ} (pts : Fin r → Fin P.size) :
    Fin P.size → Term S r → Prop
  | base (j : Fin r) : SynthFrom P pts (pts j) (.var j)
  | step (sym : Fin S.k) (args : Fin (S.arity sym) → Fin P.size) (out : Fin P.size)
      (ts : Fin (S.arity sym) → Term S r)
      (hmem : (⟨sym, args, out⟩ : Σ sym : Fin S.k, (Fin (S.arity sym) → Fin P.size) × Fin P.size) ∈ P.grPos)
      (hargs : ∀ i, SynthFrom P pts (args i) (ts i)) :
      SynthFrom P pts out (.app sym ts)

theorem SynthFrom.eval {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {P : Pattern S} {r : ℕ}
    {pts : Fin r → Fin P.size} {c : Fin P.size → M.Iter I} (hc : Copy F P c)
    {v : Fin P.size} {t : Term S r} (hs : SynthFrom P pts v t) :
    c v = evalIter F t (c ∘ pts) := by
  induction hs with
  | base j => rfl
  | step sym args out ts hmem _ ih =>
      rw [← hc.2.2.2.2.1 ⟨sym, args, out⟩ hmem]
      simp only [evalIter]
      congr 1; funext i; exact ih i

/-- A syntactic certificate that every node of `P` is generated by closed terms in `F` from `r` ordered point nodes. -/
structure TermPresented {S : FinSig} (P : Pattern S) (r : ℕ) where
  pts : Fin r → Fin P.size
  pts_mem : ∀ j, pts j ∈ P.ptPos
  pts_lt : ∀ {j₁ j₂ : Fin r}, j₁ < j₂ → (pts j₁, pts j₂) ∈ P.ltPos
  terms : Fin P.size → Term S r
  synth : ∀ v, SynthFrom P pts v (terms v)

/-- Canonical tuple in `M.Iter (FinU.{v} r)` associated to a term-presented pattern. -/
noncomputable def canonTuple {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {P : Pattern S} {r : ℕ} (tp : TermPresented P r) :
    Fin P.size → M.Iter (FinU.{v} r) :=
  fun v => evalIter F (tp.terms v) (fun j => M.seed ⟨j⟩)

/-- Every copy of a term-presented pattern in `M.Iter I` is `M.ext hτ ∘ canonTuple` for a strictly increasing `τ`. -/
theorem copy_eq_ext_canon {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) {c : Fin P.size → M.Iter I} (hc : Copy F P c) :
    ∃ (τ : FinU.{v} r → I) (hτ : StrictMono τ), c = M.ext hτ ∘ canonTuple F tp := by
  have hex : ∀ j : Fin r, ∃ i : I, c (tp.pts j) = M.seed i :=
    fun j => hc.2.2.1 (tp.pts j) (tp.pts_mem j)
  choose τ₀ hτ₀ using hex
  let τ : FinU.{v} r → I := fun j => τ₀ j.down
  have hτ : StrictMono τ := by
    intro a b hab
    have hlt : c (tp.pts a.down) < c (tp.pts b.down) := hc.1 _ (tp.pts_lt hab)
    rw [hτ₀ a.down, hτ₀ b.down] at hlt
    exact M.seed_strict.lt_iff_lt.mp hlt
  refine ⟨τ, hτ, funext fun v => ?_⟩
  have hev := (tp.synth v).eval F hc
  rw [hev]
  change evalIter F (tp.terms v) (c ∘ tp.pts) = M.ext hτ (evalIter F (tp.terms v) (fun j => M.seed ⟨j⟩))
  rw [ext_evalIter F hτ]
  congr 1; funext j
  change c (tp.pts j) = M.ext hτ (M.seed ⟨j⟩)
  rw [M.ext_seed, hτ₀ j]

/-- Every well-order with a strictly increasing embedding of `Fin r` has a pointwise least one. -/
theorem exists_initial_emb {I : Type v} [LinearOrder I] [WellFoundedLT I] :
    ∀ r : ℕ, (∃ τ : Fin r → I, StrictMono τ) →
      ∃ σ₀ : Fin r → I, StrictMono σ₀ ∧ ∀ τ : Fin r → I, StrictMono τ → ∀ j : Fin r, σ₀ j ≤ τ j
  | 0, _ => ⟨Fin.elim0, fun a => a.elim0, fun _ _ j => j.elim0⟩
  | r + 1, ⟨τ₀, hτ₀⟩ => by
      obtain ⟨σ', hσ', hmin'⟩ :=
        exists_initial_emb r ⟨τ₀ ∘ Fin.castSucc, hτ₀.comp Fin.strictMono_castSucc⟩
      let U : Set I := {x : I | ∀ j : Fin r, σ' j < x}
      have hU : U.Nonempty := ⟨τ₀ (Fin.last r), fun j =>
        (hmin' (τ₀ ∘ Fin.castSucc) (hτ₀.comp Fin.strictMono_castSucc) j).trans_lt
          (hτ₀ (Fin.castSucc_lt_last j))⟩
      let x₀ : I := WellFounded.min wellFounded_lt U hU
      have hx₀_mem : x₀ ∈ U := WellFounded.min_mem wellFounded_lt U hU
      let σ₀ : Fin (r + 1) → I := Fin.snoc σ' x₀
      have hσ₀ : StrictMono σ₀ := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun b => ?_) b
        · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun a _ => ?_) a
          simp only [σ₀, Fin.snoc_castSucc, Fin.snoc_last]
          exact hx₀_mem a
        · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun a h => ?_) a
          simp only [σ₀, Fin.snoc_castSucc]
          exact hσ' h
      refine ⟨σ₀, hσ₀, fun τ hτ j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [σ₀, Fin.snoc_last]
        have hmem : τ (Fin.last r) ∈ U := fun k =>
          (hmin' (τ ∘ Fin.castSucc) (hτ.comp Fin.strictMono_castSucc) k).trans_lt
            (hτ (Fin.castSucc_lt_last k))
        exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt U hmem)
      · simp only [σ₀, Fin.snoc_castSucc]
        exact hmin' (τ ∘ Fin.castSucc) (hτ.comp Fin.strictMono_castSucc) j

/-- **Theorem 1(a) (Exact Occurrence)**: A term-presented pattern with `r` point nodes occurs in
`M.Iter I` if and only if `I` has at least `r` elements and the canonical tuple in `M.Iter (FinU r)`
is a copy of `P`. -/
theorem termPresented_occurs_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) :
    Occurs F I P ↔ (∃ σ : Fin r → I, StrictMono σ) ∧ Copy F P (canonTuple.{u, v} F tp) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨τ, hτ, rfl⟩ := copy_eq_ext_canon F tp hc
    exact ⟨⟨fun j => τ ⟨j⟩, fun _ _ h => hτ h⟩, (copy_ext_iff F hτ P _).mp hc⟩
  · rintro ⟨⟨σ, hσ⟩, hcan⟩
    let σ' : FinU.{v} r → I := fun j => σ j.down
    have hσ' : StrictMono σ' := fun _ _ h => hσ h
    exact ⟨M.ext hσ' ∘ canonTuple F tp, (copy_ext_iff F hσ' P _).mpr hcan⟩

/-- **Theorem 1(b) (Unique Least Copy)**: Along any well-order `I`, without assuming well-foundedness
of `M.Iter I`, every occurring term-presented pattern has a unique pointwise least copy, given by
applying `M.ext` along the initial `r`-embedding `σ₀ : Fin r → I`. -/
theorem termPresented_has_least_copy {S : FinSig} {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {M : Measured Ω} (ch : M.Choice) (hc : M.Constants) (F : Interp S M)
    {I : Type v} [LinearOrder I] [WellFoundedLT I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) (hocc : Occurs F I P) :
    ∃ c₀ : Fin P.size → M.Iter I, IsLeastCopy F P c₀ := by
  obtain ⟨hex, hcan⟩ := (termPresented_occurs_iff F tp).mp hocc
  obtain ⟨σ₀, hσ₀, hmin⟩ := exists_initial_emb r hex
  let σ₀' : FinU.{v} r → I := fun j => σ₀ j.down
  have hσ₀' : StrictMono σ₀' := fun _ _ h => hσ₀ h
  refine ⟨M.ext hσ₀' ∘ canonTuple F tp, (copy_ext_iff F hσ₀' P _).mpr hcan, fun c hcop v => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := copy_eq_ext_canon F tp hcop
  have hle : ∀ j : FinU.{v} r, σ₀' j ≤ τ j := fun j =>
    hmin (fun i => τ ⟨i⟩) (fun _ _ h => hτ h) j.down
  exact Measured.shift ch hc hσ₀' hτ hle (canonTuple F tp v)

/-- **Theorem 1(c) (World-Independent Term Comparison)**: For any two occurring term-presented
patterns `P₁, P₂` (with `r₁, r₂` points) and their least copies `c₁, c₂` in `M.Iter I` (for any
well-order `I`), comparing any two nodes `c₁ u < c₂ v` is completely independent of `I` and equals
a single `M.Al (max r₁ r₂)` ultrafilter statement on `F`. -/
theorem termPresented_least_compare_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {M : Measured Ω} (ch : M.Choice) (hc : M.Constants) (F : Interp S M)
    {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {P₁ P₂ : Pattern S} {r₁ r₂ : ℕ}
    (tp₁ : TermPresented P₁ r₁) (tp₂ : TermPresented P₂ r₂)
    {c₁ : Fin P₁.size → M.Iter I} {c₂ : Fin P₂.size → M.Iter I}
    (hl₁ : IsLeastCopy F P₁ c₁) (hl₂ : IsLeastCopy F P₂ c₂)
    (u : Fin P₁.size) (v : Fin P₂.size) :
    c₁ u < c₂ v ↔
      M.Al (max r₁ r₂) {s : Fin (max r₁ r₂) → Ω |
        evalΩ F (tp₁.terms u) (s ∘ Fin.castLE (le_max_left r₁ r₂)) <
        evalΩ F (tp₂.terms v) (s ∘ Fin.castLE (le_max_right r₁ r₂))} := by
  have hex₁ : ∃ τ : Fin r₁ → I, StrictMono τ := ((termPresented_occurs_iff F tp₁).mp ⟨c₁, hl₁.1⟩).1
  have hex₂ : ∃ τ : Fin r₂ → I, StrictMono τ := ((termPresented_occurs_iff F tp₂).mp ⟨c₂, hl₂.1⟩).1
  have hexM : ∃ τ : Fin (max r₁ r₂) → I, StrictMono τ := by
    rcases le_total r₁ r₂ with h | h
    · rw [max_eq_right h]; exact hex₂
    · rw [max_eq_left h]; exact hex₁
  obtain ⟨σM, hσM, hminM⟩ := exists_initial_emb (max r₁ r₂) hexM
  let σ₁ : Fin r₁ → I := σM ∘ Fin.castLE (le_max_left r₁ r₂)
  let σ₂ : Fin r₂ → I := σM ∘ Fin.castLE (le_max_right r₁ r₂)
  have hσ₁ : StrictMono σ₁ := hσM.comp (fun _ _ h => h)
  have hσ₂ : StrictMono σ₂ := hσM.comp (fun _ _ h => h)
  -- Initial embedding of Fin r₁ is the prefix of the initial embedding of Fin (max r₁ r₂)
  have hmin₁ : ∀ τ : Fin r₁ → I, StrictMono τ → ∀ j : Fin r₁, σ₁ j ≤ τ j := by
    obtain ⟨ρ₁, hρ₁, hρ₁_min⟩ := exists_initial_emb r₁ hex₁
    have heq : σ₁ = ρ₁ := by
      have h1 : ∀ j : Fin r₁, ρ₁ j ≤ σ₁ j := fun j => hρ₁_min σ₁ hσ₁ j
      -- Show σ₁ j ≤ ρ₁ j by strong induction on j.1
      have h2 : ∀ n (hn : n < r₁), σ₁ ⟨n, hn⟩ ≤ ρ₁ ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn
          by_contra hlt
          push Not at hlt
          -- ρ₁ ⟨n, hn⟩ < σ₁ ⟨n, hn⟩ = σM ⟨n, _⟩, contradicting minimality of σM
          -- Build τ : Fin (max r₁ r₂) → I agreeing with ρ₁ on ≤ n and σM on > n
          let τ : Fin (max r₁ r₂) → I := fun k =>
            if hk : k.1 ≤ n then ρ₁ ⟨k.1, Nat.lt_of_le_of_lt hk hn⟩ else σM k
          have hτ : StrictMono τ := by
            intro a b hab
            by_cases ha : a.1 ≤ n <;> by_cases hb : b.1 ≤ n
            · simp only [τ, dif_pos ha, dif_pos hb]; exact hρ₁ (Fin.lt_def.mpr hab)
            · simp only [τ, dif_pos ha, dif_neg hb]
              have hle : ρ₁ ⟨a.1, Nat.lt_of_le_of_lt ha hn⟩ ≤ ρ₁ ⟨n, hn⟩ :=
                hρ₁.monotone (Fin.le_def.mpr ha)
              exact (hle.trans_lt hlt).trans (hσM (Fin.lt_def.mpr (by simp; omega)))
            · exfalso; have := Fin.lt_def.mp hab; omega
            · simp only [τ, dif_neg ha, dif_neg hb]; exact hσM hab
          have := hminM τ hτ ⟨n, Nat.lt_of_lt_of_le hn (le_max_left r₁ r₂)⟩
          simp only [τ, dif_pos (le_refl n)] at this
          exact (not_lt.mpr this) hlt
      exact funext fun j => le_antisymm (h2 j.1 j.2) (h1 j)
    rw [heq]; exact hρ₁_min
  have hmin₂ : ∀ τ : Fin r₂ → I, StrictMono τ → ∀ j : Fin r₂, σ₂ j ≤ τ j := by
    obtain ⟨ρ₂, hρ₂, hρ₂_min⟩ := exists_initial_emb r₂ hex₂
    have heq : σ₂ = ρ₂ := by
      have h1 : ∀ j : Fin r₂, ρ₂ j ≤ σ₂ j := fun j => hρ₂_min σ₂ hσ₂ j
      have h2 : ∀ n (hn : n < r₂), σ₂ ⟨n, hn⟩ ≤ ρ₂ ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn
          by_contra hlt
          push Not at hlt
          let τ : Fin (max r₁ r₂) → I := fun k =>
            if hk : k.1 ≤ n then ρ₂ ⟨k.1, Nat.lt_of_le_of_lt hk hn⟩ else σM k
          have hτ : StrictMono τ := by
            intro a b hab
            by_cases ha : a.1 ≤ n <;> by_cases hb : b.1 ≤ n
            · simp only [τ, dif_pos ha, dif_pos hb]; exact hρ₂ (Fin.lt_def.mpr hab)
            · simp only [τ, dif_pos ha, dif_neg hb]
              have hle : ρ₂ ⟨a.1, Nat.lt_of_le_of_lt ha hn⟩ ≤ ρ₂ ⟨n, hn⟩ :=
                hρ₂.monotone (Fin.le_def.mpr ha)
              exact (hle.trans_lt hlt).trans (hσM (Fin.lt_def.mpr (by simp; omega)))
            · exfalso; have := Fin.lt_def.mp hab; omega
            · simp only [τ, dif_neg ha, dif_neg hb]; exact hσM hab
          have := hminM τ hτ ⟨n, Nat.lt_of_lt_of_le hn (le_max_right r₁ r₂)⟩
          simp only [τ, dif_pos (le_refl n)] at this
          exact (not_lt.mpr this) hlt
      exact funext fun j => le_antisymm (h2 j.1 j.2) (h1 j)
    rw [heq]; exact hρ₂_min
  -- Identify c₁ and c₂ with M.ext along σ₁ and σ₂
  let σ₁' : FinU.{v} r₁ → I := fun j => σ₁ j.down
  let σ₂' : FinU.{v} r₂ → I := fun j => σ₂ j.down
  have hσ₁' : StrictMono σ₁' := fun _ _ h => hσ₁ h
  have hσ₂' : StrictMono σ₂' := fun _ _ h => hσ₂ h
  have hc₁_eq : c₁ = M.ext hσ₁' ∘ canonTuple F tp₁ := by
    refine IsLeastCopy.unique F hl₁ ⟨(copy_ext_iff F hσ₁' P₁ _).mpr ((termPresented_occurs_iff F tp₁).mp ⟨c₁, hl₁.1⟩).2, fun c hcop w => ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := copy_eq_ext_canon F tp₁ hcop
    exact Measured.shift ch hc hσ₁' hτ (fun j => hmin₁ (fun i => τ ⟨i⟩) (fun _ _ h => hτ h) j.down) _
  have hc₂_eq : c₂ = M.ext hσ₂' ∘ canonTuple F tp₂ := by
    refine IsLeastCopy.unique F hl₂ ⟨(copy_ext_iff F hσ₂' P₂ _).mpr ((termPresented_occurs_iff F tp₂).mp ⟨c₂, hl₂.1⟩).2, fun c hcop w => ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := copy_eq_ext_canon F tp₂ hcop
    exact Measured.shift ch hc hσ₂' hτ (fun j => hmin₂ (fun i => τ ⟨i⟩) (fun _ _ h => hτ h) j.down) _
  rw [hc₁_eq, hc₂_eq]
  simp only [Function.comp_apply, canonTuple, ext_evalIter, M.ext_seed]
  rw [evalIter_seed F σ₁, evalIter_seed F σ₂, M.el_lt]
  have hfn₁ : (fun s : Fin (max r₁ r₂) → Ω => evalΩ F (tp₁.terms u) (s ∘ Fin.castLE (le_max_left r₁ r₂))) ∈ M.fn (max r₁ r₂) :=
    M.comp (evalΩ_mem F (tp₁.terms u)) fun j => M.coord (Fin.castLE (le_max_left r₁ r₂) j)
  have hfn₂ : (fun s : Fin (max r₁ r₂) → Ω => evalΩ F (tp₂.terms v) (s ∘ Fin.castLE (le_max_right r₁ r₂))) ∈ M.fn (max r₁ r₂) :=
    M.comp (evalΩ_mem F (tp₂.terms v)) fun j => M.coord (Fin.castLE (le_max_right r₁ r₂) j)
  exact Measured.ae_al (M.lt hfn₁ hfn₂) hσM

/-- Elements of `M.Iter I` named by closed terms in `F` applied to seeds. -/
def TermHull {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) (I : Type v) [LinearOrder I] : Set (M.Iter I) :=
  {x | ∃ (r : ℕ) (a : Fin r → I) (t : Term S r), x = evalIter F t (fun j => M.seed (a j))}

theorem seed_mem_termHull {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] (i : I) :
    M.seed i ∈ TermHull F I :=
  ⟨1, fun _ => i, .var 0, rfl⟩

theorem evalIter_mem_termHull {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {r : ℕ} (a : Fin r → I) (t : Term S r) :
    evalIter F t (fun j => M.seed (a j)) ∈ TermHull F I :=
  ⟨r, a, t, rfl⟩

/-- **Theorem 1(d) (Recovery on Term-Named Elements)**: Any map `φ : M.Iter I → M.Iter J` sending
seeds to seeds strictly monotonically and preserving the graphs of `F` on `TermHull F I` agrees
on all of `TermHull F I` with `M.ext hσ` for a unique strictly increasing `σ : I → J`. -/
theorem termHull_recovery {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I J : Type v} [LinearOrder I] [LinearOrder J]
    (φ : M.Iter I → M.Iter J)
    (hpt : ∀ i : I, ∃ j : J, φ (M.seed i) = M.seed j)
    (hmono : ∀ {i₁ i₂ : I}, i₁ < i₂ → φ (M.seed i₁) < φ (M.seed i₂))
    (hgr : ∀ (sym : Fin S.k) (args : Fin (S.arity sym) → M.Iter I),
      (∀ k, args k ∈ TermHull F I) → φ (applyFn F sym args) = applyFn F sym (φ ∘ args)) :
    ∃! (σ : I → J), ∃ hσ : StrictMono σ, ∀ x ∈ TermHull F I, φ x = M.ext hσ x := by
  choose σ hσ_eq using hpt
  have hσ : StrictMono σ := fun a b hab => by
    have hlt := hmono hab
    rw [hσ_eq a, hσ_eq b] at hlt
    exact M.seed_strict.lt_iff_lt.mp hlt
  have hrec : ∀ {r : ℕ} (a : Fin r → I) (t : Term S r),
      φ (evalIter F t (fun j => M.seed (a j))) = M.ext hσ (evalIter F t (fun j => M.seed (a j))) := by
    intro r a t
    induction t with
    | var j =>
        simp only [evalIter, M.ext_seed]
        exact hσ_eq (a j)
    | app sym args ih =>
        simp only [evalIter]
        rw [hgr sym (fun k => evalIter F (args k) (fun j => M.seed (a j)))
          (fun k => evalIter_mem_termHull F a (args k))]
        rw [ext_applyFn F hσ]
        congr 1; funext k; exact ih k
  refine ⟨σ, ⟨hσ, ?_⟩, ?_⟩
  · rintro x ⟨r, a, t, rfl⟩
    exact hrec a t
  · rintro σ' ⟨hσ', hφ⟩
    funext i
    have h1 := hφ (M.seed i) (seed_mem_termHull F i)
    rw [hσ_eq i, M.ext_seed] at h1
    exact M.seed_strict.injective h1.symm

/-! ### Section 3: What the Calculus Sees of the Measure (`TermLt` / `TermDiag`) -/

/-- The term-comparison diagram of `(M, F)`: ultrafilter truth of `t₁ < t₂` on `r` increasing coordinates. -/
def TermLt {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r : ℕ} (t₁ t₂ : Term S r) : Prop :=
  M.Al r {s : Fin r → Ω | evalΩ F t₁ s < evalΩ F t₂ s}

theorem evalIter_canon_lt_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r : ℕ} (t₁ t₂ : Term S r) :
    evalIter F t₁ (fun j => M.seed (⟨j⟩ : FinU.{v} r)) <
      evalIter F t₂ (fun j => M.seed (⟨j⟩ : FinU.{v} r)) ↔ TermLt F t₁ t₂ := by
  rw [evalIter_seed F (fun j : Fin r => (⟨j⟩ : FinU.{v} r)),
      evalIter_seed F (fun j : Fin r => (⟨j⟩ : FinU.{v} r)), M.el_lt]
  have hmono : StrictMono (fun j : Fin r => (⟨j⟩ : FinU.{v} r)) := fun _ _ h => h
  exact Measured.ae_al (M.lt (evalΩ_mem F t₁) (evalΩ_mem F t₂)) hmono

theorem evalIter_canon_eq_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r : ℕ} (t₁ t₂ : Term S r) :
    evalIter F t₁ (fun j => M.seed (⟨j⟩ : FinU.{v} r)) =
      evalIter F t₂ (fun j => M.seed (⟨j⟩ : FinU.{v} r)) ↔
      ¬ TermLt F t₁ t₂ ∧ ¬ TermLt F t₂ t₁ := by
  rw [← evalIter_canon_lt_iff.{u, v} F t₁ t₂, ← evalIter_canon_lt_iff.{u, v} F t₂ t₁]
  exact ⟨fun h => ⟨h ▸ lt_irrefl _, h ▸ lt_irrefl _⟩, fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩

theorem evalIter_canon_isSeed_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r : ℕ} (t : Term S r) :
    (∃ j : FinU.{v} r, evalIter F t (fun i => M.seed (⟨i⟩ : FinU.{v} r)) = M.seed j) ↔
      ∃ j : Fin r, ¬ TermLt F t (.var j) ∧ ¬ TermLt F (.var j) t := by
  constructor
  · rintro ⟨⟨j⟩, hj⟩
    exact ⟨j, (evalIter_canon_eq_iff.{u, v} F t (.var j)).mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨j⟩, (evalIter_canon_eq_iff.{u, v} F t (.var j)).mpr hj⟩

/-- **Theorem 2(a) (Exact Determination by `TermLt`)**: If two structures `(M₁, F₁)` and `(M₂, F₂)`
over the same finite signature `S` agree on `TermLt`, then for every term-presented pattern `P` and
every linear order `I`, `Occurs F₁ I P ↔ Occurs F₂ I P`; and for every well-order `I` and any two
occurring term-presented patterns, their unique least copies satisfy the exact same comparisons. -/
theorem termDiag_determines_occurs {S : FinSig}
    {Ω₁ : Type u} [LinearOrder Ω₁] {M₁ : Measured Ω₁} (F₁ : Interp S M₁)
    {Ω₂ : Type w} [LinearOrder Ω₂] {M₂ : Measured Ω₂} (F₂ : Interp S M₂)
    (hdiag : ∀ {r : ℕ} (t₁ t₂ : Term S r), TermLt F₁ t₁ t₂ ↔ TermLt F₂ t₁ t₂)
    {I : Type v} [LinearOrder I] {P : Pattern S} {r : ℕ} (tp : TermPresented P r) :
    Occurs F₁ I P ↔ Occurs F₂ I P := by
  rw [termPresented_occurs_iff F₁ tp, termPresented_occurs_iff F₂ tp]
  refine and_congr_right fun _ => ?_
  have hlt : ∀ u v : Fin P.size,
      canonTuple.{u, v} F₁ tp u < canonTuple.{u, v} F₁ tp v ↔
      canonTuple.{w, v} F₂ tp u < canonTuple.{w, v} F₂ tp v := fun u v => by
    simp only [canonTuple, evalIter_canon_lt_iff, hdiag]
  have hpt : ∀ v : Fin P.size,
      (∃ j : FinU.{v} r, canonTuple.{u, v} F₁ tp v = M₁.seed j) ↔
      (∃ j : FinU.{v} r, canonTuple.{w, v} F₂ tp v = M₂.seed j) := fun v => by
    simp only [canonTuple, evalIter_canon_isSeed_iff, hdiag]
  have hgr : ∀ (sym : Fin S.k) (args : Fin (S.arity sym) → Fin P.size) (out : Fin P.size),
      applyFn F₁ sym (canonTuple.{u, v} F₁ tp ∘ args) = canonTuple.{u, v} F₁ tp out ↔
      applyFn F₂ sym (canonTuple.{w, v} F₂ tp ∘ args) = canonTuple.{w, v} F₂ tp out := fun sym args out => by
    change evalIter F₁ (.app sym (fun i => tp.terms (args i))) (fun j => M₁.seed (⟨j⟩ : FinU.{v} r)) =
        evalIter F₁ (tp.terms out) (fun j => M₁.seed (⟨j⟩ : FinU.{v} r)) ↔
      evalIter F₂ (.app sym (fun i => tp.terms (args i))) (fun j => M₂.seed (⟨j⟩ : FinU.{v} r)) =
        evalIter F₂ (tp.terms out) (fun j => M₂.seed (⟨j⟩ : FinU.{v} r))
    simp only [evalIter_canon_eq_iff, hdiag]
  simp only [Copy, hlt, hpt, hgr, ne_eq]

/-- Lift a term from `r` variables to `m` variables along `r ≤ m`. -/
def Term.castLE {S : FinSig} {r m : ℕ} (h : r ≤ m) : Term S r → Term S m
  | .var i => .var (Fin.castLE h i)
  | .app sym args => .app sym fun j => (args j).castLE h

theorem evalΩ_castLE {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {r m : ℕ} (h : r ≤ m) :
    ∀ (t : Term S r) (s : Fin m → Ω), evalΩ F (t.castLE h) s = evalΩ F t (s ∘ Fin.castLE h)
  | .var _, _ => rfl
  | .app sym args, s => by
      simp only [Term.castLE, evalΩ]
      congr 1; funext j; exact evalΩ_castLE F h (args j) s

theorem termDiag_determines_compare {S : FinSig}
    {Ω₁ : Type u} [LinearOrder Ω₁] [WellFoundedLT Ω₁] {M₁ : Measured Ω₁}
    (ch₁ : M₁.Choice) (hc₁ : M₁.Constants) (F₁ : Interp S M₁)
    {Ω₂ : Type w} [LinearOrder Ω₂] [WellFoundedLT Ω₂] {M₂ : Measured Ω₂}
    (ch₂ : M₂.Choice) (hc₂ : M₂.Constants) (F₂ : Interp S M₂)
    (hdiag : ∀ {r : ℕ} (t₁ t₂ : Term S r), TermLt F₁ t₁ t₂ ↔ TermLt F₂ t₁ t₂)
    {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {P₁ P₂ : Pattern S} {r₁ r₂ : ℕ}
    (tp₁ : TermPresented P₁ r₁) (tp₂ : TermPresented P₂ r₂)
    {c₁ : Fin P₁.size → M₁.Iter I} {c₂ : Fin P₂.size → M₁.Iter I}
    {d₁ : Fin P₁.size → M₂.Iter I} {d₂ : Fin P₂.size → M₂.Iter I}
    (hl₁ : IsLeastCopy F₁ P₁ c₁) (hl₂ : IsLeastCopy F₁ P₂ c₂)
    (hm₁ : IsLeastCopy F₂ P₁ d₁) (hm₂ : IsLeastCopy F₂ P₂ d₂)
    (u : Fin P₁.size) (v : Fin P₂.size) :
    c₁ u < c₂ v ↔ d₁ u < d₂ v := by
  rw [termPresented_least_compare_iff ch₁ hc₁ F₁ tp₁ tp₂ hl₁ hl₂ u v,
      termPresented_least_compare_iff ch₂ hc₂ F₂ tp₁ tp₂ hm₁ hm₂ u v]
  have h1 : M₁.Al (max r₁ r₂) {s | evalΩ F₁ (tp₁.terms u) (s ∘ Fin.castLE (le_max_left r₁ r₂)) <
      evalΩ F₁ (tp₂.terms v) (s ∘ Fin.castLE (le_max_right r₁ r₂))} ↔
      TermLt F₁ ((tp₁.terms u).castLE (le_max_left r₁ r₂)) ((tp₂.terms v).castLE (le_max_right r₁ r₂)) := by
    simp only [TermLt, evalΩ_castLE]
  have h2 : M₂.Al (max r₁ r₂) {s | evalΩ F₂ (tp₁.terms u) (s ∘ Fin.castLE (le_max_left r₁ r₂)) <
      evalΩ F₂ (tp₂.terms v) (s ∘ Fin.castLE (le_max_right r₁ r₂))} ↔
      TermLt F₂ ((tp₁.terms u).castLE (le_max_left r₁ r₂)) ((tp₂.terms v).castLE (le_max_right r₁ r₂)) := by
    simp only [TermLt, evalΩ_castLE]
  rw [h1, h2]
  exact hdiag _ _

/-- Signature with one unary function (symbol 0) and one constant (symbol 1). -/
abbrev sigChar : FinSig where
  k := 2
  arity := ![1, 0]

/-- The 3-node term-presented pattern "`x₀` is a point, `x₁ = χ_X(x₀)`, `x₂ = a₀`, `x₂ < x₁`". -/
abbrev patChar : Pattern sigChar where
  size := 3
  ltPos := [(2, 1)]
  ltNeg := []
  ptPos := [0]
  ptNeg := []
  grPos := [⟨0, ![0], 1⟩, ⟨1, Fin.elim0, 2⟩]
  grNeg := []

def patCharTP : TermPresented patChar 1 where
  pts := ![0]
  pts_mem := fun j => by fin_cases j; simp [patChar]
  pts_lt := fun {j₁ j₂} h => by fin_cases j₁; fin_cases j₂; exact absurd h (lt_irrefl _)
  terms := ![.var 0, .app 0 ![.var 0], .app 1 Fin.elim0]
  synth := fun v => by
    fin_cases v
    · exact .base 0
    · exact SynthFrom.step (S := sigChar) (P := patChar) (pts := ![0])
        0 ![0] 1 ![Term.var 0] (List.mem_cons_self)
        (fun i => by fin_cases i; exact .base 0)
    · exact SynthFrom.step (S := sigChar) (P := patChar) (pts := ![0])
        1 Fin.elim0 2 Fin.elim0 (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun i => i.elim0)

/-- **Theorem 2(b) (The Calculus Sees the Measure `M.D`)**: For any definable `X ⊆ Ω` and any
`a₀ < a₁`, the characteristic function `χ_X ∈ M.fn 1` together with `const a₀ ∈ M.fn 0` forms
a 2-function interpretation in `M` such that along every nonempty linear order `I`, the 3-node
term-presented pattern `patChar` occurs in `M.Iter I` if and only if `X ∈ M.D`. -/
theorem charFn_sees_measure {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (ch : M.Choice) (hc : M.Constants) {a₀ a₁ : Ω} (hlt : a₀ < a₁)
    {X : Set Ω} (hX : {u : Fin 1 → Ω | u 0 ∈ X} ∈ M.rel 1) :
    ∃ F : Interp sigChar M, ∀ (I : Type v) [LinearOrder I], Nonempty I →
      (Occurs F I patChar ↔ X ∈ M.D) := by
  classical
  let χ : (Fin 1 → Ω) → Ω := fun u => if u 0 ∈ X then a₁ else a₀
  have hχ : χ ∈ M.fn 1 :=
    ite_mem_fn M ch hX (Measured.const_fn hc 1 a₁) (Measured.const_fn hc 1 a₀)
  let F : Interp sigChar M :=
    { fn := fun r => match r with | ⟨0, _⟩ => χ | ⟨1, _⟩ => fun _ => a₀
      mem := fun r => match r with | ⟨0, _⟩ => hχ | ⟨1, _⟩ => hc a₀ }
  refine ⟨F, fun I _ ⟨i₀⟩ => ?_⟩
  rw [termPresented_occurs_iff F patCharTP]
  have hex : ∃ σ : Fin 1 → I, StrictMono σ :=
    ⟨fun _ => i₀, fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)⟩
  simp only [hex, true_and]
  have hcopy_iff : Copy F patChar (canonTuple.{u, v} F patCharTP) ↔
      evalIter F (.app 1 Fin.elim0) (fun j => M.seed (⟨j⟩ : FinU.{v} 1)) <
      evalIter F (.app 0 ![.var 0]) (fun j => M.seed (⟨j⟩ : FinU.{v} 1)) := by
    constructor
    · intro hcop
      exact hcop.1 (2, 1) (by simp [patChar])
    · intro hlt'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; simp only [patChar, List.mem_singleton] at hp; subst hp; exact hlt'
      · intro p hp; simp [patChar] at hp
      · intro w hw; simp only [patChar, List.mem_singleton] at hw; subst hw; exact ⟨⟨0⟩, rfl⟩
      · intro w hw; simp [patChar] at hw
      · intro g hg
        simp only [patChar, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · change applyFn F 0 (fun i => canonTuple F patCharTP (![0] i)) =
              applyFn F 0 (fun i => evalIter F (![.var 0] i) (fun j => M.seed ⟨j⟩))
          congr 1; funext i; fin_cases i; rfl
        · change applyFn F 1 (fun i => canonTuple F patCharTP (Fin.elim0 i)) =
              applyFn F 1 (fun i => evalIter F (Fin.elim0 i) (fun j => M.seed ⟨j⟩))
          congr 1; funext i; exact i.elim0
      · intro g hg; simp [patChar] at hg
  rw [hcopy_iff, evalIter_canon_lt_iff.{u, v} F]
  change M.Al 1 {s : Fin 1 → Ω | a₀ < χ s} ↔ X ∈ M.D
  have hset : {x : Ω | sn Fin.elim0 x ∈ {s : Fin 1 → Ω | a₀ < χ s}} = X := by
    ext x
    change a₀ < (if (sn Fin.elim0 x : Fin 1 → Ω) 0 ∈ X then a₁ else a₀) ↔ x ∈ X
    have h0 : (sn Fin.elim0 x : Fin 1 → Ω) 0 = x := Fin.snoc_last ..
    rw [h0]
    by_cases hx : x ∈ X
    · simp [hx, hlt]
    · simp [hx]
  change {x : Ω | sn Fin.elim0 x ∈ {s : Fin 1 → Ω | a₀ < χ s}} ∈ M.D ↔ X ∈ M.D
  rw [hset]

/-! ### Section 4: Sharp Negative Example — Failure of Least Copies for Arbitrary Patterns -/

/-- Signature with a single unary function. -/
abbrev sigOne : FinSig where
  k := 1
  arity := ![1]

/-- Purely positive 2-node pattern: `x₀ < x₁ ∧ f(x₀) = x₁` (no point constraints, no negations). -/
abbrev patSwap : Pattern sigOne where
  size := 2
  ltPos := [(0, 1)]
  ltNeg := []
  ptPos := []
  ptNeg := []
  grPos := [⟨0, ![0], 1⟩]
  grNeg := []

/-- **Theorem 3 (Sharp Negative Example)**: For any `M : Measured Ω` with `Choice` and `Constants`
and any four elements `a₀ < a₁ < a₂ < a₃` in `Ω`, there is a single unary function `f ∈ M.fn 1`
such that the purely positive 2-node pattern `x₀ < x₁ ∧ f(x₀) = x₁` occurs in `M.Iter I` for EVERY
linear order `I` (including `Empty`), yet has NO least copy in `M.Iter I`. -/
theorem unary_swap_no_least_copy {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (ch : M.Choice) (hc : M.Constants) {a₀ a₁ a₂ a₃ : Ω}
    (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    ∃ F : Interp sigOne M, ∀ (I : Type v) [LinearOrder I],
      Occurs F I patSwap ∧ ¬ ∃ c₀ : Fin 2 → M.Iter I, IsLeastCopy F patSwap c₀ := by
  classical
  let R₀ : Set (Fin 1 → Ω) := {u | u 0 ≤ a₀}
  let R₁ : Set (Fin 1 → Ω) := {u | u 0 ≤ a₁}
  have hR₀ : R₀ ∈ M.rel 1 := by
    have : R₀ = {u : Fin 1 → Ω | a₀ < u 0}ᶜ := by ext u; simp [R₀]
    rw [this]; exact M.compl (M.lt (Measured.const_fn hc 1 a₀) (M.coord 0))
  have hR₁ : R₁ ∈ M.rel 1 := by
    have : R₁ = {u : Fin 1 → Ω | a₁ < u 0}ᶜ := by ext u; simp [R₁]
    rw [this]; exact M.compl (M.lt (Measured.const_fn hc 1 a₁) (M.coord 0))
  let g₁ : (Fin 1 → Ω) → Ω := fun u => if u ∈ R₁ then a₂ else u 0
  have hg₁ : g₁ ∈ M.fn 1 := ite_mem_fn M ch hR₁ (Measured.const_fn hc 1 a₂) (M.coord 0)
  let swapFn : (Fin 1 → Ω) → Ω := fun u => if u ∈ R₀ then a₃ else g₁ u
  have hswap : swapFn ∈ M.fn 1 := ite_mem_fn M ch hR₀ (Measured.const_fn hc 1 a₃) hg₁
  let F : Interp sigOne M :=
    { fn := fun r => match r with | ⟨0, _⟩ => swapFn
      mem := fun r => match r with | ⟨0, _⟩ => hswap }
  refine ⟨F, fun I _ => ?_⟩
  let K : Ω → M.Iter I := fun a => M.const (I := I) hc a
  have hK_lt : ∀ {a b : Ω}, a < b → K a < K b := fun hab =>
    M.el_lt.mpr (ae_of_forall _ fun _ => hab)
  have hK_apply : ∀ a : Ω, applyFn F 0 (![K a] : Fin (sigOne.arity 0) → M.Iter I) = K (swapFn ![a]) := fun a => by
    have h1 : (![K a] : Fin (sigOne.arity 0) → M.Iter I) =
        fun _ => M.el (fun _ => a) (M.const_names hc a) := by
      funext i; fin_cases i; rfl
    rw [h1]
    refine (applyFn_el F 0 (fun _ _ => a) (fun _ => M.const_names hc a)).trans ?_
    refine M.el_eq.mpr (ae_of_forall _ fun _ => ?_)
    change swapFn (fun _ => a) = swapFn ![a]
    congr 1; funext i; fin_cases i; rfl
  have hcopy03 : Copy F patSwap ![K a₀, K a₃] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [patSwap, List.mem_singleton] at hp; subst hp
      exact hK_lt (h01.trans (h12.trans h23))
    · intro p hp; simp [patSwap] at hp
    · intro w hw; simp [patSwap] at hw
    · intro w hw; simp [patSwap] at hw
    · intro g hg; simp only [patSwap, List.mem_singleton] at hg; subst hg
      have heq : (![K a₀, K a₃] ∘ ![0] : Fin (sigOne.arity 0) → M.Iter I) = ![K a₀] := by
        funext i; fin_cases i; rfl
      change applyFn F 0 (![K a₀, K a₃] ∘ ![0] : Fin (sigOne.arity 0) → M.Iter I) = K a₃
      rw [heq, hK_apply a₀]
      congr 1
      exact if_pos (show (![a₀] : Fin 1 → Ω) ∈ R₀ from le_refl a₀)
    · intro g hg; simp [patSwap] at hg
  have hcopy12 : Copy F patSwap ![K a₁, K a₂] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [patSwap, List.mem_singleton] at hp; subst hp
      exact hK_lt h12
    · intro p hp; simp [patSwap] at hp
    · intro w hw; simp [patSwap] at hw
    · intro w hw; simp [patSwap] at hw
    · intro g hg; simp only [patSwap, List.mem_singleton] at hg; subst hg
      have heq : (![K a₁, K a₂] ∘ ![0] : Fin (sigOne.arity 0) → M.Iter I) = ![K a₁] := by
        funext i; fin_cases i; rfl
      change applyFn F 0 (![K a₁, K a₂] ∘ ![0] : Fin (sigOne.arity 0) → M.Iter I) = K a₂
      rw [heq, hK_apply a₁]
      congr 1
      change (if (![a₁] : Fin 1 → Ω) ∈ R₀ then a₃ else if (![a₁] : Fin 1 → Ω) ∈ R₁ then a₂ else a₁) = a₂
      rw [if_neg (show (![a₁] : Fin 1 → Ω) ∉ R₀ from not_le.mpr h01),
          if_pos (show (![a₁] : Fin 1 → Ω) ∈ R₁ from le_refl a₁)]
    · intro g hg; simp [patSwap] at hg
  refine ⟨⟨![K a₀, K a₃], hcopy03⟩, ?_⟩
  rintro ⟨c₀, hc₀_copy, hc₀_min⟩
  have h0_le : c₀ 0 ≤ K a₀ := hc₀_min ![K a₀, K a₃] hcopy03 0
  have h1_le : c₀ 1 ≤ K a₂ := hc₀_min ![K a₁, K a₂] hcopy12 1
  have hgr0 : applyFn F 0 (c₀ ∘ ![0]) = c₀ 1 :=
    hc₀_copy.2.2.2.2.1 ⟨0, ![0], 1⟩ (by simp [patSwap])
  have h1_eq_a3 : c₀ 1 = K a₃ := by
    rw [← hgr0, applyFn]
    refine M.el_eq.mpr ?_
    have hle_ae : M.ae {s : I → Ω | M.nm (c₀ 0) s ≤ a₀} := by
      have h' := M.el_le.mp (show M.el (M.nm (c₀ 0)) (M.nm_mem (c₀ 0)) ≤ K a₀ by
        rw [M.el_nm]; exact h0_le)
      exact h'
    refine AE.mono hle_ae fun s hs => ?_
    change swapFn (fun i => M.nm (c₀ (![0] i)) s) = a₃
    change (if (fun i : Fin 1 => M.nm (c₀ (![0] i)) s) 0 ≤ a₀ then a₃ else _) = a₃
    exact if_pos hs
  rw [h1_eq_a3] at h1_le
  exact (not_lt.mpr h1_le) (hK_lt h23)

/-! ### Section 5: Direct Instantiation to `L_δ[V]` (`KI hE H I`) -/

section InstantiationKI
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- Order isomorphism between `(inM hE H).Iter I` and `KI hE H I`. -/
noncomputable def knmIso (I : Type u) [LinearOrder I] : (inM hE H).Iter I ≃o KI hE H I :=
  let toFun : (inM hE H).Iter I → KI hE H I := fun p => knm hE H ((inM hE H).nm_mem p)
  let invFun : KI hE H I → (inM hE H).Iter I := fun x =>
    (inM hE H).el (knm_onto hE H x).choose (knm_onto hE H x).choose_spec.choose
  have hle : ∀ p q, toFun p ≤ toFun q ↔ p ≤ q := fun p q => by
    change knm hE H _ ≤ knm hE H _ ↔ p ≤ q
    rw [knm_le hE H, (inM hE H).el_nm, (inM hE H).el_nm]
  have hright : Function.RightInverse invFun toFun := fun x => by
    have h1 : toFun (invFun x) = knm hE H (knm_onto hE H x).choose_spec.choose := by
      apply le_antisymm
      · exact (knm_le hE H _ _).mpr ((inM hE H).el_nm _).le
      · exact (knm_le hE H _ _).mpr ((inM hE H).el_nm _).ge
    exact h1.trans (knm_onto hE H x).choose_spec.choose_spec
  have hleft : Function.LeftInverse invFun toFun := fun p => by
    apply le_antisymm
    · exact (hle _ _).mp (hright (toFun p)).le
    · exact (hle _ _).mp (hright (toFun p)).ge
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {p q} => hle p q }

theorem knmIso_el {I : Type u} [LinearOrder I] {f : (I → Iio c) → Iio c}
    (hf : f ∈ (inM hE H).names I) :
    knmIso hE H I ((inM hE H).el f hf) = knm hE H hf := by
  apply le_antisymm
  · exact (knm_le hE H ((inM hE H).nm_mem ((inM hE H).el f hf)) hf).mpr ((inM hE H).el_nm _).le
  · exact (knm_le hE H hf ((inM hE H).nm_mem ((inM hE H).el f hf))).mpr ((inM hE H).el_nm _).ge

theorem knmIso_seed {I : Type u} [LinearOrder I] (i : I) :
    knmIso hE H I ((inM hE H).seed i) = kpt hE H i := by
  rw [Measured.seed, knmIso_el]
  exact Subtype.ext ((cl_eq hE H).mpr (ae_of_forall _ fun _ => rfl))

theorem knmIso_ext {I J : Type u} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) (p : (inM hE H).Iter I) :
    knmIso hE H J ((inM hE H).ext hσ p) = kmap hE H hσ (knmIso hE H I p) := by
  have hp := (inM hE H).el_nm p
  rw [← hp, (inM hE H).ext_el, knmIso_el, knmIso_el]
  rfl

/-- Action of a function symbol of `F : Interp S (inM hE H)` directly on `KI hE H I`. -/
noncomputable def kiApplyFn {S : FinSig} (F : Interp S (inM hE H))
    {I : Type u} [LinearOrder I] (sym : Fin S.k)
    (args : Fin (S.arity sym) → KI hE H I) : KI hE H I :=
  knmIso hE H I (applyFn F sym (fun i => (knmIso hE H I).symm (args i)))

/-- Signed pattern copy directly in `KI hE H I` (with `kpt` and `kiApplyFn`). -/
def KICopy {S : FinSig} (F : Interp S (inM hE H)) {I : Type u} [LinearOrder I]
    (P : Pattern S) (c : Fin P.size → KI hE H I) : Prop :=
  (∀ p ∈ P.ltPos, c p.1 < c p.2) ∧
  (∀ p ∈ P.ltNeg, ¬ c p.1 < c p.2) ∧
  (∀ v ∈ P.ptPos, ∃ i : I, c v = kpt hE H i) ∧
  (∀ v ∈ P.ptNeg, ¬ ∃ i : I, c v = kpt hE H i) ∧
  (∀ g ∈ P.grPos, kiApplyFn hE H F g.1 (c ∘ g.2.1) = c g.2.2) ∧
  (∀ g ∈ P.grNeg, kiApplyFn hE H F g.1 (c ∘ g.2.1) ≠ c g.2.2)

def KIOccurs {S : FinSig} (F : Interp S (inM hE H)) (I : Type u) [LinearOrder I]
    (P : Pattern S) : Prop :=
  ∃ c : Fin P.size → KI hE H I, KICopy hE H F P c

def KIIsLeastCopy {S : FinSig} (F : Interp S (inM hE H)) {I : Type u} [LinearOrder I]
    (P : Pattern S) (c₀ : Fin P.size → KI hE H I) : Prop :=
  KICopy hE H F P c₀ ∧ ∀ c : Fin P.size → KI hE H I, KICopy hE H F P c → ∀ v, c₀ v ≤ c v

theorem kiCopy_iff_copy {S : FinSig} (F : Interp S (inM hE H)) {I : Type u} [LinearOrder I]
    (P : Pattern S) (c : Fin P.size → (inM hE H).Iter I) :
    KICopy hE H F P (knmIso hE H I ∘ c) ↔ Copy F P c := by
  have hlt : ∀ x y, knmIso hE H I x < knmIso hE H I y ↔ x < y :=
    fun _ _ => (knmIso hE H I).lt_iff_lt
  have hpt : ∀ x, (∃ i : I, knmIso hE H I x = kpt hE H i) ↔ ∃ i : I, x = (inM hE H).seed i :=
    fun x => by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (knmIso hE H I).injective (hi.trans (knmIso_seed hE H i).symm)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, knmIso_seed hE H i⟩
  have hgr : ∀ (sym : Fin S.k) (args : Fin (S.arity sym) → Fin P.size) (out : Fin P.size),
      kiApplyFn hE H F sym ((knmIso hE H I ∘ c) ∘ args) = knmIso hE H I (c out) ↔
        applyFn F sym (c ∘ args) = c out := fun sym args out => by
    simp only [kiApplyFn, Function.comp_apply, OrderIso.symm_apply_apply]
    exact (knmIso hE H I).injective.eq_iff
  simp only [KICopy, Copy, Function.comp_apply, hlt, hpt, hgr, ne_eq]

theorem kiOccurs_iff_occurs {S : FinSig} (F : Interp S (inM hE H)) (I : Type u) [LinearOrder I]
    (P : Pattern S) : KIOccurs hE H F I P ↔ Occurs F I P := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(knmIso hE H I).symm ∘ c, (kiCopy_iff_copy hE H F P _).mp ?_⟩
    have : knmIso hE H I ∘ ((knmIso hE H I).symm ∘ c) = c := funext fun v => (knmIso hE H I).apply_symm_apply _
    rwa [this]
  · rintro ⟨c, hc⟩
    exact ⟨knmIso hE H I ∘ c, (kiCopy_iff_copy hE H F P c).mpr hc⟩

/-- **Instantiation to `L_δ[V]` (Least Copies)**: Every occurring term-presented pattern over any
finite list `F` of functions `κⁿ → κ` in `L_δ[V]` has a unique least copy in `KI hE H I` for every
well-order `I`, without assuming well-foundedness of `M_I`. -/
theorem ki_termPresented_has_least_copy {S : FinSig} (F : Interp S (inM hE H))
    {I : Type u} [LinearOrder I] [WellFoundedLT I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) (hocc : KIOccurs hE H F I P) :
    ∃ c₀ : Fin P.size → KI hE H I, KIIsLeastCopy hE H F P c₀ := by
  have hV := ((normalAt_iff hE).mp H).1
  have hm := ((normalAt_iff hE).mp H).2
  obtain ⟨c₀, hc₀_copy, hc₀_min⟩ :=
    termPresented_has_least_copy (inner_choice hV hE hm) (inner_const hV hE hm) F tp
      ((kiOccurs_iff_occurs hE H F I P).mp hocc)
  refine ⟨knmIso hE H I ∘ c₀, (kiCopy_iff_copy hE H F P c₀).mpr hc₀_copy, fun c hc v => ?_⟩
  have hc' : Copy F P ((knmIso hE H I).symm ∘ c) := (kiCopy_iff_copy hE H F P _).mp (by
    have : knmIso hE H I ∘ ((knmIso hE H I).symm ∘ c) = c := funext fun w => (knmIso hE H I).apply_symm_apply _
    rwa [this])
  have hle := hc₀_min _ hc' v
  change knmIso hE H I (c₀ v) ≤ c v
  rw [← (knmIso hE H I).apply_symm_apply (c v)]
  exact (knmIso hE H I).monotone hle

/-- **Instantiation to `L_δ[V]` (Sharp Negative Example)**: For every normal measure `V` on `κ` at
an ample level `L_δ[V]`, there exists a single unary function `f : κ → κ` in `L_δ[V]` such that the
purely positive 2-node pattern `x₀ < x₁ ∧ f(x₀) = x₁` occurs in `KI hE H I` for every linear order
`I`, yet has NO least copy in `KI hE H I`. -/
theorem ki_unary_swap_no_least_copy :
    ∃ F : Interp sigOne (inM hE H), ∀ (I : Type u) [LinearOrder I],
      KIOccurs hE H F I patSwap ∧ ¬ ∃ c₀ : Fin 2 → KI hE H I, KIIsLeastCopy hE H F patSwap c₀ := by
  have hV := ((normalAt_iff hE).mp H).1
  have hm := ((normalAt_iff hE).mp H).2
  -- Obtain four distinct elements a₀ < a₁ < a₂ < a₃ in Iio c using M.tail
  obtain ⟨a₀, -⟩ := Filter.nonempty_of_mem (Filter.univ_mem : (Set.univ : Set (Iio c)) ∈ (inM hE H).D)
  obtain ⟨a₁, h01⟩ := Filter.nonempty_of_mem ((inM hE H).tail a₀)
  obtain ⟨a₂, h12⟩ := Filter.nonempty_of_mem ((inM hE H).tail a₁)
  obtain ⟨a₃, h23⟩ := Filter.nonempty_of_mem ((inM hE H).tail a₂)
  obtain ⟨F, hF⟩ := unary_swap_no_least_copy (inner_choice hV hE hm) (inner_const hV hE hm) h01 h12 h23
  refine ⟨F, fun I _ => ⟨(kiOccurs_iff_occurs hE H F I patSwap).mpr (hF I).1, ?_⟩⟩
  rintro ⟨c₀, hc₀_copy, hc₀_min⟩
  refine (hF I).2 ⟨(knmIso hE H I).symm ∘ c₀, ?_, fun c hc v => ?_⟩
  · exact (kiCopy_iff_copy hE H F patSwap _).mp (by
      have : knmIso hE H I ∘ ((knmIso hE H I).symm ∘ c₀) = c₀ :=
        funext fun w => (knmIso hE H I).apply_symm_apply _
      rwa [this])
  · have hle := hc₀_min (knmIso hE H I ∘ c) ((kiCopy_iff_copy hE H F patSwap c).mpr hc) v
    exact (knmIso hE H I).le_iff_le.mp (by
      change knmIso hE H I ((knmIso hE H I).symm (c₀ v)) ≤ knmIso hE H I (c v)
      rw [(knmIso hE H I).apply_symm_apply]
      exact hle)

end InstantiationKI

end LogicUnity.CrossRepo.GeminiMeasTermCalculus
