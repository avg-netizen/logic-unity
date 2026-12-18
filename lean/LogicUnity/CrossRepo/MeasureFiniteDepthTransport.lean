import LogicUnity.CrossRepo.RoadmapAudit3
import LogicUnity.CrossRepo.CoiterateSmallMeasures

/-!
# Canonical Finite Mitchell-Depth Transport (`MEASURE`, Queue 3)

Addresses `ROADMAP.md` Queue 3 (`MEASURE`, component 7 / Stage 3):
transports the canonical finite Mitchell-depth atoms `D n` (`D n ∈ U.U ↔ depth n U`, `A-R1565`)
inside `A-R1495`'s `TestExpr` and `A-R1521`'s actual coiteration comparison (`CoiterateSmallMeasures`),
proving commutation with:
1. **Restriction to initial segments** (`restrictTo_D`, `restrictTo_evalExpr_D`, `restrictTo_evalDep`),
2. **Named pullback** (`pullback_D_iff`, `pullback_D_mem_iff`, `evalExpr_D_pull_atom_mem_iff`,
   `pullback_gtSeed_inter`, `pullback_insertSeed`),
3. **Transport to later stages** in both `IterUlt` (`memLift_evalExpr_D_*`, `shift_memLift_evalExpr_D`)
   and `CoiterateSmallMeasures.StagePred` (`stageMeasure_emb_iff`, `memStage_emb_of_lt`,
   `memStage_emb_crit_iff_stageMeasure`), and
4. **Genuine seed-dependent tests with nonempty support** (`DepTestExpr n μ`,
   `SmallPredFamily.ofDepDepthTest`): unlike `SmallPredFamily.ofTestExpr` (which ignores its
   support tuple), `DepTestExpr n μ` includes seed-order atoms `eqSeed i`, `ltSeed i`, `gtSeed i`
   closed under Boolean operations and named pullback `pull m`. On nonempty support `s`,
   `gtSeed i ∩ depthAtom k` and `pull m (gtSeed i ∩ depthAtom k)` evaluate to `False` at the
   support seed `γ_i` itself while recovering `depth k U` (resp. `depth k W`) at stage `α` and at
   the critical point `α` in every later stage `β ≥ α + 1`. Furthermore, for any pair `(U, W)`
   with `depth k U` and `¬ depth k W` (in particular any `W ◁ U` where `W` has exact finite
   depth `d`, taking `k = d + 1`), the canonical family `ofDepDepthTest` disagrees at BOTH
   stage `0` and stage `1` (on nonempty support `{0}`, using no ad-hoc separating subset) and
   terminates in `A-R1521`'s coiteration at a countable stage `2 ≤ γ < ω₁`.
-/

namespace LogicUnity.CrossRepo.MeasureFiniteDepthTransport

open Cardinal Order Set
open scoped Ordinal Cardinal Classical
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.RnKunenCoiterationFodor
open LogicUnity.CrossRepo.CoiterateSmallMeasures

universe u v

/-! ### §1. Initial-Segment Restriction, Order-Isomorphism Transport, and Monotonicity of `D n` -/

section RestrictionAndTransport

/-- Canonical finite Mitchell-depth atoms `D n` commute with order isomorphisms `e : α ≃o β`. -/
theorem preimage_D_orderIso {α β : Type u} [LinearOrder α] [LinearOrder β] (e : α ≃o β) :
    ∀ n : ℕ, e ⁻¹' (D (Ω := β) n) = D (Ω := α) n
  | 0 => rfl
  | n + 1 => by
    ext x
    simp only [Set.mem_preimage, D, Set.mem_setOf_eq]
    have hih := preimage_D_orderIso e n
    constructor
    · rintro ⟨N, hN⟩
      let iso : Set.Iio x ≃o Set.Iio (e x) :=
        { toFun := fun z => ⟨e z.1, e.lt_iff_lt.mpr z.2⟩
          invFun := fun z => ⟨e.symm z.1, by simpa using e.symm.lt_iff_lt.mpr z.2⟩
          left_inv := fun z => by ext; simp
          right_inv := fun z => by ext; simp
          map_rel_iff' := fun {a b} => e.le_iff_le }
      refine ⟨transportNormalMeasure iso.symm N, ?_⟩
      rw [mem_transportNormalMeasure_iff]
      refine Filter.mem_of_superset hN ?_
      intro z hz
      change (e.symm z.1) ∈ D (Ω := α) n
      rw [← hih]
      simpa using hz
    · rintro ⟨N, hN⟩
      let iso : Set.Iio x ≃o Set.Iio (e x) :=
        { toFun := fun z => ⟨e z.1, e.lt_iff_lt.mpr z.2⟩
          invFun := fun z => ⟨e.symm z.1, by simpa using e.symm.lt_iff_lt.mpr z.2⟩
          left_inv := fun z => by ext; simp
          right_inv := fun z => by ext; simp
          map_rel_iff' := fun {a b} => e.le_iff_le }
      refine ⟨transportNormalMeasure iso N, ?_⟩
      rw [mem_transportNormalMeasure_iff]
      refine Filter.mem_of_superset hN ?_
      intro z hz
      change e z.1 ∈ D (Ω := β) n
      rw [← hih] at hz
      exact hz

/-- Finite Mitchell depth `depth n` is invariant under order-isomorphism transport. -/
theorem depth_transportNormalMeasure {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (n : ℕ) (U : NormalMeasure α) :
    depth n (transportNormalMeasure e U) ↔ depth n U := by
  rw [← finite_depth, ← finite_depth, mem_transportNormalMeasure_iff, preimage_D_orderIso]

/-- **Initial-segment restriction law for `D n`**: restricting `D n` on `Ω` to `Set.Iio x`
    yields literally `D n` computed inside the initial segment `Set.Iio x`. -/
theorem restrictTo_D {Ω : Type u} [LinearOrder Ω] :
    ∀ (n : ℕ) (x : Ω), restrictTo (D (Ω := Ω) n) x = D (Ω := Set.Iio x) n
  | 0, _ => rfl
  | n + 1, x => by
    ext y
    simp only [restrictTo, D, Set.mem_setOf_eq]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨transportNormalMeasure (iioSubIso y) N, ?_⟩
      rw [mem_transportNormalMeasure_iff]
      refine Filter.mem_of_superset hN ?_
      intro z hz
      change (⟨z.1, z.2.trans y.2⟩ : Set.Iio x) ∈ D (Ω := Set.Iio x) n
      rw [← restrictTo_D n x]
      exact hz
    · rintro ⟨N, hN⟩
      refine ⟨transportNormalMeasure (iioSubIso y).symm N, ?_⟩
      rw [mem_transportNormalMeasure_iff]
      refine Filter.mem_of_superset hN ?_
      intro z hz
      change z.1.1 ∈ D (Ω := Ω) n
      have hz' : z.1 ∈ D (Ω := Set.Iio x) n := hz
      rw [← restrictTo_D n x] at hz'
      exact hz'

/-- `D (n + 1) ⊆ D n` for every `n : ℕ`. -/
theorem D_succ_subset {Ω : Type u} [LinearOrder Ω] :
    ∀ n : ℕ, D (Ω := Ω) (n + 1) ⊆ D (Ω := Ω) n
  | 0 => fun _ _ => trivial
  | n + 1 => fun x ⟨N, hN⟩ =>
      ⟨N, Filter.mem_of_superset hN (restrictTo_mono (D_succ_subset n) x)⟩

/-- `D` is antitone: `m ≤ n → D n ⊆ D m`. -/
theorem D_antitone {Ω : Type u} [LinearOrder Ω] {m n : ℕ} (hmn : m ≤ n) :
    D (Ω := Ω) n ⊆ D (Ω := Ω) m := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact (D_succ_subset _).trans ih

/-- `depth` is downward closed: `m ≤ n → depth n U → depth m U`. -/
theorem depth_of_le {Ω : Type u} [LinearOrder Ω] {m n : ℕ} (hmn : m ≤ n)
    {U : NormalMeasure Ω} (h : depth n U) : depth m U :=
  (finite_depth m U).mp (Filter.mem_of_superset ((finite_depth n U).mpr h) (D_antitone hmn))

/-- **Canonical finite-depth separation (no ad-hoc subset)**: if `W ◁ U` and `W` has exact
    finite depth `d` (`depth d W ∧ ¬ depth (d + 1) W`), then `D (d + 1) ∈ U.U \ W.U`. -/
theorem canonical_depth_separation {Ω : Type u} [LinearOrder Ω] {W U : NormalMeasure Ω}
    {d : ℕ} (hWU : MitchellLT W U) (hWd : depth d W) (hWnot : ¬ depth (d + 1) W) :
    D (d + 1) ∈ U.U ∧ D (d + 1) ∉ W.U :=
  ⟨(finite_depth (d + 1) U).mpr ⟨W, hWU, hWd⟩, fun h => hWnot ((finite_depth (d + 1) W).mp h)⟩

end RestrictionAndTransport

/-! ### §2. Named Pullback Commutation & `A-R1495` `TestExpr` over Canonical Atoms `D n` -/

section PullbackAndTestExpr

variable {Ω : Type u} [LinearOrder Ω]

/-- **Named pullback commutation for `D n`**: a point `ξ` lies in `pullback w (D n)` iff
    `ξ ∈ w.dom` and the local measure `w.localM ξ h` on `Set.Iio ξ` has Mitchell depth `n`. -/
theorem mem_pullback_D_iff (w : DepMeasureName Ω) (n : ℕ) (ξ : Ω) :
    ξ ∈ pullback w (D n) ↔ ∃ h : ξ ∈ w.dom, depth n (w.localM ξ h) := by
  constructor
  · rintro ⟨h, hmem⟩
    rw [restrictTo_D] at hmem
    exact ⟨h, (finite_depth n (w.localM ξ h)).mp hmem⟩
  · rintro ⟨h, hd⟩
    refine ⟨h, ?_⟩
    rw [restrictTo_D]
    exact (finite_depth n (w.localM ξ h)).mpr hd

/-- Every named pullback of `D n` is contained in `D (n + 1)`. -/
theorem pullback_D_subset_succ (w : DepMeasureName Ω) (n : ℕ) :
    pullback w (D n) ⊆ D (n + 1) :=
  fun _ ⟨h, hmem⟩ => ⟨w.localM _ h, hmem⟩

/-- When `w` represents `W ◁ U`, `pullback w (D n) ∈ U.U ↔ depth n W`. -/
theorem pullback_D_mem_iff {W U : NormalMeasure Ω} {w : DepMeasureName Ω}
    (hrep : RepresentedBy W U w) (n : ℕ) :
    pullback w (D n) ∈ U.U ↔ depth n W := by
  rw [← hrep.2 (D n), finite_depth]

/-- Composition of named pullbacks on `D n`: if `w₁` represents `W₁ ◁ W₂` and `w₂` represents
    `W₂ ◁ W₃`, then `pullback (compDepName w₁ w₂) (D n) ∈ W₃.U ↔ depth n W₁`. -/
theorem pullback_comp_D_mem_iff {W₁ W₂ W₃ : NormalMeasure Ω} {w₁ w₂ : DepMeasureName Ω}
    (h₁ : RepresentedBy W₁ W₂ w₁) (h₂ : RepresentedBy W₂ W₃ w₂) (n : ℕ) :
    pullback (compDepName w₁ w₂) (D n) ∈ W₃.U ↔ depth n W₁ := by
  rw [pullback_compDepName, ← h₂.2 (pullback w₁ (D n)), pullback_D_mem_iff h₁ n]

/-- **Full `TestExpr` restriction commutation**: every `TestExpr ℕ μ` evaluated with canonical
    finite-depth atoms `D` commutes with restriction to any initial segment `Set.Iio ξ`. -/
theorem restrictTo_evalExpr_D {μ : Type*} (envDep : μ → DepMeasureName Ω) :
    ∀ (e : TestExpr ℕ μ) (ξ : Ω),
      restrictTo (evalExpr (D (Ω := Ω)) envDep e) ξ =
      evalExpr (D (Ω := Set.Iio ξ)) (fun m => restrictDepName (envDep m) ξ) e
  | .atom n, ξ => restrictTo_D n ξ
  | .top, _ => rfl
  | .neg e, ξ => by
      simp only [evalExpr, restrictTo_compl, restrictTo_evalExpr_D envDep e ξ]
  | .inter e₁ e₂, ξ => by
      simp only [evalExpr, restrictTo_inter,
        restrictTo_evalExpr_D envDep e₁ ξ, restrictTo_evalExpr_D envDep e₂ ξ]
  | .pull m e, ξ => by
      simp only [evalExpr, ← pullback_restrictDepName, restrictTo_evalExpr_D envDep e ξ]

/-- Inside `A-R1495`'s `TestExpr ℕ μ`, `evalExpr D envDep (.atom n) ∈ U.U ↔ depth n U`. -/
theorem evalExpr_D_atom_mem_iff {μ : Type*} (envDep : μ → DepMeasureName Ω)
    (U : NormalMeasure Ω) (n : ℕ) :
    evalExpr (D (Ω := Ω)) envDep (.atom n) ∈ U.U ↔ depth n U :=
  finite_depth n U

/-- Inside `A-R1495`'s `TestExpr ℕ μ`, `pull m (.atom n)` recovers `depth n W` when
    `envDep m` represents `W ◁ U`. -/
theorem evalExpr_D_pull_atom_mem_iff {μ : Type*} (envDep : μ → DepMeasureName Ω)
    {W U : NormalMeasure Ω} {m : μ} (hrep : RepresentedBy W U (envDep m)) (n : ℕ) :
    evalExpr (D (Ω := Ω)) envDep (.pull m (.atom n)) ∈ U.U ↔ depth n W :=
  pullback_D_mem_iff hrep n

/-- Transport to `IterUlt U` seeds (`A-R1495` `MemLift`): at every seed `seed i`,
    `MemLift U (evalExpr D envDep (.atom n)) (seed i) ↔ depth n U`. -/
theorem memLift_evalExpr_D_atom_seed {μ : Type*} (envDep : μ → DepMeasureName Ω)
    (U : NormalMeasure Ω) (n i : ℕ) :
    MemLift U (evalExpr (D (Ω := Ω)) envDep (.atom n)) (seed i) ↔ depth n U := by
  rw [memLift_seed]
  exact finite_depth n U

/-- Transport of named pullback `pull m (.atom n)` to `IterUlt U` seeds. -/
theorem memLift_evalExpr_D_pull_seed {μ : Type*} (envDep : μ → DepMeasureName Ω)
    {W U : NormalMeasure Ω} {m : μ} (hrep : RepresentedBy W U (envDep m)) (n i : ℕ) :
    MemLift U (evalExpr (D (Ω := Ω)) envDep (.pull m (.atom n))) (seed i) ↔ depth n W := by
  rw [memLift_seed]
  exact pullback_D_mem_iff hrep n

/-- Every functorial shift on `IterUlt U` preserves and reflects `MemLift U (evalExpr D envDep e)`. -/
theorem shift_memLift_evalExpr_D {μ : Type*} (envDep : μ → DepMeasureName Ω)
    (U : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (e : TestExpr ℕ μ) (x : IterUlt U) :
    MemLift U (evalExpr (D (Ω := Ω)) envDep e) (shift U φ hφ x) ↔
    MemLift U (evalExpr (D (Ω := Ω)) envDep e) x :=
  shift_memLift_iff U φ hφ (evalExpr (D (Ω := Ω)) envDep e) x

end PullbackAndTestExpr

/-! ### §3. Seed-Dependent Finite-Depth Grammar `DepTestExpr n μ` (Nonempty Support) -/

section SeedDependentGrammar

/-- Seed-dependent finite-depth test grammar with `n` seed parameters and dependent-measure
    names indexed by `μ`. Extends `TestExpr ℕ μ` (canonical depth atoms `D k` + Boolean ops +
    `pull m`) with genuine seed-parameter atoms `eqSeed i`, `ltSeed i`, `gtSeed i`. -/
inductive DepTestExpr (n : ℕ) (μ : Type 0) : Type 0
  | depthAtom (k : ℕ)
  | top
  | neg (e : DepTestExpr n μ)
  | inter (e₁ e₂ : DepTestExpr n μ)
  | pull (m : μ) (e : DepTestExpr n μ)
  | eqSeed (i : Fin n)
  | ltSeed (i : Fin n)
  | gtSeed (i : Fin n)

/-- Embed a support-independent `TestExpr ℕ μ` into `DepTestExpr n μ`. -/
def DepTestExpr.ofTestExpr {n : ℕ} {μ : Type 0} : TestExpr ℕ μ → DepTestExpr n μ
  | .atom k => .depthAtom k
  | .top => .top
  | .neg e => .neg (ofTestExpr e)
  | .inter e₁ e₂ => .inter (ofTestExpr e₁) (ofTestExpr e₂)
  | .pull m e => .pull m (ofTestExpr e)

/-- Syntactic union `e₁ ∪ e₂ := ¬(¬e₁ ∩ ¬e₂)`. -/
def DepTestExpr.union {n : ℕ} {μ : Type 0} (e₁ e₂ : DepTestExpr n μ) : DepTestExpr n μ :=
  .neg (.inter (.neg e₁) (.neg e₂))

/-- Syntactic seed insertion `insert (xs i) e := eqSeed i ∪ e`. -/
def DepTestExpr.insertSeed {n : ℕ} {μ : Type 0} (i : Fin n) (e : DepTestExpr n μ) :
    DepTestExpr n μ :=
  DepTestExpr.union (.eqSeed i) e

/-- Semantic evaluation of `DepTestExpr n μ` at a seed tuple `xs : Fin n → Ω`. -/
def evalDep {Ω : Type v} [LinearOrder Ω] {n : ℕ} {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) : DepTestExpr n μ → (Fin n → Ω) → Set Ω
  | .depthAtom k, _ => D (Ω := Ω) k
  | .top, _ => Set.univ
  | .neg e, xs => (evalDep envDep e xs)ᶜ
  | .inter e₁ e₂, xs => evalDep envDep e₁ xs ∩ evalDep envDep e₂ xs
  | .pull m e, xs => pullback (envDep m) (evalDep envDep e xs)
  | .eqSeed i, xs => {y : Ω | y = xs i}
  | .ltSeed i, xs => Set.Iio (xs i)
  | .gtSeed i, xs => Set.Ioi (xs i)

@[simp] theorem evalDep_ofTestExpr {Ω : Type v} [LinearOrder Ω] {n : ℕ} {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) (e : TestExpr ℕ μ) (xs : Fin n → Ω) :
    evalDep envDep (DepTestExpr.ofTestExpr e) xs = evalExpr (D (Ω := Ω)) envDep e := by
  induction e with
  | atom k => rfl
  | top => rfl
  | neg e ih => simp only [DepTestExpr.ofTestExpr, evalDep, evalExpr, ih]
  | inter e₁ e₂ ih₁ ih₂ => simp only [DepTestExpr.ofTestExpr, evalDep, evalExpr, ih₁, ih₂]
  | pull m e ih => simp only [DepTestExpr.ofTestExpr, evalDep, evalExpr, ih]

@[simp] theorem evalDep_union {Ω : Type v} [LinearOrder Ω] {n : ℕ} {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) (e₁ e₂ : DepTestExpr n μ) (xs : Fin n → Ω) :
    evalDep envDep (DepTestExpr.union e₁ e₂) xs = evalDep envDep e₁ xs ∪ evalDep envDep e₂ xs := by
  ext y
  simp only [DepTestExpr.union, evalDep, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]
  tauto

@[simp] theorem evalDep_insertSeed {Ω : Type v} [LinearOrder Ω] {n : ℕ} {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) (i : Fin n) (e : DepTestExpr n μ) (xs : Fin n → Ω) :
    evalDep envDep (DepTestExpr.insertSeed i e) xs = insert (xs i) (evalDep envDep e xs) := by
  ext y
  simp [DepTestExpr.insertSeed, evalDep_union, evalDep]

/-- **Initial-segment restriction commutation for seed-dependent `DepTestExpr n μ`**:
    whenever all seed parameters `xs : Fin n → Set.Iio ξ` lie below `ξ`, restricting
    `evalDep envDep e (Subtype.val ∘ xs)` to `Set.Iio ξ` equals evaluating `e` inside
    `Set.Iio ξ` with restricted dependent measure names. -/
theorem restrictTo_evalDep {Ω : Type v} [LinearOrder Ω] {n : ℕ} {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) :
    ∀ (e : DepTestExpr n μ) (ξ : Ω) (xs : Fin n → Set.Iio ξ),
      restrictTo (evalDep envDep e (fun i => (xs i).1)) ξ =
      evalDep (fun m => restrictDepName (envDep m) ξ) e xs
  | .depthAtom k, ξ, _ => restrictTo_D k ξ
  | .top, _, _ => rfl
  | .neg e, ξ, xs => by
      simp only [evalDep, restrictTo_compl, restrictTo_evalDep envDep e ξ xs]
  | .inter e₁ e₂, ξ, xs => by
      simp only [evalDep, restrictTo_inter,
        restrictTo_evalDep envDep e₁ ξ xs, restrictTo_evalDep envDep e₂ ξ xs]
  | .pull m e, ξ, xs => by
      simp only [evalDep, ← pullback_restrictDepName, restrictTo_evalDep envDep e ξ xs]
  | .eqSeed i, ξ, xs => by
      ext y; simp [restrictTo, evalDep, Subtype.ext_iff]
  | .ltSeed i, ξ, xs => by
      ext y; rfl
  | .gtSeed i, ξ, xs => by
      ext y; rfl

/-- Singletons have measure zero in every normal measure. -/
theorem singleton_notMem_normal {Ω : Type v} [LinearOrder Ω] (U : NormalMeasure Ω) (a : Ω) :
    ({y : Ω | y = a} : Set Ω) ∉ U.U := by
  intro hs
  have hinter := U.U.inter_mem (U.tail a) hs
  have hempty : Set.Ioi a ∩ {y : Ω | y = a} = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, hy⟩
    rw [hy] at h1
    exact lt_irrefl a h1
  rw [hempty] at hinter
  exact U.U.empty_notMem hinter

/-- Named pullback of a singleton seed atom is empty. -/
theorem pullback_singleton_empty {Ω : Type v} [LinearOrder Ω] (w : DepMeasureName Ω) (a : Ω) :
    pullback w {y : Ω | y = a} = ∅ := by
  ext ξ
  simp only [pullback, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro h hmem
  by_cases ha : a < ξ
  · exact singleton_notMem_normal (w.localM ξ h) ⟨a, ha⟩ (by
      refine Filter.mem_of_superset hmem ?_
      intro z hz
      exact Subtype.ext hz)
  · have hempty : restrictTo {y : Ω | y = a} ξ = ∅ := by
      ext z
      simp only [restrictTo, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact ha z.2
    rw [hempty] at hmem
    exact (w.localM ξ h).U.empty_notMem hmem

/-- **Named pullback commutes with `gtSeed` (`Set.Ioi a`)**:
    `pullback w (Set.Ioi a ∩ A) = Set.Ioi a ∩ pullback w A`. -/
theorem pullback_gtSeed_inter {Ω : Type v} [LinearOrder Ω]
    (w : DepMeasureName Ω) (a : Ω) (A : Set Ω) :
    pullback w (Set.Ioi a ∩ A) = Set.Ioi a ∩ pullback w A := by
  ext ξ
  constructor
  · rintro ⟨h, hmem⟩
    have hgt : a < ξ := by
      by_contra hle
      have hempty : restrictTo (Set.Ioi a ∩ A) ξ = ∅ := by
        ext z
        simp only [restrictTo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨haz, _⟩
        exact hle (haz.trans z.2)
      rw [hempty] at hmem
      exact (w.localM ξ h).U.empty_notMem hmem
    exact ⟨hgt, h, Filter.mem_of_superset hmem (restrictTo_mono Set.inter_subset_right ξ)⟩
  · rintro ⟨hgt, h, hmem⟩
    refine ⟨h, ?_⟩
    rw [restrictTo_inter]
    have htail : restrictTo (Set.Ioi a) ξ ∈ (w.localM ξ h).U := (w.localM ξ h).tail ⟨a, hgt⟩
    exact (w.localM ξ h).U.inter_mem htail hmem

/-- **Named pullback absorbs `insertSeed`**: `pullback w (insert a A) = pullback w A`. -/
theorem pullback_insertSeed {Ω : Type v} [LinearOrder Ω]
    (w : DepMeasureName Ω) (a : Ω) (A : Set Ω) :
    pullback w (insert a A) = pullback w A := by
  ext ξ
  constructor
  · rintro ⟨h, hmem⟩
    refine ⟨h, ?_⟩
    by_cases ha : a < ξ
    · have htail := (w.localM ξ h).tail ⟨a, ha⟩
      refine Filter.mem_of_superset ((w.localM ξ h).U.inter_mem htail hmem) ?_
      rintro z ⟨hz1, hz2⟩
      rcases Set.mem_insert_iff.mp hz2 with hza | hzA
      · exact absurd (show a < z.1 from hz1) (hza ▸ lt_irrefl a)
      · exact hzA
    · refine Filter.mem_of_superset hmem ?_
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hza | hzA
      · exact absurd (hza ▸ z.2) ha
      · exact hzA
  · rintro ⟨h, hmem⟩
    exact ⟨h, Filter.mem_of_superset hmem (restrictTo_mono (Set.subset_insert a A) ξ)⟩

/-- Syntactic depth of a `DepTestExpr` (used to prove countability). -/
def DepTestExpr.synDepth {n : ℕ} {μ : Type 0} : DepTestExpr n μ → ℕ
  | .depthAtom _ => 0
  | .top => 0
  | .eqSeed _ => 0
  | .ltSeed _ => 0
  | .gtSeed _ => 0
  | .neg e => e.synDepth + 1
  | .inter e₁ e₂ => max e₁.synDepth e₂.synDepth + 1
  | .pull _ e => e.synDepth + 1

/-- `DepTestExpr n μ` is countable whenever `μ` is countable. -/
theorem depTestExpr_countable {n : ℕ} {μ : Type 0} [Countable μ] :
    Countable (DepTestExpr n μ) := by
  have hdepth : ∀ d : ℕ, Countable {e : DepTestExpr n μ // e.synDepth ≤ d} := by
    intro d
    induction d with
    | zero =>
      let T0 := Option (ℕ ⊕ Fin n ⊕ Fin n ⊕ Fin n)
      let f : {e : DepTestExpr n μ // e.synDepth ≤ 0} → T0 := fun ⟨e, he⟩ =>
        match e with
        | .top => none
        | .depthAtom k => some (Sum.inl k)
        | .eqSeed i => some (Sum.inr (Sum.inl i))
        | .ltSeed i => some (Sum.inr (Sum.inr (Sum.inl i)))
        | .gtSeed i => some (Sum.inr (Sum.inr (Sum.inr i)))
        | .neg _ => False.elim (by simp [DepTestExpr.synDepth] at he)
        | .inter _ _ => False.elim (by simp [DepTestExpr.synDepth] at he)
        | .pull _ _ => False.elim (by simp [DepTestExpr.synDepth] at he)
      refine Function.Injective.countable (f := f) ?_
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hfeq
      cases e₁ <;> cases e₂ <;> dsimp only [f, T0] at hfeq <;>
        simp [DepTestExpr.synDepth] at h₁ h₂ hfeq ⊢ <;> subst_vars <;> rfl
    | succ d ih =>
      haveI := ih
      let S := {e : DepTestExpr n μ // e.synDepth ≤ d}
      let T := Option (ℕ ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ S ⊕ (S × S) ⊕ (μ × S))
      let f : {e : DepTestExpr n μ // e.synDepth ≤ d + 1} → T := fun ⟨e, he⟩ =>
        match e with
        | .top => none
        | .depthAtom k => some (Sum.inl k)
        | .eqSeed i => some (Sum.inr (Sum.inl i))
        | .ltSeed i => some (Sum.inr (Sum.inr (Sum.inl i)))
        | .gtSeed i => some (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | .neg e' =>
            some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
              ⟨e', by simp [DepTestExpr.synDepth] at he; omega⟩)))))
        | .inter e₁ e₂ =>
            some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
              (⟨e₁, by simp [DepTestExpr.synDepth] at he; omega⟩,
               ⟨e₂, by simp [DepTestExpr.synDepth] at he; omega⟩)))))))
        | .pull m e' =>
            some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (m, ⟨e', by simp [DepTestExpr.synDepth] at he; omega⟩)))))))
      refine Function.Injective.countable (f := f) ?_
      rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hfeq
      cases e₁ <;> cases e₂ <;> dsimp only [f, T, S] at hfeq <;> simp_all
  haveI := hdepth
  let g : DepTestExpr n μ → Σ d : ℕ, {e : DepTestExpr n μ // e.synDepth ≤ d} :=
    fun e => ⟨e.synDepth, ⟨e, le_rfl⟩⟩
  refine Function.Injective.countable (f := g) ?_
  intro e₁ e₂ h
  exact congrArg (fun p => p.2.1) h

/-- The actual `SmallPredFamily` for `A-R1521` built from `DepTestExpr n μ`:
    unlike `SmallPredFamily.ofTestExpr`, it genuinely depends on the `n` support coordinates! -/
def SmallPredFamily.ofDepDepthTest {Ω : Type v} [LinearOrder Ω] {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) : SmallPredFamily.{0, v} Ω where
  Carrier := fun n => DepTestExpr n μ
  eval := fun e xs => evalDep envDep e xs
  compl := DepTestExpr.neg
  eval_compl := fun _ _ => rfl

end SeedDependentGrammar

/-! ### §4. Transport to Later Stages & Nonempty-Support Coiteration (`A-R1521`) -/

section StageTransportAndCoiteration

variable {Ω : Type v} [LinearOrder Ω]

/-- Helper: if `γ ∈ s` and `i` is its sorted index in `s`, then `insertEmb s γ i = insertIdx s γ`. -/
theorem insertEmb_eq_insertIdx_of_mem {θ : Cardinal.{0}} (s : Finset (Pt θ))
    (i : Fin s.card) :
    let γ : Pt θ := (s.orderIsoOfFin rfl i).1
    insertEmb s γ i = insertIdx s γ := by
  intro γ
  unfold insertEmb insertIdx
  rfl

/-- **Stage transport invariance of `stageMeasure`**: transporting any `x : StagePred F α`
    to a later stage `β ≥ α` via `StagePred.emb hαβ` preserves its stage measure identically. -/
theorem stageMeasure_emb_iff {θ : Cardinal.{0}} {F : SmallPredFamily.{0, v} Ω}
    (U : NormalMeasure Ω) {α β : Pt θ} (hαβ : α ≤ β) (x : StagePred F α) :
    stageMeasure U β (StagePred.emb hαβ x) ↔ stageMeasure U α x :=
  Iff.rfl

/-- **Stage transport invariance of `memStage` below `α`**: for `ξ < α ≤ β`,
    `memStage U β (emb hαβ x) ξ ↔ memStage U α x ξ`. -/
theorem memStage_emb_of_lt {θ : Cardinal.{0}} {F : SmallPredFamily.{0, v} Ω}
    (U : NormalMeasure Ω) {α β ξ : Pt θ} (hξ : ξ < α) (hαβ : α ≤ β) (x : StagePred F α) :
    memStage U β (StagePred.emb hαβ x) ξ ↔ memStage U α x ξ := by
  unfold memStage
  rw [if_pos (hξ.trans_le hαβ), if_pos hξ]
  rfl

/-- **Critical-point transport to any later stage `β ≥ α + 1`**:
    `memStage U β (emb h x) α ↔ stageMeasure U α x`. -/
theorem memStage_emb_crit_iff_stageMeasure {θ : Cardinal.{0}} (hω : ℵ₀ < θ)
    {F : SmallPredFamily.{0, v} Ω} (U : NormalMeasure Ω)
    {α β : Pt θ} (h : pt_succ hω α ≤ β) (x : StagePred F α) :
    memStage U β (StagePred.emb ((lt_pt_succ hω α).le.trans h) x) α ↔ stageMeasure U α x := by
  rw [memStage_emb_crit hω U α β h x, memStage_succ_self_iff hω U α x]

/-- **Nonempty-support seed-dependent finite-depth test (`gtSeed i ∩ depthAtom k`)**:
    for any nonempty support `s ⊂ Iio α`, coordinate `i : Fin s.card`, and `k : ℕ`,
    the stage-`α` predicate `x := ⟨s, hs, .inter (.gtSeed i) (.depthAtom k)⟩`:
    1. evaluates to **`False`** at the support seed `γ_i := (s.orderIsoOfFin rfl i).1 < α`
       (demonstrating genuine support dependence, unlike `ofTestExpr`);
    2. has `stageMeasure U α x ↔ depth k U` (recovering finite Mitchell depth at stage `α`);
    3. transports to every later stage `β ≥ α + 1` with `memStage U β (emb h x) α ↔ depth k U`
       and `stageMeasure U β (emb h' x) ↔ depth k U`. -/
theorem gtSeed_depth_nonempty_support {θ : Cardinal.{0}} (hω : ℵ₀ < θ) {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) (U : NormalMeasure Ω)
    {α : Pt θ} (s : Finset (Pt θ)) (hs : ∀ γ ∈ s, γ < α) (i : Fin s.card) (k : ℕ) :
    let F := SmallPredFamily.ofDepDepthTest envDep
    let x : StagePred F α := ⟨s, hs, .inter (.gtSeed i) (.depthAtom k)⟩
    let γ_i : Pt θ := (s.orderIsoOfFin rfl i).1
    ¬ memStage U α x γ_i ∧
    (stageMeasure U α x ↔ depth k U) ∧
    (∀ (β : Pt θ) (h : pt_succ hω α ≤ β),
      memStage U β (StagePred.emb ((lt_pt_succ hω α).le.trans h) x) α ↔ depth k U) := by
  intro F x γ_i
  have hγ_lt : γ_i < α := hs γ_i (s.orderIsoOfFin rfl i).2
  have hnot_at_supp : ¬ memStage U α x γ_i := by
    unfold memStage
    rw [if_pos hγ_lt]
    have hempty :
        {ys : Fin (insert γ_i s).card → Ω |
          ys (insertIdx s γ_i) ∈
            F.eval (.inter (.gtSeed i) (.depthAtom k)) (ys ∘ insertEmb s γ_i)} = ∅ := by
      ext ys
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hgt, _⟩
      have hidx : insertEmb s γ_i i = insertIdx s γ_i := insertEmb_eq_insertIdx_of_mem s i
      change (ys ∘ insertEmb s γ_i) i < ys (insertIdx s γ_i) at hgt
      simp only [Function.comp_apply, hidx] at hgt
      exact lt_irrefl _ hgt
    rw [hempty]
    exact prodMem_empty U _
  have hstage : stageMeasure U α x ↔ depth k U := by
    unfold stageMeasure
    have hset :
        {xs : Fin s.card → Ω |
          F.eval (.inter (.gtSeed i) (.depthAtom k)) xs ∈ U.U} =
        if depth k U then Set.univ else ∅ := by
      ext xs
      have hiff : Set.Ioi (xs i) ∩ D (Ω := Ω) k ∈ U.U ↔ depth k U := by
        rw [← finite_depth k U]
        exact ⟨fun h => Filter.mem_of_superset h Set.inter_subset_right,
               fun h => U.U.inter_mem (U.tail (xs i)) h⟩
      by_cases hd : depth k U
      · simp only [Set.mem_setOf_eq, if_pos hd, Set.mem_univ, iff_true]
        exact hiff.mpr hd
      · simp only [Set.mem_setOf_eq, if_neg hd, Set.mem_empty_iff_false, iff_false]
        exact fun h => hd (hiff.mp h)
    change prodMem U s.card
      {xs : Fin s.card → Ω | F.eval (.inter (.gtSeed i) (.depthAtom k)) xs ∈ U.U} ↔ _
    rw [hset]
    by_cases hd : depth k U
    · rw [if_pos hd]; exact iff_of_true (prodMem_univ U _) hd
    · rw [if_neg hd]; exact iff_of_false (prodMem_empty U _) hd
  refine ⟨hnot_at_supp, hstage, fun β h => ?_⟩
  rw [memStage_emb_crit_iff_stageMeasure hω U h x]
  exact hstage

/-- **Nonempty-support seed-dependent pulled-back finite-depth test
    (`pull m (gtSeed i ∩ depthAtom k)`)**:
    when `envDep m` represents `W ◁ U`, the predicate
    `x := ⟨s, hs, .pull m (.inter (.gtSeed i) (.depthAtom k))⟩` on nonempty support `s ⊂ Iio α`:
    1. evaluates to **`False`** at the support seed `γ_i` itself;
    2. has `stageMeasure U α x ↔ depth k W` (commuting named pullback with finite depth);
    3. transports to every later stage `β ≥ α + 1` with `memStage U β (emb h x) α ↔ depth k W`. -/
theorem pull_gtSeed_depth_nonempty_support {θ : Cardinal.{0}} (hω : ℵ₀ < θ) {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) {W U : NormalMeasure Ω} {m : μ}
    (hrep : RepresentedBy W U (envDep m))
    {α : Pt θ} (s : Finset (Pt θ)) (hs : ∀ γ ∈ s, γ < α) (i : Fin s.card) (k : ℕ) :
    let F := SmallPredFamily.ofDepDepthTest envDep
    let x : StagePred F α := ⟨s, hs, .pull m (.inter (.gtSeed i) (.depthAtom k))⟩
    let γ_i : Pt θ := (s.orderIsoOfFin rfl i).1
    ¬ memStage U α x γ_i ∧
    (stageMeasure U α x ↔ depth k W) ∧
    (∀ (β : Pt θ) (h : pt_succ hω α ≤ β),
      memStage U β (StagePred.emb ((lt_pt_succ hω α).le.trans h) x) α ↔ depth k W) := by
  intro F x γ_i
  have hγ_lt : γ_i < α := hs γ_i (s.orderIsoOfFin rfl i).2
  have heval_eq : ∀ xs : Fin s.card → Ω,
      F.eval (.pull m (.inter (.gtSeed i) (.depthAtom k))) xs =
      Set.Ioi (xs i) ∩ pullback (envDep m) (D k) := fun xs =>
    pullback_gtSeed_inter (envDep m) (xs i) (D k)
  have hnot_at_supp : ¬ memStage U α x γ_i := by
    unfold memStage
    rw [if_pos hγ_lt]
    have hempty :
        {ys : Fin (insert γ_i s).card → Ω |
          ys (insertIdx s γ_i) ∈
            F.eval (.pull m (.inter (.gtSeed i) (.depthAtom k))) (ys ∘ insertEmb s γ_i)} = ∅ := by
      ext ys
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rw [heval_eq]
      rintro ⟨hgt, _⟩
      have hidx : insertEmb s γ_i i = insertIdx s γ_i := insertEmb_eq_insertIdx_of_mem s i
      change (ys ∘ insertEmb s γ_i) i < ys (insertIdx s γ_i) at hgt
      simp only [Function.comp_apply, hidx] at hgt
      exact lt_irrefl _ hgt
    rw [hempty]
    exact prodMem_empty U _
  have hstage : stageMeasure U α x ↔ depth k W := by
    unfold stageMeasure
    have hset :
        {xs : Fin s.card → Ω |
          F.eval (.pull m (.inter (.gtSeed i) (.depthAtom k))) xs ∈ U.U} =
        if depth k W then Set.univ else ∅ := by
      ext xs
      have hiff : Set.Ioi (xs i) ∩ pullback (envDep m) (D k) ∈ U.U ↔ depth k W := by
        rw [← pullback_D_mem_iff hrep k]
        exact ⟨fun h => Filter.mem_of_superset h Set.inter_subset_right,
               fun h => U.U.inter_mem (U.tail (xs i)) h⟩
      have hev : F.eval (.pull m (.inter (.gtSeed i) (.depthAtom k))) xs =
          Set.Ioi (xs i) ∩ pullback (envDep m) (D k) := heval_eq xs
      by_cases hd : depth k W
      · simp only [Set.mem_setOf_eq, if_pos hd, Set.mem_univ, iff_true, hev]
        exact hiff.mpr hd
      · simp only [Set.mem_setOf_eq, if_neg hd, Set.mem_empty_iff_false, iff_false, hev]
        exact fun h => hd (hiff.mp h)
    change prodMem U s.card
      {xs : Fin s.card → Ω |
        F.eval (.pull m (.inter (.gtSeed i) (.depthAtom k))) xs ∈ U.U} ↔ _
    rw [hset]
    by_cases hd : depth k W
    · rw [if_pos hd]; exact iff_of_true (prodMem_univ U _) hd
    · rw [if_neg hd]; exact iff_of_false (prodMem_empty U _) hd
  refine ⟨hnot_at_supp, hstage, fun β h => ?_⟩
  rw [memStage_emb_crit_iff_stageMeasure hω U h x]
  exact hstage

/-- **Stage-0 disagreement from canonical finite depth `D k`** in `A-R1521` coiteration
    (`SmallPredFamily.ofDepDepthTest`). -/
theorem depDepthTest_not_agreed_zero {θ : Cardinal.{0}} (hω : ℵ₀ < θ) {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) {U₁ U₂ : NormalMeasure Ω} {k : ℕ}
    (h1 : depth k U₁) (h2 : ¬ depth k U₂) :
    let F := SmallPredFamily.ofDepDepthTest envDep
    ¬ StageAgreed U₁ F U₂ F (pt_zero hω) := by
  intro F hag
  have hiff := hag (constPred (F := F) (.depthAtom k) (pt_zero hω))
    (constPred (F := F) (.depthAtom k) (pt_zero hω))
    (fun ξ hξ => absurd hξ (not_lt_of_ge (Subtype.mk_le_mk.mpr bot_le)))
  rw [stageMeasure_constPred, stageMeasure_constPred] at hiff
  exact h2 ((finite_depth k U₂).mp (hiff.mp ((finite_depth k U₁).mpr h1)))

/-- **Stage-1 disagreement on nonempty support `{0}` from canonical finite depth `D k`**:
    at stage `1`, `x₁ = ⟨{0}, .depthAtom k⟩` (under `U₁`) and
    `y₁ = ⟨{0}, .insertSeed 0 (.depthAtom k)⟩` (under `U₂`, evaluating to `xs ↦ insert (xs 0) (D k)`)
    have the **exact same extension** at `seed 0` (both `True`), yet opposite stage-1 measures
    (`True` under `U₁` by `depth k U₁`, `False` under `U₂` by `¬ depth k U₂`). -/
theorem depDepthTest_not_agreed_one {θ : Cardinal.{0}} (hω : ℵ₀ < θ) {μ : Type 0}
    (envDep : μ → DepMeasureName Ω) {U₁ U₂ : NormalMeasure Ω} {k : ℕ}
    (h1 : depth k U₁) (h2 : ¬ depth k U₂) :
    let F := SmallPredFamily.ofDepDepthTest envDep
    ¬ StageAgreed U₁ F U₂ F (pt_succ hω (pt_zero hω)) := by
  intro F hag
  let s0 : Finset (Pt θ) := {pt_zero hω}
  have hs0_lt : ∀ γ ∈ s0, γ < pt_succ hω (pt_zero hω) := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact lt_pt_succ hω (pt_zero hω)
  have hs0_card : s0.card = 1 := Finset.card_singleton _
  let i0 : Fin s0.card := Fin.cast hs0_card.symm 0
  let x1 : StagePred F (pt_succ hω (pt_zero hω)) := ⟨s0, hs0_lt, .depthAtom k⟩
  let y1 : StagePred F (pt_succ hω (pt_zero hω)) := ⟨s0, hs0_lt, .insertSeed i0 (.depthAtom k)⟩
  have h1D : D k ∈ U₁.U := (finite_depth k U₁).mpr h1
  have h2D : D k ∉ U₂.U := fun h => h2 ((finite_depth k U₂).mp h)
  have hext : ∀ ξ : Pt θ, ξ < pt_succ hω (pt_zero hω) →
      (memStage U₁ (pt_succ hω (pt_zero hω)) x1 ξ ↔
       memStage U₂ (pt_succ hω (pt_zero hω)) y1 ξ) := by
    intro ξ hξ
    have hξ0 : ξ = pt_zero hω := by
      apply Subtype.ext
      apply le_antisymm
      · exact Order.le_of_lt_succ hξ
      · exact bot_le
    subst hξ0
    have h1_mem : memStage U₁ (pt_succ hω (pt_zero hω)) x1 (pt_zero hω) := by
      rw [memStage_of_const_eval U₁ hξ x1 (D k) (fun _ => rfl)]
      exact h1D
    have h2_mem : memStage U₂ (pt_succ hω (pt_zero hω)) y1 (pt_zero hω) := by
      unfold memStage
      rw [if_pos hξ]
      have hins_eq : insert (pt_zero hω) s0 = s0 :=
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _)
      have hset : {ys : Fin (insert (pt_zero hω) s0).card → Ω |
          ys (insertIdx s0 (pt_zero hω)) ∈
            F.eval (.insertSeed i0 (.depthAtom k)) (ys ∘ insertEmb s0 (pt_zero hω))} = Set.univ := by
        ext ys
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        change ys (insertIdx s0 (pt_zero hω)) ∈
          evalDep envDep (.insertSeed i0 (.depthAtom k)) (ys ∘ insertEmb s0 (pt_zero hω))
        rw [evalDep_insertSeed]
        simp only [Function.comp_apply]
        have hidx_eq : insertIdx s0 (pt_zero hω) = insertEmb s0 (pt_zero hω) i0 := by
          have : Subsingleton (Fin (insert (pt_zero hω) s0).card) := by
            rw [hins_eq, hs0_card]; infer_instance
          exact Subsingleton.elim _ _
        rw [← hidx_eq]
        exact Set.mem_insert _ _
      rw [hset]
      exact prodMem_univ U₂ _
    exact iff_of_true h1_mem h2_mem
  have hmeas_iff := hag x1 y1 hext
  have hx1_meas : stageMeasure U₁ (pt_succ hω (pt_zero hω)) x1 := by
    rw [stageMeasure_of_const_eval U₁ x1 (D k) (fun _ => rfl)]
    exact h1D
  have hy1_meas : ¬ stageMeasure U₂ (pt_succ hω (pt_zero hω)) y1 := by
    unfold stageMeasure
    have hset : {xs : Fin s0.card → Ω | F.eval (.insertSeed i0 (.depthAtom k)) xs ∈ U₂.U} = ∅ := by
      ext xs
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      change evalDep envDep (.insertSeed i0 (.depthAtom k)) xs ∉ U₂.U
      rw [evalDep_insertSeed]
      exact insert_notMem_of_notMem U₂ h2D _
    rw [hset]
    exact prodMem_empty U₂ _
  exact hy1_meas (hmeas_iff.mp hx1_meas)

/-- **Terminating coiteration at countable stage `2 ≤ γ < ω₁`** for any pair `(U₁, U₂)`
    separated by canonical finite depth `depth k U₁ ∧ ¬ depth k U₂` under `ofDepDepthTest`. -/
theorem depDepthTest_terminates_ge_two {μ : Type 0} [Countable μ]
    (envDep : μ → DepMeasureName Ω) {U₁ U₂ : NormalMeasure Ω} {k : ℕ}
    (h1 : depth k U₁) (h2 : ¬ depth k U₂) :
    let hω := aleph1_isRegular_and_uncountable.{0}.2
    let F := SmallPredFamily.ofDepDepthTest envDep
    ∃ γ : Pt (Cardinal.aleph.{0} 1),
      pt_succ hω (pt_succ hω (pt_zero hω)) ≤ γ ∧
      ¬ StageAgreed U₁ F U₂ F (pt_zero hω) ∧
      ¬ StageAgreed U₁ F U₂ F (pt_succ hω (pt_zero hω)) ∧
      StageAgreed U₁ F U₂ F γ := by
  have hω := aleph1_isRegular_and_uncountable.{0}.2
  let F := SmallPredFamily.ofDepDepthTest envDep
  have hcnt : ∀ n : ℕ, Countable (F.Carrier n) := fun _ => depTestExpr_countable
  obtain ⟨γ, hγ⟩ := coiter_terminates_countable U₁ F hcnt U₂ F hcnt
  have hnot0 := depDepthTest_not_agreed_zero hω envDep h1 h2
  have hnot1 := depDepthTest_not_agreed_one hω envDep h1 h2
  have hne0 : γ ≠ pt_zero hω := fun h => hnot0 (h ▸ hγ)
  have hne1 : γ ≠ pt_succ hω (pt_zero hω) := fun h => hnot1 (h ▸ hγ)
  have hgt0 : pt_zero hω < γ := lt_of_le_of_ne (Subtype.mk_le_mk.mpr bot_le) hne0.symm
  have hge1 : pt_succ hω (pt_zero hω) ≤ γ := pt_succ_le_of_lt hω hgt0
  have hgt1 : pt_succ hω (pt_zero hω) < γ := lt_of_le_of_ne hge1 hne1.symm
  exact ⟨γ, pt_succ_le_of_lt hω hgt1, hnot0, hnot1, hγ⟩

/-- **Canonical Mitchell-pair coiteration without an ad-hoc separating subset**:
    given `W ◁ U` (witnessed by `w`) where `W` has exact finite Mitchell depth `d`
    (`depth d W ∧ ¬ depth (d + 1) W`), the canonical seed-dependent finite-depth family
    `F := SmallPredFamily.ofDepDepthTest (μ := Unit) (fun _ => w)` disagrees at both
    stage `0` and stage `1` (using `D (d + 1)` and `insertSeed 0 (D (d + 1))` on nonempty
    support `{0}`) and terminates at a countable stage `2 ≤ γ < ω₁`. -/
theorem mitchell_finite_depth_coiter_ge_two {W U : NormalMeasure Ω} {w : DepMeasureName Ω}
    {d : ℕ} (hrep : RepresentedBy W U w) (hWd : depth d W) (hWnot : ¬ depth (d + 1) W) :
    let hω := aleph1_isRegular_and_uncountable.{0}.2
    let F := SmallPredFamily.ofDepDepthTest (μ := Unit) (fun _ => w)
    ∃ γ : Pt (Cardinal.aleph.{0} 1),
      pt_succ hω (pt_succ hω (pt_zero hω)) ≤ γ ∧
      ¬ StageAgreed U F W F (pt_zero hω) ∧
      ¬ StageAgreed U F W F (pt_succ hω (pt_zero hω)) ∧
      StageAgreed U F W F γ :=
  depDepthTest_terminates_ge_two (k := d + 1) (fun _ : Unit => w) ⟨W, ⟨w, hrep⟩, hWd⟩ hWnot

end StageTransportAndCoiteration

end LogicUnity.CrossRepo.MeasureFiniteDepthTransport

#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.preimage_D_orderIso
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.depth_transportNormalMeasure
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.restrictTo_D
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.canonical_depth_separation
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.mem_pullback_D_iff
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.pullback_D_mem_iff
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.pullback_comp_D_mem_iff
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.restrictTo_evalExpr_D
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.evalExpr_D_pull_atom_mem_iff
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.memLift_evalExpr_D_pull_seed
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.restrictTo_evalDep
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.pullback_gtSeed_inter
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.pullback_insertSeed
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.depTestExpr_countable
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.stageMeasure_emb_iff
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.memStage_emb_of_lt
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.memStage_emb_crit_iff_stageMeasure
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.gtSeed_depth_nonempty_support
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.pull_gtSeed_depth_nonempty_support
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.depDepthTest_not_agreed_zero
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.depDepthTest_not_agreed_one
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.depDepthTest_terminates_ge_two
#print axioms LogicUnity.CrossRepo.MeasureFiniteDepthTransport.mitchell_finite_depth_coiter_ge_two
