import LogicUnity.CrossRepo.RoadmapAudit3

namespace LogicUnity.CrossRepo.DotMeasureDepthNaturality
open Classical
open SubtleOmega MeasureDependentMitchell

universe v

/-- No new elements appear below a point in the image. -/
def InitialImage {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ] (f : Ω ↪o Λ) : Prop :=
  ∀ x : Ω, ∀ y : Λ, y<f x → ∃ z : Ω,f z=y

noncomputable def lowerIso {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ]
    (f : Ω ↪o Λ) (init : InitialImage f) (x : Ω) :
    Set.Iio x ≃o Set.Iio (f x) := by
  let h (y : Set.Iio x) : Set.Iio (f x) := ⟨f y.1,f.strictMono y.2⟩
  have hij : Function.Bijective h := by
    constructor
    · intro a b eq; exact Subtype.ext (f.injective (congrArg Subtype.val eq))
    · intro y
      obtain ⟨z,e⟩ := init x y.1 y.2
      have zx : z<x := f.lt_iff_lt.1 (by rw [e]; exact y.2)
      exact ⟨⟨z,zx⟩,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective h hij,fun {a b}=>f.le_iff_le⟩

@[simp] theorem lowerIso_val {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ]
    (f : Ω ↪o Λ) (init : InitialImage f) (x : Ω) (z : Set.Iio x) :
    ((lowerIso f init x z):Λ)=f z.1 := rfl

/-- Canonical finite-depth sets are absolute under initial embeddings of
well-orders, even before applying a normal measure. -/
theorem preimage_D_initial (n : ℕ) :
    ∀ {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ] (f : Ω ↪o Λ),
      InitialImage f → f ⁻¹' (D (Ω:=Λ) n) = D (Ω:=Ω) n := by
  induction n with
  | zero =>
    intro Ω Λ _ _ f init
    rfl
  | succ n ih =>
    intro Ω Λ _ _ f init
    ext x
    change (∃ N : NormalMeasure (Set.Iio (f x)), restrictTo (D n) (f x)∈N.U) ↔
      (∃ M : NormalMeasure (Set.Iio x), restrictTo (D n) x∈M.U)
    let e := lowerIso f init x
    have E : e ⁻¹' (restrictTo (D n) (f x)) = restrictTo (D n) x := by
      ext y
      change f y.val∈D n ↔ y.val∈D n
      rw [←ih f init]
      rfl
    have Ei : e.symm ⁻¹' (restrictTo (D n) x) = restrictTo (D n) (f x) := by
      ext y
      have H := Set.ext_iff.mp E (e.symm y)
      change e (e.symm y)∈restrictTo (D n) (f x) ↔ e.symm y∈restrictTo (D n) x at H
      rw [e.apply_symm_apply] at H
      exact H.symm
    constructor
    · rintro ⟨N,hN⟩
      exact ⟨transportNormalMeasure e.symm N,
        (mem_transportNormalMeasure_iff e.symm N _).2 (Ei.symm ▸ hN)⟩
    · rintro ⟨M,hM⟩
      exact ⟨transportNormalMeasure e M,
        (mem_transportNormalMeasure_iff e M _).2 (E.symm ▸ hM)⟩

theorem restrict_D {Ω : Type v} [LinearOrder Ω] (ξ : Ω) (n : ℕ) :
    restrictTo (D n) ξ = D (Ω:=Set.Iio ξ) n := by
  let f : Set.Iio ξ ↪o Ω := ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
  exact preimage_D_initial n f (fun x y hy=>⟨⟨y,hy.trans x.2⟩,rfl⟩)

def fence {Ω : Type v} [LinearOrder Ω] {k : ℕ} (xs : Fin k→Ω) : Set Ω :=
  {x | ∀ i, xs i<x}

/-- An actual support parameter is retained after a local pullback iff it
lies below the point. Both directions are checked, including points at
or below a support coordinate where the local section is empty. -/
theorem pullback_cut {Ω : Type v} [LinearOrder Ω] {k : ℕ} (xs : Fin k→Ω)
    (w : DepMeasureName Ω) (A : Set Ω) :
    pullback w (A ∩ fence xs) = pullback w A ∩ fence xs := by
  ext x
  constructor
  · rintro ⟨hx,hU⟩
    refine ⟨⟨hx,Filter.mem_of_superset hU (restrictTo_mono Set.inter_subset_left x)⟩,?_⟩
    intro i
    by_contra! bad
    have emp : restrictTo (A ∩ fence xs) x=∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro z hz
      exact (bad.trans_lt (hz.2 i)).not_ge z.2.le
    rw [emp] at hU
    exact (w.localM x hx).U.empty_notMem hU
  · rintro ⟨⟨hx,hU⟩,hf⟩
    refine ⟨hx,?_⟩
    rw [restrictTo_inter]
    apply (w.localM x hx).U.inter_mem hU
    have hh : (⋂ i ∈ (Finset.univ : Finset (Fin k)),
        Set.Ioi (⟨xs i,hf i⟩:Set.Iio x))∈(w.localM x hx).U :=
      (Filter.biInter_finset_mem _).2 fun i _ => (w.localM x hx).tail ⟨xs i,hf i⟩
    exact Filter.mem_of_superset hh (fun z hz i=>Set.mem_iInter₂.mp hz i (Finset.mem_univ _))

/-- Exact reading of a pulled, seed-guarded canonical atom. -/
theorem pulled_depth_atom {Ω : Type v} [LinearOrder Ω] {k : ℕ} (xs : Fin k→Ω)
    (w : DepMeasureName Ω) (n : ℕ) (x : Ω) :
    x∈pullback w (D n ∩ fence xs) ↔
      x∈fence xs ∧ ∃ hx : x∈w.dom, depth n (w.localM x hx) := by
  rw [pullback_cut]
  constructor
  · rintro ⟨⟨hx,hD⟩,hf⟩
    rw [restrict_D] at hD
    exact ⟨hf,hx,(finite_depth n _).1 hD⟩
  · rintro ⟨hf,hx,dep⟩
    refine ⟨⟨hx,?_⟩,hf⟩
    rw [restrict_D]
    exact (finite_depth n _).2 dep

def envDepth {Ω : Type v} [LinearOrder Ω] {k : ℕ} (xs : Fin k→Ω) : ℕ⊕Unit → Set Ω
  | .inl n => D n
  | .inr _ => fence xs

theorem restrict_guarded_expr {Ω : Type v} [LinearOrder Ω] {k : ℕ} {μ : Type}
    (ξ : Ω) (xs : Fin k→Set.Iio ξ) (env : μ→DepMeasureName Ω)
    (e : TestExpr (ℕ⊕Unit) μ) :
    restrictTo (evalExpr (envDepth (fun i=>(xs i).val)) env e) ξ =
      evalExpr (envDepth xs) (fun m=>restrictDepName (env m) ξ) e := by
  induction e with
  | atom a => cases a with
    | inl n => exact restrict_D ξ n
    | inr _ => rfl
  | top => rfl
  | neg e ih => simp only [evalExpr_neg,restrictTo_compl,ih]
  | inter a b ia ib => simp only [evalExpr_inter,restrictTo_inter,ia,ib]
  | pull m e ih => rw [evalExpr_pull,evalExpr_pull,←pullback_restrictDepName,ih]

#print axioms preimage_D_initial
#print axioms pulled_depth_atom
#print axioms restrict_guarded_expr
end LogicUnity.CrossRepo.DotMeasureDepthNaturality
