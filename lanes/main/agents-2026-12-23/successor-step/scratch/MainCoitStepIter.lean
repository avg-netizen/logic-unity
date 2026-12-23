import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepSucc

/-!
# The iterates are the iterated ultrapowers of (L_δ[V], ∈, V)

`siter_isIter`: W is a linear order. **The structures M_a = iterate along {i : i < a}, a ∈ W, with the maps given by the inclusions, form an
iterated ultrapower of (L_δ[V], ∈, V)** in the sense of `IsIter`: the start, the successor steps and the limit steps.
`siter_iterOf`: M_I is the iterated ultrapower of length I. `iterOf_iff`: for a well-order I, N is an iterated ultrapower of
(L_δ[V], ∈, V) of length I iff N is isomorphic to M_I.

`iterated_ultrapower`: δ is ample, V is a normal measure on κ for L_δ[V], θ is regular, uncountable and larger than the cardinal of δ. A well-founded
iterated ultrapower of (L_δ[V], ∈, V) of length θ is isomorphic to (L_E[C_θ], ∈, C_θ) for an ample E > θ. `iterated_compare`: the comparison
of two structures. `iterated_ofZ`: for a normal measure on all subsets of κ the iterated ultrapower is well-founded.

`map_sigma`: the maps M_I → M_J keep the truth of ∃y φ(y, x) for bounded φ, in both directions.

`iterate_small` and `iterate_delta` are from audit 27.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-! ### The limit step -/

section Limit
variable {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

/-- An element of M_J is in the image of M_I if its coordinates are. -/
theorem map_range {n : ℕ} (F : SName c V J) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → J) (hf : SFun V f) (e : F.1 = fun s => f (s ∘ a))
    (h : ∀ i, ∃ k, σ k = a i) : ∃ x, SIter.map hE H hσ x = SIter.cl hE H F := by
  choose b hb using h
  refine ⟨SIter.cl hE H ⟨fun s => f (s ∘ b), n, f, b, hf, rfl⟩, (cl_eq hE H).mpr (ae_of_forall _ fun s => ?_)⟩
  change f ((s ∘ σ) ∘ b) = F.1 s
  rw [e]
  exact congrArg f (funext fun i => congrArg s (hb i))

/-- An isomorphism of the orders gives an isomorphism of the iterates. -/
theorem iso_of_surj (hs : Function.Surjective σ) : ∃ i : Iso (siterS hE H I) (siterS hE H J), ∀ x, i.e x = SIter.map hE H hσ x :=
  ⟨⟨Equiv.ofBijective (SIter.map hE H hσ) ⟨map_inj hE H hσ, fun p => by
    obtain ⟨F, rfl⟩ := exists_cl hE H p
    obtain ⟨n, f, a, hf, e⟩ := F.2
    exact map_range hE H hσ F f a hf e fun i => hs _⟩, fun x y => (map_mem hE H hσ x y).symm, fun x => (map_big hE H hσ x).symm⟩, fun _ => rfl⟩

end Limit

/-! ### The iteration -/

variable (c V) in
/-- κ as an element of L_δ[V]. -/
noncomputable def kapL (hE : Ample (typeLT A)) : (levS A V).M := ⟨(place c).toZFSet, lev_kap (c := c) hE⟩

variable (W : Type u) [LinearOrder W]

variable {W} in
theorem incl_mono {a b : W} (h : a ≤ b) : StrictMono fun i : Iio a => (⟨i.1, lt_of_lt_of_le i.2 h⟩ : Iio b) := fun _ _ k => k

/-- **The structures M_a along the initial parts of W**, with the maps given by the inclusions and with the points κ_a. -/
noncomputable def siterD : IterData (levS A V) W where
  S a := siterS hE H (Iio a)
  map h := SIter.map hE H (incl_mono h)
  j₀ a := SIter.cst hE H (Iio a)
  pt {a b} h := SIter.pt hE H (⟨a, h.lt⟩ : Iio b)

/-- **The iterates are an iterated ultrapower of (L_δ[V], ∈, V).** -/
theorem siter_isIter : IsIter (kapL c V hE) (siterD hE H W) where
  map_refl a x := by obtain ⟨F, rfl⟩ := exists_cl hE H x; rfl
  map_trans h k x := by obtain ⟨F, rfl⟩ := exists_cl hE H x; rfl
  map_j₀ h x := rfl
  zero a h := by
    have : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩
    exact ⟨cst_bijective hE H (Iio a), fun x y => (cst_mem hE H x y).symm, fun x => (cst_big hE H x).symm⟩
  succ {a b} h := by
    obtain ⟨ev, k, -⟩ := siter_succ hE H (I := Iio a) (J := Iio b) (σ := fun i => ⟨i.1, i.2.trans h.lt⟩) (fun _ _ k => k) (l := ⟨a, h.lt⟩)
      (fun i => i.2) fun j => by
        rcases (not_lt.mp fun k => h.2 k j.2 : j.1 ≤ a).eq_or_lt with e | l
        · exact .inl (Subtype.ext e)
        · exact .inr ⟨⟨j.1, l⟩, rfl⟩
    exact ⟨ev, k⟩
  lim_onto b mn sc z := by
    obtain ⟨a₀, h₀⟩ := not_isMin_iff.mp mn
    obtain ⟨F, rfl⟩ := exists_cl hE H z
    obtain ⟨n, f, a, hf, e⟩ := F.2
    have bd : ∀ {n : ℕ} (a : Fin n → Iio b), ∃ d < b, ∀ i, (a i).1 < d := by
      intro n a
      induction n with
      | zero => exact ⟨a₀, h₀, fun i => i.elim0⟩
      | succ n ih =>
        obtain ⟨d, h1, h2⟩ := ih fun i => a i.castSucc
        obtain ⟨d', h3, h4⟩ : ∃ d', (a (Fin.last n)).1 < d' ∧ d' < b := by
          by_contra k; push Not at k
          exact sc _ ⟨(a (Fin.last n)).2, fun x hx => not_lt.mpr (k x hx)⟩
        exact ⟨max d d', max_lt h1 h4, Fin.forall_fin_succ'.mpr ⟨fun i => (h2 i).trans_le (le_max_left _ _), h3.trans_le (le_max_right _ _)⟩⟩
    obtain ⟨d, h1, h2⟩ := bd a
    obtain ⟨x, hx⟩ := map_range hE H (σ := fun i : Iio d => (⟨i.1, i.2.trans h1⟩ : Iio b)) (fun _ _ k => k) F f a hf e fun i => ⟨⟨(a i).1, h2 i⟩, rfl⟩
    exact ⟨d, h1, x, hx⟩
  lim_eq b mn sc a h x y := ⟨fun k => ⟨a, le_rfl, h, congrArg _ (map_inj hE H (incl_mono h.le) k)⟩,
    fun ⟨d, h1, h2, k⟩ => congrArg _ (map_inj hE H (incl_mono h1) k)⟩
  lim_mem b mn sc a h x y := (map_mem hE H (incl_mono h.le) x y).trans
    ⟨fun k => ⟨a, le_rfl, h, (map_mem hE H (incl_mono le_rfl) x y).mpr k⟩, fun ⟨d, h1, h2, k⟩ => (map_mem hE H (incl_mono h1) x y).mp k⟩
  lim_big b mn sc a h x := (map_big hE H (incl_mono h.le) x).trans
    ⟨fun k => ⟨a, le_rfl, h, (map_big hE H (incl_mono le_rfl) x).mpr k⟩, fun ⟨d, h1, h2, k⟩ => (map_big hE H (incl_mono h1) x).mp k⟩

/-- **M_I is the iterated ultrapower of (L_δ[V], ∈, V) of length I.** -/
theorem siter_iterOf : IterOf (kapL c V hE) W (siterS hE H W) := by
  obtain ⟨i, -⟩ := iso_of_surj hE H (I := W) (J := Iio (⊤ : WithTop W)) (σ := fun i => ⟨(i : WithTop W), WithTop.coe_lt_top i⟩)
    (fun _ _ k => WithTop.coe_lt_coe.mpr k) fun j => by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨siterD hE H (WithTop W), siter_isIter hE H _, ⟨i.symm⟩⟩

/-- **Characterization.** For a well-order W. -/
theorem iterOf_iff [WellFoundedLT W] (N : Str.{u+1}) : IterOf (kapL c V hE) W N ↔ Nonempty (Iso (siterS hE H W) N) :=
  ⟨fun h => (siter_iterOf hE H W).unique h, fun ⟨i⟩ => (siter_iterOf hE H W).iso i⟩

/-! ### Σ₁-formulas -/

section Sigma
variable {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

/-- Each element of M_I is an element of the image of an element of L_δ[V]. -/
theorem cst_cofinal (p : SIter hE H I) : ∃ B, SIter.mem hE H I p (SIter.cst hE H I B) := by
  obtain ⟨F, rfl⟩ := exists_cl hE H p
  obtain ⟨n, f, a, hf, e⟩ := F.2
  obtain ⟨d, hd⟩ := hf.bounded ((normalAt_iff hE).mp H).1 hE
  obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := place d) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨⟨B, lev_mono (LE.succ_lt (typein_lt_type _ d)).le hB⟩, ?_⟩
  change Lg hE H I {s | F.1 s ∈ B}
  exact ae_of_forall _ fun s => (kB _).mpr ⟨by rw [e]; exact hd _, trivial⟩

/-- **The maps are Σ₁-elementary.** φ is a bounded formula. -/
theorem map_sigma {n : ℕ} (φ : Fm (n+1)) (x : Fin n → SIter hE H I) :
    (∃ y, φ.Sat (siterS hE H J) (Fin.snoc (fun i => SIter.map hE H hσ (x i)) y : Fin (n+1) → SIter hE H J)) ↔
      ∃ y, φ.Sat (siterS hE H I) (Fin.snoc x y : Fin (n+1) → SIter hE H I) := by
  have sn (y) : (fun i => SIter.map hE H hσ ((Fin.snoc x y : Fin (n+1) → SIter hE H I) i)) =
      (Fin.snoc (fun i => SIter.map hE H hσ (x i)) (SIter.map hE H hσ y) : Fin (n+1) → SIter hE H J) := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨B, hB⟩ := cst_cofinal hE H y
    have hφ : Bd.{u+1} (n+1) fun S x => φ.Sat S x := ⟨φ, fun _ _ => Iff.rfl⟩
    have hQ : Bd.{u+1} (n+1) fun S x => ∃ y, S.E y (x (Fin.last n)) ∧ φ.Sat S (Fin.snoc (fun i => x i.castSucc) y : Fin (n+1) → S.M) :=
      Bd.ex ⟨_, fun _ _ => rfl⟩ (hφ.sub_snoc (fun i => ⟨i.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)
    have k := map_bd hE H hσ hQ (Fin.snoc x (SIter.cst hE H I B) : Fin (n+1) → SIter hE H I)
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at k
    obtain ⟨z, -, hz⟩ := k.mp ⟨y, hB, hy⟩
    exact ⟨z, hz⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, by rw [← sn]; exact (map_sat hE H hσ φ _).mpr hy⟩

end Sigma

/-! ### The iterated ultrapower of length θ -/

/-- The structure (L_E[V], ∈, V). -/
def levZ (V : Set ZFSet.{u}) (E : Ordinal.{u}) : Str.{u+1} := ⟨Lev V E, fun x y => x.1 ∈ y.1, fun x => x.1 ∈ V⟩

/-- `set_iterate` with the number of the functions of the structure only, and with θ < E. -/
theorem iterate_small {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    (small : (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).size < θ) (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  have hV := ((normalAt_iff hE).mp H).1
  let m := ((normalAt_iff hE).mp H).2
  let hδ := hE.limC (pos_type c)
  have := wf_ord hE H (Stage θ) wf
  refine ⟨typeLT ((innerShort hδ m).Iter (Stage θ)), iter_ample hE m r h small, inner_long hδ m (Stage θ),
    (jc_kappa hδ m h small).symm.trans_lt (typein_lt_type _ _), ?_⟩
  choose y hy using fun F : SName c V (Stage θ) => exists_den hV hE m (θ := θ) F.2
  have eqv (F F' : SName c V (Stage θ)) : (sset hE H (Stage θ)).r F F' ↔ y F = y F' :=
    (den_bin hV hE m r h small 2 F.2 F'.2 (hy F) (hy F')).symm
  let f : SIter hE H (Stage θ) → Lev (clubZ θ) (typeLT ((innerShort hδ m).Iter (Stage θ))) := fun p =>
    Quotient.liftOn p (fun F => ⟨y F, lev_clubs θ _ ▸ (den_onto hV hE m r h small _).mp ⟨F.1, F.2, hy F⟩⟩) fun F F' k => Subtype.ext ((eqv F F').mp k)
  have bij : Function.Bijective f := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun F F' k => ?_
      exact Quotient.sound ((eqv F F').mpr (congrArg Subtype.val k))
    · rintro ⟨x, hx⟩
      obtain ⟨F, hF, k⟩ := (den_onto hV hE m r h small x).mpr (by rwa [lev_clubs])
      exact ⟨Quotient.mk _ ⟨F, hF⟩, Subtype.ext (den_unique hV hE m r h small (hy ⟨F, hF⟩) k)⟩
  refine ⟨Equiv.ofBijective f bij, fun p q => ?_, fun p => ?_⟩
  · refine Quotient.inductionOn₂ p q fun F F' => ?_
    exact (den_bin hV hE m r h small 0 F.2 F'.2 (hy F) (hy F')).symm
  · refine Quotient.inductionOn p fun F => ?_
    exact (den_pred hV hE m r h small F.2 (hy F)).symm

/-- So θ above the cardinal of δ is enough. -/
theorem iterate_delta {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e :=
  iterate_small hE H r h (inner_size _ _ h hA) wf

theorem Str.Iso.wf {S T : Str.{v}} (i : Iso S T) (h : WellFounded T.E) : WellFounded S.E :=
  Subrelation.wf (fun k => (i.mem _ _).mp k) (InvImage.wf i.e h)

include H in
/-- **Theorem.** δ is ample, V is a normal measure on κ for the sets and functions in L_δ[V], θ is regular and uncountable, |δ| < θ, N is an
iterated ultrapower of (L_δ[V], ∈, V) of length θ and well-founded. Then N is isomorphic to (L_E[C_θ], ∈, C_θ) for some ample E > θ, E ≥ δ, where
C_θ is the family of the subsets of θ that contain a club. -/
theorem iterated_ultrapower {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) {N : Str.{u+1}}
    (hN : IterOf (kapL c V hE) (Stage θ) N) (wf : WellFounded N.E) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ Nonempty (Iso N (levZ (clubZ θ) E)) := by
  obtain ⟨i⟩ := (iterOf_iff hE H (Stage θ) N).mp hN
  obtain ⟨E, h1, h2, h3, e, k⟩ := iterate_delta hE H r h hA (i.wf wf)
  exact ⟨E, h1, h2, h3, ⟨i.symm.trans ⟨e, k.mem, k.big⟩⟩⟩

/-- An iterated ultrapower exists for each length; for a normal measure on all subsets of κ it is well-founded. -/
theorem iterated_ofZ (U : SubtleOmega.NormalMeasure (Iio c)) (W : Type u) [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}}
    (hN : IterOf (kapL c (ofZ U) hE) W N) : WellFounded N.E := by
  obtain ⟨i⟩ := (iterOf_iff hE (normalAt_ofZ U (typeLT A)) W N).mp hN
  refine i.symm.wf (siter_wf_of_common hE _ _ fun G hG => ?_)
  choose Y h1 _ h3 using hG
  have : (⋂ n, Y n) ∈ U.U := U.countable Y fun n => (mem_ofZ U (Y n)).mp (h3 n)
  exact (U.U.nonempty_of_mem this).mono (iInter_mono h1)

end Main

/-! ### Comparison -/

/-- j is an isomorphism of S with a part of T that is closed under elements. -/
structure Str.Init {S T : Str.{v}} (j : S.M → T.M) : Prop where
  inj : Function.Injective j
  mem : ∀ x y, S.E x y ↔ T.E (j x) (j y)
  big : ∀ x, S.P x ↔ T.P (j x)
  initial : ∀ x y, T.E y (j x) → ∃ x', j x' = y

theorem levZ_init (V : Set ZFSet.{u}) {E E' : Ordinal.{u}} (l : E ≤ E') :
    Str.Init (S := levZ V E) (T := levZ V E') fun x => ⟨x.1, lev_mono l x.2⟩ where
  inj _ _ e := Subtype.ext (congrArg (fun z : Lev V E' => z.1) e)
  mem _ _ := Iff.rfl
  big _ := Iff.rfl
  initial x y h := ⟨⟨y.1, lev_transitive E _ x.2 _ h⟩, rfl⟩

theorem Str.Init.comp {S T S' T' : Str.{v}} {j : S.M → T.M} (h : Str.Init j) (i : Iso S' S) (k : Iso T T') : Str.Init (S := S') (T := T') fun x => k.e (j (i.e x)) where
  inj := k.e.injective.comp (h.inj.comp i.e.injective)
  mem x y := (i.mem x y).trans ((h.mem _ _).trans (k.mem _ _))
  big x := (i.big x).trans ((h.big _).trans (k.big _))
  initial x y hy := by
    obtain ⟨y, rfl⟩ := k.e.surjective y
    obtain ⟨x', rfl⟩ := h.initial _ y ((k.mem _ _).mpr hy)
    exact ⟨i.e.symm x', by rw [i.e.apply_symm_apply]⟩

/-- **Comparison.** (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V') with δ, δ' ample and one normal measure each; θ is regular, uncountable and larger than |δ| and
|δ'|; N and N' are iterated ultrapowers of length θ of the two structures and well-founded. Then one of N, N' is isomorphic to an initial part of the
other. -/
theorem iterated_compare {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A))
    (H : NormalAt V (place c) (typeLT A)) {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B))
    (H' : NormalAt V' (place c') (typeLT B)) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) {N N' : Str.{u+1}}
    (hN : IterOf (kapL c V hE) (Stage θ) N) (hN' : IterOf (kapL c' V' hE') (Stage θ) N') (wf : WellFounded N.E) (wf' : WellFounded N'.E) :
    (∃ j : N.M → N'.M, Str.Init j) ∨ ∃ j : N'.M → N.M, Str.Init j := by
  obtain ⟨E, -, -, -, ⟨i⟩⟩ := iterated_ultrapower hE H r h hA hN wf
  obtain ⟨E', -, -, -, ⟨i'⟩⟩ := iterated_ultrapower hE' H' r h hB hN' wf'
  rcases le_total E E' with l | l
  · exact .inl ⟨_, (levZ_init (clubZ θ) l).comp i i'.symm⟩
  · exact .inr ⟨_, (levZ_init (clubZ θ) l).comp i' i.symm⟩

end LogicUnity.CrossRepo.MainCoitPart
