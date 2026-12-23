import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitWf

/-!
# The iterate of (L_δ[V], ∈, V): increasing indices, the start, and a smaller bound on θ

For `lanes/main/stage-3/EXPOSITION.md`. The proofs are those of the check of audit 27.

* `increasing`: each element of the iterate has an expression with increasing indices.
* `start`: the iterate along the empty order is (L_δ[V], ∈, V).
* `iterate_small`: `set_iterate` for θ above the number of those functions κⁿ → κ that have a number below δ; and E is above θ.
  `iterate_delta`: so θ above the size of δ is enough.

The names are in a namespace of their own: other modules may use some of them for other statements.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Page
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- Increasing coordinates are enough: order and repetition of the coordinates give nothing new. -/
theorem increasing (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))
    {I : Type u} [LinearOrder I] {F : (I → Iio c) → ZFSet.{u}} (h : F ∈ SName c V I) :
    ∃ (n : ℕ) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → I), StrictMono a ∧ SFun V f ∧ F = fun s => f (s ∘ a) := by
  classical
  obtain ⟨n, f, a, hf, rfl⟩ := h
  let K := Finset.univ.image a
  let b := K.orderEmbOfFin rfl
  have ex (j : Fin n) : ∃ k, b k = a j := by
    have : a j ∈ Set.range b := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
    exact this
  choose ρ hρ using ex
  refine ⟨K.card, fun s => f (s ∘ ρ), b, b.strictMono, hf.reindex hV hE m ρ, ?_⟩
  funext s
  exact congrArg f (funext fun j => (congrArg s (hρ j)).symm)

variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE in
/-- A constant is a function in L_δ[V]. -/
theorem sfun_const {y : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) : SFun V fun _ : Fin 0 → Iio c => y := by
  have lim : Order.IsSuccLimit (typeLT A) := Closed.limit (hE.closed (pos_type c))
  have t := lev_transitive (V := V) (typeLT A)
  have h0 : otup (pl c (Fin.elim0 : Fin 0 → Iio c)) ∈ Lev V (typeLT A) := ztup_mem lim fun i => i.elim0
  have p := pair_lim lim h0 hy
  refine ⟨{ZFSet.pair (otup (pl c (Fin.elim0 : Fin 0 → Iio c))) y}, ?_, fun z => ?_⟩
  · have := pair_lim lim p p
    refine t _ this _ ?_
    rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
  · rw [ZFSet.mem_singleton]
    constructor
    · rintro rfl; exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩; rw [Subsingleton.elim s Fin.elim0]

/-- **Along the empty order the iterate is (L_δ[V], ∈, V).** -/
theorem start (I : Type u) [LinearOrder I] [IsEmpty I] : ∃ e : Lev V (typeLT A) ≃ SIter hE H I,
    (∀ x y, x.1 ∈ y.1 ↔ SIter.mem hE H I (e x) (e y)) ∧ ∀ x, x.1 ∈ V ↔ SIter.big hE H I (e x) := by
  let g (x : Lev V (typeLT A)) : SName c V I := ⟨fun _ => x.1, 0, fun _ => x.1, Fin.elim0, sfun_const hE x.2, rfl⟩
  have key (P : Prop) : Lg hE H I {_s | P} ↔ P :=
    ⟨fun h => by have := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).neBot; obtain ⟨s, hs⟩ := AE.nonempty (fun _ : I => (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).D) h (fun i => isEmptyElim i); exact hs, fun h => ae_of_forall _ fun _ => h⟩
  have bij : Function.Bijective fun x => (Quotient.mk (sset hE H I) (g x) : SIter hE H I) := by
    constructor
    · intro x y e
      exact Subtype.ext ((key _).mp (Quotient.exact e))
    · intro p
      refine Quotient.inductionOn p fun F => ?_
      obtain ⟨F, n, f, a, hf, rfl⟩ := F
      have hn : n = 0 := by
        by_contra h; exact isEmptyElim (a ⟨0, Nat.pos_of_ne_zero h⟩)
      subst hn
      refine ⟨⟨f Fin.elim0, hf.into _⟩, Quotient.sound (ae_of_forall _ fun s => ?_)⟩
      exact congrArg f (Subsingleton.elim _ _)
  exact ⟨Equiv.ofBijective _ bij, fun x y => (key _).symm, fun x => (key _).symm⟩

/-- **`set_iterate` with the size of the level's own functions**, and with θ < E: the level contains θ, so the club filter counts. -/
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

/-- So θ above the size of δ is enough. -/
theorem iterate_delta {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (wf : WellFounded (SIter.mem hE H (Stage θ))) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e :=
  iterate_small hE H r h (inner_size _ _ h hA) wf

end LogicUnity.CrossRepo.MainCoitPart.Page
