import LogicUnity.CrossRepo.RealizeIntervals

/-!
# One cofinal labelled orbit yields a representation of the old iterate

The old measure is the label of the starting point. It is also the label
of every orbit point. All other measures may vary along the index order.
-/

namespace LogicUnity.CrossRepo.RealizeIntervals

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w
variable {I : Type} [LinearOrder I] {m n : ℕ} {x y : I} {a b : ℕ → ℕ}

open RealizePair
open RealizeGround (Compatible Respects)
open TriplesMeasureSeeds (IterUlt shift)

variable {Ω : Type u} [LinearOrder Ω] {S : I → NormalMeasure Ω} {o : Orbit I}

structure Supply (S : I → NormalMeasure Ω) (o : Orbit I) : Prop where
  same : ∀ i, S (o.step i) = S i
  cofinal : ∀ i, ∃ n, i < o.point n

namespace Supply
variable (h : Supply S o)

include h in
theorem same_point (n : ℕ) : S (o.point n) = S o.first := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Orbit.point,Function.iterate_succ_apply',h.same]
    exact ih

local notation "U" => S o.first

noncomputable def into : IterUlt U → Ult S :=
  emb (uniform U ℕ) S o.increasing h.same_point ∘ prefixIso U

noncomputable def push (a : ℕ → ℕ) (m : StrictMono a) :=
  emb S S (o.strict m) (o.respects h.same a)

theorem axis (i : ℕ) :
    h.into (TriplesMeasureSeeds.seed i) = seed S (o.point i) := by
  rw [into,Function.comp_apply,prefix_seed,emb_seed]

theorem above (y : Ult S) : ∃ x, y < h.into x := by
  obtain ⟨n,d⟩ : ∃ n, ∀ i ∈ support S y, i < o.point n := by
    by_cases a : (support S y).Nonempty
    · obtain ⟨n,z⟩ := h.cofinal ((support S y).max' a)
      exact ⟨n,fun i m => (Finset.le_max' _ _ m).trans_lt z⟩
    exact ⟨0,fun i m => (a ⟨i,m⟩).elim⟩
  exact ⟨_,by rw [h.axis];exact (lt_seed_iff S _ _).mpr d⟩

theorem agree (m : StrictMono a) (x : IterUlt U) :
    h.push a m (h.into x) = h.into (shift U a m x) := by
  let V := uniform U ℕ
  have p : o.move a ∘ o.point = o.point ∘ a := funext (o.moved m)
  rw [into,Function.comp_apply,Function.comp_apply,push,prefix_shift]
  change emb S S _ _ _ = emb V S o.increasing h.same_point (emb V V m (fun _ => rfl) _)
  rw [←emb_comp,←emb_comp]
  congr 2

theorem multiply (m : StrictMono a) (n : StrictMono b) (x : Ult S) :
    h.push a m (h.push b n x) = h.push (a ∘ b) (m.comp n) x := by
  have e : o.move a ∘ o.move b = o.move (a ∘ b) := (funext (o.compose m n)).symm
  unfold push
  rw [←emb_comp]
  congr 2

theorem below (m : StrictMono a) (n : ℕ) (l : ∀ k < n, a k = k) (y : Ult S)
    (b : y < h.into (TriplesMeasureSeeds.seed n)) : h.push a m y = y := by
  rw [h.axis] at b
  exact (fixed_iff S _ _ y).mpr fun _ u => o.fixes a l ((lt_seed_iff S _ _).mp b _ u)

theorem commutes (m : StrictMono a) : Commutes S S (h.push a m) :=
  emb_unary S S (o.strict m) _

variable [WellFoundedLT Ω] [WellFoundedLT I]

noncomputable def representation : Representation U (Ult S) where
  into := h.into
  push := h.push
  incl := by
    haveI : Nonempty I := ⟨o.first⟩
    exact (emb_el (uniform U ℕ) S o.increasing h.same_point).comp (prefix_elementary U)
  cofinal := h.above
  el := by
    haveI : Nonempty I := ⟨o.first⟩
    intro f m
    exact (h.commutes m).elementary
  commute := h.agree
  mul := h.multiply
  low m n := h.below m n

theorem reads : RealizeHull.Reads h.representation (OrderIso.refl (Ult S)) := by
  have p : OrderIso.refl (Ult S) ∘ h.representation.into ∘ (prefixIso U).symm =
      emb (uniform U ℕ) S o.increasing h.same_point := by
    funext x
    change emb (uniform U ℕ) S o.increasing h.same_point (prefixIso U ((prefixIso U).symm x)) = _
    rw [OrderIso.apply_symm_apply]
  unfold RealizeHull.Reads
  rw [p]
  exact emb_unary _ _ _ _

theorem compatible (E : EmbeddingAlgebra.{0,w} ℕ) :
    Compatible (OrderIso.refl (Ult S)) (h.representation.onAlgebra E) :=
  fun a => h.commutes (E.act_strictMono a)

end Supply

end LogicUnity.CrossRepo.RealizeIntervals

#print axioms LogicUnity.CrossRepo.RealizeIntervals.Supply.axis
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Supply.agree
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Supply.multiply
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Supply.representation
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Supply.reads
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Supply.compatible
