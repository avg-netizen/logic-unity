import LogicUnity.CrossRepo.RealizeIntervalRecurrence

/-!
# An extension in the ground signature

Track the old measure, original pair and exact restriction of the third
map. Neither local finiteness nor any prescribed slot implementation
is part of the existence question.
-/

namespace LogicUnity.CrossRepo.RealizeIntervals

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w
open RealizePair RealizeGround AppDyadicCritical RealizeClosedShifts
open TriplesMeasureSeeds (IterUlt shift)
open AlgebraBetweenSeedObstruction (kMap)
open JointPins (up)
open ImageMover (MoverI)

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {S : ℕ → NormalMeasure Ω} {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (e : Y ≃o Ult S)

def ModelAt (p : ℕ) : Prop :=
  ∃ (E : EmbeddingAlgebra.{v,0} Y) (j : E.A), Compatible e E ∧ E.crit j = mark e p

def FullAt (U : NormalMeasure Ω) (p : ℕ) : Prop :=
  ∃ (B : EmbeddingAlgebra.{v,0} Y) (C : ComposeLaws B) (j : B.A) (Q : IterUlt U → Y),
    Compatible e B ∧ B.crit j = mark e p ∧
    Commutes (uniform U ℕ) S (e ∘ Q ∘ (prefixIso U).symm) ∧
    Extension Q (B.act j) (B.act (B.app j j)) (B.act (B.app (B.app j j) j)) ∧
    Laver B C ∧ Function.Injective B.act ∧
    (∀ b, Elementary (B.act b) ∧ MoverI (B.act b) (B.crit b)) ∧
    (∀ d r, B.act (term B j d) = B.act (term B j r) ↔ LDEq d r) ∧
    (∀ x y, B.act (B.app (B.app j j) j) (Q x) = Q y ↔ ∃ z, x = kMap U z ∧ y = kMap U (up U z))

variable {e} {p : ℕ}

omit [WellFoundedLT Ω] in
theorem ModelAt.necessary (h : ModelAt e p) : FTotal ∧ RecursAt S p := by
  obtain ⟨E,j,c,t⟩ := h
  have r : c.slot j = p := (increasing e).injective ((c.point j).trans t)
  have m : StrictMono (c.run j) := c.down.act_strictMono j
  have u : c.slot j < c.run j (c.slot j) := c.down.crit_lt j
  rw [r] at u
  exact ⟨omega_forces c.down j,from_step m u (c.labels j)⟩

theorem FullAt.model (h : FullAt e U p) : ModelAt e p := by
  obtain ⟨B,_,j,_,c,t,_⟩ := h
  exact ⟨B,j,c,t⟩

theorem FullAt.label (h : FullAt e U p) : S p = U := by
  obtain ⟨B,_,j,Q,_,t,a,b,_⟩ := h
  have l : B.crit j = Q (TriplesMeasureSeeds.seed 0) := b.orbit 0
  apply a.label (i:=0) (j:=p)
  rw [←prefix_seed,Function.comp_apply,Function.comp_apply,OrderIso.symm_apply_apply,←l,t,
    mark,OrderIso.apply_symm_apply]

theorem FullAt.original (h : FullAt e U p) : FullExtension U Y := by
  obtain ⟨B,C,j,Q,c,_,_,r,l,m,w,z,d⟩ := h
  exact ⟨B,C,j,Q,r,sparse e B c,l,m,w,z,d⟩

theorem generator_zero (H : Leveled) : (system H).crit (gen H) = 0 :=
  RealizeQiUniversality.slot_gamma H 0

theorem construct (D : Representation U Y) (read : RealizeHull.Reads D e)
    (agrees : ∀ (A : EmbeddingAlgebra.{0,0} ℕ), Compatible e (D.onAlgebra A))
    (origin : D.into (TriplesMeasureSeeds.seed 0) = mark e p) (f : FTotal) : FullAt e U p := by
  let H := leveled_of_F f
  let B := system H
  let A := D.onAlgebra B
  let C := D.onComposition B (compositions H)
  let j : A.A := gen H
  have inj : Function.Injective A.act :=
    fun b c m => Subtype.ext ((D.eq_iff B b c).mp m)
  have law := RealizeQiUniversality.laws H
  have t : A.crit j = mark e p := by
    change D.into (TriplesMeasureSeeds.seed ((system H).crit (gen H))) = _
    rwa [generator_zero]
  exact ⟨A,C,j,D.observe B j,agrees B,t,RealizeHull.through read (kappa_strictMono B j),
    D.model B j,⟨law.assoc,law.left,law.right,law.braid⟩,inj,
    fun b => ⟨D.el _,D.movers B b⟩,fun d r => inj.eq_iff.trans (free A j H d r),
    D.graph_app B j⟩

end LogicUnity.CrossRepo.RealizeIntervals

#print axioms LogicUnity.CrossRepo.RealizeIntervals.ModelAt.necessary
#print axioms LogicUnity.CrossRepo.RealizeIntervals.FullAt.model
#print axioms LogicUnity.CrossRepo.RealizeIntervals.FullAt.label
#print axioms LogicUnity.CrossRepo.RealizeIntervals.FullAt.original
#print axioms LogicUnity.CrossRepo.RealizeIntervals.construct
