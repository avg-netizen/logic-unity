import LogicUnity.CrossRepo.RealizePairAlgebra
import LogicUnity.CrossRepo.RealizeQiUniversality

/-!
# Exact strength of an extension with locally finite critical points

The converse permits arbitrary embeddings of the target well-order.
Only the forward construction reindexes slots.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {p j k r : ℕ → ℕ}

local notation "s" => seed (M:=U)
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech
universe w
open AppDyadicCritical RealizeLaverLists RealizeClosedShifts
variable {P : IterUlt U → Y} {E : EmbeddingAlgebra.{v,w} Y} {a : E.A}

def LocallyFinite (S : Set Y) := ∀ y, (S ∩ Set.Iio y).Finite

omit [WellFoundedLT Y] in
theorem finite_range {f : ℕ → Y} (m : StrictMono f) :
    LocallyFinite (Set.range f) ↔ ∀ y, ∃ n, y < f n := by
  constructor
  · intro h y
    by_contra! z
    have a := Set.infinite_range_of_injective m.injective
    apply a
    refine (h y).subset ?_
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨n,rfl⟩,(m (Nat.lt_succ_self n)).trans_le (z _)⟩
  · intro h y
    obtain ⟨n,l⟩ := h y
    refine ((Set.finite_Iio n).image f).subset ?_
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,m.lt_iff_lt.mp (lt_trans hi l),rfl⟩

omit [WellFoundedLT Ω] in
theorem seed_cofinal (U : NormalMeasure Ω) (x : IterUlt U) :
    ∃ i, x < seed (M:=U) i := by
  exact Quotient.inductionOn x fun b => ⟨_,arity_le_lt_seed U b.fn⟩

theorem Representation.finite (D : Representation U Y) (B : EmbeddingAlgebra.{0,w} ℕ) :
    LocallyFinite (Set.range (D.onAlgebra B).crit) := by
  have q : LocallyFinite (Set.range (D.into ∘ seed (M:=U))) := by
    rw [finite_range (D.incl.mono.comp (seed_strictMono U))]
    intro y
    obtain ⟨x,l⟩ := D.cofinal y
    obtain ⟨i,b⟩ := seed_cofinal U x
    exact ⟨i,l.trans (D.incl.mono b)⟩
  intro y
  refine (q y).subset ?_
  rintro _ ⟨⟨a,rfl⟩,l⟩
  exact ⟨⟨B.crit a,rfl⟩,l⟩

namespace Extension
variable (h : Extension P (E.act a) (E.act (E.app a a)) (E.act (E.app (E.app a a) a)))
include h

theorem orbit (n : ℕ) : kappa E a n = P (s n) := by
  induction n with
  | zero =>
    change E.crit a = P (s 0)
    refine le_antisymm (le_of_not_gt fun l => ?_) (le_of_not_gt fun l => ?_)
    · exact h.jMove.moves.ne (E.crit_fix a _ l).symm
    exact (E.crit_lt a).ne (h.jMove.fix _ l).symm
  | succ n ih =>
    rw [kappa,ih,h.oldJ,up,shift_seed]

theorem test : FTotal ↔ ∀ y, ∃ n, y < gamma E a n := by
  rw [cofinal_iff E a]
  refine ⟨fun z y => ?_,fun z k => z _⟩
  obtain ⟨x,l⟩ := h.cofinal y
  obtain ⟨i,b⟩ := seed_cofinal U x
  obtain ⟨n,e⟩ := z i
  rw [h.orbit] at e
  exact ⟨n,l.trans ((h.incl.mono b).trans e)⟩

theorem local_iff : FTotal ↔ LocallyFinite (Set.range (E.crit ∘ term E a)) := by
  have q := (finite_range (strict E a)).trans h.test.symm
  constructor
  · intro f
    rw [critical_image E a (leveled_of_F f)]
    exact q.mpr f
  · intro z
    apply q.mp
    intro y
    refine (z y).subset ?_
    rintro _ ⟨⟨n,rfl⟩,l⟩
    exact ⟨⟨shiftWord (2^n-1),rfl⟩,l⟩

end Extension

/-- The generated points alone suffice in the reverse direction. -/
def SparseExtension (U : NormalMeasure Ω) (Y : Type v) [LinearOrder Y] [WellFoundedLT Y] :=
  ∃ (B : EmbeddingAlgebra.{v,0} Y) (j : B.A) (Q : IterUlt U → Y),
    Extension Q (B.act j) (B.act (B.app j j)) (B.act (B.app (B.app j j) j)) ∧
    LocallyFinite (Set.range (B.crit ∘ term B j))

/-- Full application and composition on actual functions, and control of
all critical points as well as the restriction of the third map. -/
def FullExtension (U : NormalMeasure Ω) (Y : Type v) [LinearOrder Y] [WellFoundedLT Y] :=
  ∃ (B : EmbeddingAlgebra.{v,0} Y) (C : ComposeLaws B) (j : B.A) (Q : IterUlt U → Y),
    Extension Q (B.act j) (B.act (B.app j j)) (B.act (B.app (B.app j j) j)) ∧
    LocallyFinite (Set.range B.crit) ∧ Laver B C ∧ Function.Injective B.act ∧
    (∀ b, Elementary (B.act b) ∧ MoverI (B.act b) (B.crit b)) ∧
    (∀ d e, B.act (term B j d) = B.act (term B j e) ↔ LDEq d e) ∧
    (∀ x y, B.act (B.app (B.app j j) j) (Q x) = Q y ↔ ∃ z, x = kMap U z ∧ y = kMap U (up U z))

theorem FullExtension.sparse (w : FullExtension U Y) : SparseExtension U Y := by
  obtain ⟨B,C,j,Q,h,z,_⟩ := w
  exact ⟨B,j,Q,h,fun y => (z y).subset (fun _ h => ⟨(Set.range_comp_subset_range ..) h.1,h.2⟩)⟩

theorem SparseExtension.forces (w : SparseExtension U Y) : FTotal := by
  obtain ⟨B,j,Q,h,z⟩ := w
  exact h.local_iff.mpr z

namespace Representation
variable (D : Representation U Y)
include D

theorem full (f : FTotal) : FullExtension U Y := by
  let H := leveled_of_F f
  let B := system H
  let A := D.onAlgebra B
  let C := D.onComposition B (compositions H)
  let j : A.A := gen H
  have inj : Function.Injective A.act :=
    fun b c e => Subtype.ext ((D.eq_iff B b c).mp e)
  have law := RealizeQiUniversality.laws H
  exact ⟨A,C,j,D.observe B j,D.model B j,D.finite B,
    ⟨law.assoc,law.left,law.right,law.braid⟩,inj,
    fun b => ⟨D.el _,D.movers B b⟩,fun d e => inj.eq_iff.trans (free A j H d e),
    D.graph_app B j⟩

theorem strength : FullExtension U Y ↔ FTotal :=
  ⟨fun h => h.sparse.forces,D.full⟩

theorem weak_strength : SparseExtension U Y ↔ FTotal :=
  ⟨SparseExtension.forces,fun f => (D.full f).sparse⟩

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.finite_range
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.orbit
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.test
#print axioms LogicUnity.CrossRepo.RealizePair.Extension.local_iff
#print axioms LogicUnity.CrossRepo.RealizePair.SparseExtension.forces
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.full
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.strength
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.weak_strength
