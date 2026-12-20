import LogicUnity.CrossRepo.JointPinsCardinalGapProper

/-!
# A faithful action and its completely invariant critical suborder

The two actions have isomorphic application and composition
algebras. The entire critical action is the literal restriction
of the faithful entry action. Every critical point is in the
suborder and no outside point can enter under any action.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full (Pattern Frame Solution NativeOn FaithfulOn Matches)
variable {c : Cardinal.{u}} {i : ℕ}

open RealizeDyadicSlots (start start_mono level level_mark move move_start)
open RealizeQiUniversality (realize slot_gamma act_realize crit_realize)
open RealizePair (slots slots_shift range_iff)
variable (L : Leveled)
local notation "J" => RealizeQiUniversality.initial L
local notation "K" => system L
local notation "P" => kappa (RealizeQiUniversality.initial L) (root L)
local notation "lifted" => realize L (gen L) (RealizeQiUniversality.laws L)
variable {f : H → IterUlt M}


structure Nested (H G A : Set I) (B : EmbeddingAlgebra.{u,0} G) (C : ComposeLaws B)
    (z : B.A) (D : EmbeddingAlgebra.{u,0} A) (d : ComposeLaws D) (x : D.A)
    (m : B.A → D.A) : Prop where
  lower : H ⊂ G
  upper : G ⊂ A
  small : Pattern H G B z
  laws : Laver B C
  large : Solution H A D d x
  onto : Function.Bijective m
  root : m z = x
  prod : ∀ a b, m (B.app a b) = D.app (m a) (m b)
  comp : ∀ a b, m (C.comp a b) = d.comp (m a) (m b)
  cut : ∀ a, (B.crit a).val = (D.crit (m a)).val
  agree : ∀ a (y : G), (B.act a y).val = (D.act (m a) (Set.inclusion upper.1 y)).val
  reflects : ∀ a (y : A), (D.act a y).val ∈ G ↔ y.val ∈ G

variable (v : Frame (kappa (system L) (gen L)) H f)

theorem nested (w : PairSlots.Reflect H) :
    let G := Set.range (f ∘ v.act start_mono)
    let A := Set.range f
    ∃ (B : EmbeddingAlgebra.{u,0} G) (C : ComposeLaws B) (z : B.A)
      (D : EmbeddingAlgebra.{u,0} A) (d : ComposeLaws D) (x : D.A)
      (m : B.A → D.A), Nested H G A B C z D d x m := by
  let r := inner L v
  let g := Full.Source.chart r
  let t := Full.Source.chart v
  let B := Full.algebra w.toSeedHull g (core L)
  let C := Full.composition w.toSeedHull g (core L) (rules L)
  let D := Full.algebra w.toSeedHull t K
  let d := Full.composition w.toSeedHull t K (compositions L)
  let z : B.A := gen L
  let x : D.A := gen L
  have j : Function.Injective D.act := Full.injective _ _ _ (fun _ _ e => Subtype.ext e)
  have a : Solution H (Set.range f) D d x :=
    ⟨Full.Source.pattern _ _ v w,Full.laws _ _ _ (RealizeQiUniversality.laws L),j,
      fun b c => j.eq_iff.trans (free D x L b c)⟩
  have u := proper_core L v w
  refine ⟨B,C,z,D,d,x,id,u.1,u.2,Full.Source.pattern _ _ r w,Full.laws _ _ _ (rules_laver L),
    a,Function.bijective_id,rfl,fun _ _ => rfl,fun _ _ => rfl,fun b => ?_,
    fun b y => (inner_act L v b y).symm,invariant L v w⟩
  change f (v.act start_mono (v.point (crit L b))) = f (v.point ((K).crit b))
  rw [v.toSeedHull.act_point,crit_at]

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.nested
