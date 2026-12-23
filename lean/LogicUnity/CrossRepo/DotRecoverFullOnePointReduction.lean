import LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer
import LogicUnity.CrossRepo.DotRecoverFullSuccessorSeed
namespace LogicUnity.CrossRepo.DotRecoverFullOnePointReduction
open Function DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullOneSeedPaths DotRecoverFullStrictSuperposition DotRecoverFullWeakComparisonTransfer
open DotRecoverFullSuccessorSeed DotRecoverFullLargeSeed
variable {K I : Type} {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
variable (S : ClosedAction K α) (T : ClosedAction K β)
variable (one : K) (IdS : S.act.act one=id) (IdT : T.act.act one=id)
variable (Comp : S.comp=T.comp) (App : S.act.app=T.act.app)
variable (N : ℕ→α) (M : ℕ→β) (index : K→ℕ→ℕ)

/-- An elementary seed encoding into successor continuity points,
together with the named-cut anchors needed to transfer bounded paths. -/
structure SeedEncoding (S : ClosedAction K α) (N : ℕ→α) where
  base : α→α
  next : α→α
  base_mono : StrictMono base
  next_mono : StrictMono next
  next_iff : ∀ x y,x<y↔next x≤y
  rise : ∀ x,x<next x
  image : ∀ a x,S.act.act a (base x)=base (S.act.act a x)
  continuous : ∀ a x,lowerImage S.act a (base x)=S.act.act a (base x)
  below : ∀ x n,x<N n→next (base x)≤N n
  reflects_below : ∀ x n,next (base x)≤N n→x<N n

namespace SeedEncoding
variable {S N} (E : SeedEncoding S N)
def seed (x : α) := E.next (E.base x)
theorem seed_mono : StrictMono E.seed := E.next_mono.comp E.base_mono
theorem seed_image (a : K) (x : α) : S.lower.act.act a (E.seed x)=E.seed (S.act.act a x) := by
  unfold seed
  change lowerImage S.act a (E.next (E.base x))=_
  rw [DotRecoverFullLowerAge.lower_successor S E.next E.next_iff E.rise,E.image]
theorem seed_large (x : α) : LargeCut (E.seed x) :=
  large_of_prev (E.rise _) (fun y Y=>le_of_not_gt (fun L=>Y.not_ge ((E.next_iff _ _).mp L)))
theorem seed_pull_order (x : α) (a b c d : K) :
    DotRecoverFullThresholdMonoid.pull S.lower.act a b (E.seed x)<
      DotRecoverFullThresholdMonoid.pull S.lower.act c d (E.seed x) ↔
    S.act.act (S.comp c b) x<S.act.act (S.comp (S.act.app c a) d) x := by
  unfold seed
  rw [successor_pull_lt S E.next E.next_iff E.rise E.next_mono (E.base x)
    (fun b c=>by rw [E.image];exact E.continuous b _)]
  rw [E.image,E.image,E.base_mono.lt_iff_lt]
theorem run_seed (r : Ref K) (x : α) :
    r.run S.lower.act.act (E.seed x)=E.seed (r.run S.act.act x) := by
  cases r with
  | id => rfl
  | act a => exact E.seed_image a x
theorem weak_seed (x : I→α) (w : Comparison K I) :
    Weak S.lower.act.act (E.seed∘x) w↔Weak S.act.act x w := by
  unfold Weak
  change w.left.run S.lower.act.act (E.seed (x w.i))≤w.right.run S.lower.act.act (E.seed (x w.j))↔_
  rw [E.run_seed,E.run_seed,E.seed_mono.le_iff_le]
theorem strict_seed (x : I→α) (w : Comparison K I) :
    Strict S.lower.act.act (E.seed∘x) w↔Strict S.act.act x w := by
  unfold Strict
  change w.left.run S.lower.act.act (E.seed (x w.i))<w.right.run S.lower.act.act (E.seed (x w.j))↔_
  rw [E.run_seed,E.run_seed,E.seed_mono.lt_iff_lt]
end SeedEncoding

/-- Only one original point is matched; no tuple, no weak
thresholds, no inverse images and no arbitrary simple ordinals. -/
def PointAgreement : Prop :=
  ∀ x : α,∃ y : β,
    (∀ a b,S.act.act a x<S.act.act b x↔T.act.act a y<T.act.act b y) ∧
    ∀ a n,S.act.act a x<N n→T.act.act a y<M n

variable (E : SeedEncoding S N) (F : SeedEncoding T M)
include Comp App in
theorem profile_of_point (x : α) (y : β)
    (O : ∀ a b,S.act.act a x<S.act.act b x↔T.act.act a y<T.act.act b y)
    (A : ∀ a n,S.act.act a x<N n→T.act.act a y<M n)
    (SN : ∀ a n,S.act.act a (N n)=N (index a n))
    (TN : ∀ a n,T.act.act a (M n)=M (index a n))
    (MN : StrictMono M) :
    SeedProfile S T (E.seed x) (F.seed y) N M index where
  large_y := F.seed_large y
  pull_order a b c d := by
    rw [E.seed_pull_order,F.seed_pull_order,←Comp,←App]
    exact O _ _
  anchored a n L := by
    rw [E.seed_image] at L
    rw [F.seed_image]
    exact F.below _ _ (A a n (E.reflects_below _ _ L))
  source_names := SN
  target_names := TN
  target_strict := MN

include one IdS IdT Comp App E F in
/-- Reconstruct a complete finite signed comparison pattern from
one-point forward ordering alone, given the seed encoding,
common names, and the independent equivalence of the original
and lower-action finite comparison ages. -/
theorem full_transfer [Countable K] (W L : List (Comparison K I))
    (Sub : ∀ e∈L,e∈W)
    (x : I→α) (X : ∀ w∈W,Weak S.act.act x w) (XL : ∀ w∈L,Strict S.act.act x w)
    (B : ∃ n,∀ i,x i<N n)
    (Agree : PointAgreement S T N M)
    (SN : ∀ a n,S.act.act a (N n)=N (index a n))
    (TN : ∀ a n,T.act.act a (M n)=M (index a n))
    (MN : StrictMono M)
    (Lower : ∀ e : Comparison K I, (∃ y, (∀ w∈W,Weak T.lower.act.act y w) ∧ Strict T.lower.act.act y e)→
      ∃ y,(∀ w∈W,Weak T.act.act y w)∧Strict T.act.act y e)
    (P : Pairing T.act.act)
    (Base : ∃ y,∀ w∈W,Weak T.act.act y w) :
    ∃ y,(∀ w∈W,Weak T.act.act y w)∧∀ e∈L,Strict T.act.act y e := by
  apply P.superpose W L Sub Base
  intro e eL
  apply Lower e
  apply weak_strict_transfer one S T IdS IdT Comp App N M index W e (E.seed∘x)
  · exact fun w wW=>(E.weak_seed x w).mpr (X w wW)
  · exact (E.strict_seed x e).mpr (XL e eL)
  · obtain ⟨n,H⟩:=B
    exact ⟨n,fun i=>E.below _ _ (H i)⟩
  · intro i
    obtain ⟨y,O,A⟩:=Agree (x i)
    exact ⟨F.seed y,profile_of_point S T Comp App N M index E F (x i) y O A SN TN MN⟩

#print axioms profile_of_point
#print axioms full_transfer
end LogicUnity.CrossRepo.DotRecoverFullOnePointReduction
