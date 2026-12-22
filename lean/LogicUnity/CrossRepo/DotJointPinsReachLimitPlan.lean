import LogicUnity.CrossRepo.DotJointPinsReachLimitKeeper
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d q t δ u v k l c : Ω}
variable {F G : Finset Ω} {f : Ω → Ω} {s' : Ω}

structure Compatible (d a u : Ω) : Prop where
  le : a ≤ u
  reach : Reach a u
  inherit : ∀ b, PinnedFrom d b a → PinnedFrom d b u

theorem Compatible.refl (d a : Ω) : Compatible d a a :=
  ⟨le_rfl,reach_refl _,fun _ => id⟩

theorem Compatible.trans (A : Compatible d a b) (B : Compatible d b u) :
    Compatible d a u :=
  ⟨A.le.trans B.le,reach_trans A.reach B.reach,fun _ T => B.inherit _ (A.inherit _ T)⟩

include hreg in
theorem Compatible.origin (P : PinnedFrom d a u) : Compatible d a u :=
  ⟨P.lt.le,P.reach,fun _ X => pinned_trans hreg X P⟩

def NeedsPin (d u a : Ω) := PinnedFrom d a u ∨ a = u ∧ ReachCofinal u u

def OriginMoves (d u : Ω) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ a ∈ F, NeedsPin d u a → a ≤ f a ∧ (a < f a → PinnedFrom d a (f a))

theorem Compatible.needs_of_noncofinal (A : Compatible d a u) (N : ¬ReachCofinal a a) :
    NeedsPin d a b → NeedsPin d u b := by
  rintro (P|⟨rfl,H⟩)
  · exact .inl (A.inherit _ P)
  exact (N H).elim

include hreg in
theorem needs_of_proper_origin (P : PinnedFrom d a u) :
    NeedsPin d a b → NeedsPin d u b := by
  rintro (H|⟨rfl,_⟩)
  · exact .inl (pinned_trans hreg H P)
  exact .inl P

theorem control_marked (A : Compatible d a u)
    (R : SourceRow (o) d a t δ)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (s : i < n) (B : y i ≤ t) (Y : Reach u (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (M : SourceMark d u n x y) :
    Marked (Response n x y E E) (y n) a a := by
  rcases A.le.eq_or_lt with rfl|h
  · exact M.here
  obtain ⟨H,_⟩ := (R e V s (h.le.trans (reach_le Y)) B (reach_trans A.reach Y) Md).resolve_right (by
    rintro ⟨_,_,b,g,P,N⟩
    exact N (M.prior _ (P.trim hreg (g.trans_lt h) Y)))
  exact H.here

/-- The selected controls are finite; the represented ancestor family
need not be. All added test points are at or below the protected step. -/
def RowsAtImages (z d u t δ : Ω) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ a ∈ F, NeedsPin d u a → SourceRow z d (f a) t δ

structure RepairPacket (z d u k l c t δ : Ω) (F : Finset Ω) where
  test : Finset Ω
  guard : Finset Ω
  contains : F ⊆ test
  guard_mem : guard ⊆ test
  test_range : ∀ a ∈ test, a ∈ F ∨ a ≤ k
  guard_sound : ∀ a ∈ guard, Compatible d a u ∧ AnyMotion z d a
  preserve : ∀ ⦃s f⦄, PosCopy s d test f → (∀ a ∈ test, f a ≤ l) → f d = d →
    (∀ a ∈ guard, a ≤ f a) → OriginMoves d u test f → RowsAtImages z d u t δ test f →
    ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → On F n x y → y n < c →
      E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y)

def RepairPlans (z d u k l c t δ : Ω) :=
  ∀ F : Finset Ω, (∀ a ∈ F, a ≤ l) → Nonempty (RepairPacket z d u k l c t δ F)

#print axioms control_marked
end LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
