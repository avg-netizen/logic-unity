import LogicUnity.CrossRepo.JointPinsWellorderTower

/-!
# The ω criterion is first-order in the two-sorted algebra

There is no prescribed tower in the criterion. It suffices that one
arrow J has enough square roots that each arrow, individually, is
left divisible by one of them.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

variable (L : Leveled)
local notation "D₀" => (initial L)
local notation "j₀" => (root L)
local notation "chain" => (series (D:=D₀) j₀ (· + 0))

namespace SelfTower
variable {r : ℕ → B.A} (h : SelfTower B r)
include h

theorem gamma_step (n i : ℕ) :
    gamma B (r (n+1)) (chain n i) = gamma B (r n) i := by
  have u := h.carry n (shiftWord (2^i-1))
  change gamma B (r n) i = B.act _ (gamma B (r (n+1)) i) at u
  rw [Full.moves L,←read_critical] at u
  exact u.symm

theorem later {m n : ℕ} (v : m ≤ n) (i : ℕ) :
    gamma B (r n) (RealizeOrderLimit.advance chain m i n) = gamma B (r m) i := by
  induction n, v using Nat.le_induction with
  | base => rw [RealizeOrderLimit.advance_before _ _ _ le_rfl]
  | succ n l ih => rw [RealizeOrderLimit.advance_step _ _ _ l,h.gamma_step L,ih]

theorem omega : WellFounded (Less (X:=ℕ) (D:=D₀) j₀) := by
  rw [first _ 0]
  refine Subrelation.wf ?_ (InvImage.wf (fun x : ℕ × ℕ => gamma B (r x.1) x.2) wellFounded_lt)
  rintro ⟨n,j⟩ ⟨m,i⟩ ⟨l,u⟩
  exact ((strict B (r n)) u).trans_eq (h.later L l i)

end SelfTower

def DividesFinite (B : EmbeddingAlgebra α) (J : B.A) :=
  ∀ S : Finset B.A, ∃ g, B.app g g = J ∧ ∀ a ∈ S, ∃ b, B.app g b = a

theorem DividesFinite.one (h : DividesFinite B J) : DividesOne B J := by
  intro a
  obtain ⟨g,e,t⟩ := h {a}
  obtain ⟨b,v⟩ := t a (Finset.mem_singleton_self _)
  exact ⟨g,b,e,v⟩

theorem DividesFinite.first (z : D.A) [WellFoundedLT (Position z ℕ)] :
    DividesFinite (algebra ℕ z) (factor z ∅) := by
  intro S
  choose F a rep using fun p : (algebra ℕ z).A => (arrows z ℕ).full p
  let x := (S.biUnion F).sup id + 1
  refine ⟨factor z {x},(factors z).singleton_square x,?_⟩
  intro b t
  have w : ∀ y ∈ F b, y < x := fun y u =>
    Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_biUnion.mpr ⟨b,t,u⟩))
  exact ⟨_,(DividesCountably.preimage z w (a b)).trans (rep b)⟩

def OneRoot : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), DividesOne B J

def FiniteRoots : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), DividesFinite B J

def FirstCritical : Prop := ∃ L : Leveled,
  WellFounded (Less (X:=ℕ) (D:=initial L) (root L))

theorem first_of_single (h : OneRoot) : FirstCritical := by
  obtain ⟨α,l,w,B,J,d⟩ := h
  obtain ⟨r,_,v⟩ := d.tower
  exact ⟨leveled_of_F v.total,v.omega _⟩

theorem finite_of_first (h : FirstCritical) : FiniteRoots := by
  obtain ⟨L,u⟩ := h
  haveI : WellFoundedLT (Position (D:=initial L) (root L) ℕ) := (precise _).mpr u
  exact ⟨Position (D:=initial L) (root L) ℕ,inferInstance,inferInstance,
    algebra ℕ (root L),factor (root L) ∅,DividesFinite.first (root L)⟩

theorem single_of_finite (h : FiniteRoots) : OneRoot := by
  obtain ⟨α,l,w,B,J,d⟩ := h
  exact ⟨α,l,w,B,J,d.one⟩

theorem first_one : FirstCritical ↔ OneRoot :=
  ⟨fun h => single_of_finite (finite_of_first h),first_of_single⟩

theorem first_finite : FirstCritical ↔ FiniteRoots :=
  ⟨finite_of_first,fun h => first_of_single (single_of_finite h)⟩

theorem first_all_bands :
    OneRoot ↔ ∃ L : Leveled, ∀ b,
      AppMovingCapWF.BandWF (canonicalAlgebra L) AppDyadicOutputBound.generator b :=
  first_one.symm.trans (exists_congr first_bands)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.SelfTower.omega
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.DividesFinite.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.first_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.first_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.first_all_bands
