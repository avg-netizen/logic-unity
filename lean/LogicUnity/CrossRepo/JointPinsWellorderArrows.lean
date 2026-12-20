import LogicUnity.CrossRepo.JointPinsWellorderCriterion

/-!
# The covering condition can be stated on arrows alone

In the forward direction restrict the points to the range of the
critical-point map. In the reverse direction singleton roots in the
canonical model also cover the arrow sort.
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

/-- Countably many arrows at a time have a common left divisor g
whose application square is J. -/
def DividesCountably (B : EmbeddingAlgebra α) (J : B.A) : Prop :=
  ∀ S : Set B.A, S.Countable → ∃ g, B.app g g = J ∧ S ⊆ Set.range (B.app g)

namespace DividesCountably

def restrict (B : EmbeddingAlgebra α) : EmbeddingAlgebra (Set.range B.crit) where
  A := B.A
  app := B.app
  act := fun a p => ⟨B.act a p.val,by
    obtain ⟨b,h⟩ := p.prop
    exact ⟨B.app a b,(B.crit_app a b).trans (congrArg (B.act a) h)⟩⟩
  crit := fun a => ⟨B.crit a,a,rfl⟩
  ld := B.ld
  act_strictMono := fun a _ _ h => B.act_strictMono a h
  crit_lt := B.crit_lt
  crit_fix := fun a _ h => Subtype.ext (B.crit_fix a _ h)
  crit_app := fun a b => Subtype.ext (B.crit_app a b)
  act_app := fun a b _ => Subtype.ext (B.act_app a b _)

theorem cover (h : DividesCountably B J) : RootCover (restrict B) J := by
  intro S small
  haveI : Countable S := small.to_subtype
  choose a t using fun x : S => x.val.prop
  obtain ⟨g,r,u⟩ := h (Set.range a) (Set.countable_range a)
  refine ⟨g,r,?_⟩
  intro x p
  obtain ⟨b,e⟩ := u (Set.mem_range_self (f:=a) (⟨x,p⟩ : S))
  refine ⟨(restrict B).crit b,Subtype.ext ?_⟩
  exact (B.crit_app g b).symm.trans ((congrArg B.crit e).trans (t _))

theorem critical (h : DividesCountably B J) : Critical := h.cover.critical

variable (z)
variable [WellFoundedLT (Position z X)]

theorem preimage (w : ∀ y ∈ F, y < x) (a : D.A) :
    (algebra X z).app (factor z {x}) ((arrows z X).put (insert x F) a) =
      (arrows z X).put F a := by
  rw [(factors z).singleton_word w,word_factor]
  change app z _ _ = _
  rw [app_put,← max_pos w]
  exact jump_put (maps z) (max_fresh w) _

theorem ofLimit (bound : ∀ S : Set X, S.Countable → ∃ x, ∀ y ∈ S, y < x) :
    DividesCountably (algebra X z) (factor z ∅) := by
  intro S small
  haveI : Countable S := small.to_subtype
  choose F a rep using fun p : S => (arrows z X).full p.val
  obtain ⟨x,h⟩ := bound (⋃ p : S, (F p : Set X))
    (Set.countable_iUnion (fun p => (F p).countable_toSet))
  refine ⟨factor z {x},(factors z).singleton_square x,?_⟩
  intro b t
  let p : S := ⟨b,t⟩
  have w : ∀ y ∈ F p, y < x :=
    fun y u => h y (Set.mem_iUnion.mpr ⟨p,u⟩)
  exact ⟨_,(preimage z w (a p)).trans (rep p)⟩

end DividesCountably

theorem critical_divides : Critical ↔
    ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
      (B : EmbeddingAlgebra.{0,0} α) (J : B.A), DividesCountably B J := by
  constructor
  · rintro ⟨L,h⟩
    let D := initial L
    let j : D.A := root L
    let X := FirstUncountable
    haveI : WellFoundedLT (Position (D:=D) j X) := (precise j).mpr (from_countable _ h X)
    exact ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,
      DividesCountably.ofLimit j RootCover.bound⟩
  rintro ⟨α,l,w,B,J,c⟩
  exact c.critical

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.DividesCountably.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.DividesCountably.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.DividesCountably.ofLimit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_divides
