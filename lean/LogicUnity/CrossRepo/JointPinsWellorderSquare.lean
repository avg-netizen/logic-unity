import LogicUnity.CrossRepo.JointPinsWellorderOne

/-!
# Square roots whose point ranges cover every countable set

Suppose every countable collection of points is in the range of one
application-square root of J. No relation among the roots is required.
The inverse of such a root shortens any purported descent in the
self-application limit. Once the descent starts at stage zero, its
first point strictly decreases under shortening.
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

/-- No cofinality, faithfulness, composition or term hypotheses. -/
def RootCover (B : EmbeddingAlgebra α) (J : B.A) : Prop :=
  ∀ S : Set α, S.Countable → ∃ g : B.A, B.app g g = J ∧ S ⊆ Set.range (B.act g)

namespace RootCover
local notation "f" => fun i => B.act (uWord B J i)

theorem successor (r : B.app g g = J) (i : ℕ) : uWord B J i = uWord B g (i+1) := by
  rw [←r,←u_eval,term_left,u_eval]
  rfl

theorem interchange (r : B.app g g = J) (i : ℕ) (a : α) :
    f (i+1) (B.act g a) = B.act g (f i a) := by
  have m : uWord B J (i+1) = B.app g (uWord B J i) := by
    rw [successor r (i+1),successor r i]
    rfl
  dsimp only
  rw [m,B.act_app]

theorem common (r : B.app g g = J) {a : α} (u : a ∈ Set.range (B.act g)) :
    f 0 a = B.act g a := by
  obtain ⟨b,rfl⟩ := u
  change B.act J _ = _
  rw [←r,B.act_app]

def Bad (B : EmbeddingAlgebra α) (J : B.A) (m : ℕ) (p : ℕ → α) : Prop :=
  ∀ n, p (n+1) < B.act (uWord B J (m+n)) (p n)

variable (c : RootCover B J)
include c

theorem lift_sequence (p : ℕ → α) :
    ∃ (g : B.A) (q : ℕ → α), B.app g g = J ∧ ∀ n, B.act g (q n) = p n := by
  obtain ⟨g,r,h⟩ := c (Set.range p) (Set.countable_range p)
  choose q t using fun n => h (Set.mem_range_self n)
  exact ⟨g,q,r,t⟩

theorem earlier {p : ℕ → α} {m : ℕ} (b : Bad B J (m+1) p) :
    ∃ q, Bad B J m q := by
  obtain ⟨g,q,r,h⟩ := c.lift_sequence p
  refine ⟨q,fun n => (B.act_strictMono g).lt_iff_lt.mp ?_⟩
  have u := b n
  rw [Nat.add_right_comm m 1 n] at u
  rwa [← interchange r (m+n),h,h]

theorem shorten {p : ℕ → α} (b : Bad B J 0 p) :
    ∃ q, Bad B J 0 q ∧ q 0 < p 0 := by
  obtain ⟨g,q,r,h⟩ := c.lift_sequence p
  refine ⟨fun n => q (n+1),fun n => (B.act_strictMono g).lt_iff_lt.mp ?_,
    (B.act_strictMono g).lt_iff_lt.mp ?_⟩
  · rw [← interchange r (0+n),h,h]
    exact b (n+1)
  rw [h,← common r ⟨q 0,h 0⟩]
  exact b 0

theorem noBad (m : ℕ) (p : ℕ → α) : ¬ Bad B J m p := by
  induction m generalizing p with
  | zero =>
    suffices ∀ a : α, ∀ q, q 0 = a → ¬ Bad B J 0 q from this (p 0) p rfl
    intro a
    induction a using (wellFounded_lt (α:=α)).induction with
    | h a ih =>
      rintro q rfl b
      obtain ⟨t,m,l⟩ := c.shorten b
      exact ih _ l t rfl m
  | succ m ih =>
    intro b
    obtain ⟨q,u⟩ := c.earlier b
    exact ih _ u

end RootCover

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.interchange
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.earlier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.shorten
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.noBad
