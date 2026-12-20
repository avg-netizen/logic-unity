import LogicUnity.CrossRepo.JointPinsWellorderCarry

/-!
# All table positions embed strictly between two critical orbit points

Use any rooted model over X + ω. For each table position over X, take
the least probe value among its representations at the common high
cap. It lies strictly between the first and second images of the
critical point of the empty root. The construction bounds the whole
position order at once, including its unbounded names.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


variable {s : Finset (X ⊕ₗ ℕ) → B.A} (v : Roots B s)
local notation "SX" => (Position (D:=Dₛ) zₛ X)

def offers (B : EmbeddingAlgebra α) (s : Finset (X ⊕ₗ ℕ) → B.A) (x : SX) : Set α :=
  {b | ∃ (p : State X) (n : ℕ) (a : B.A),
    (levels (D:=Dₛ) zₛ X).put p.1 p.2 = x ∧
    Carries L B s p n a ∧ probe B (s ∅) a = b}

include v

theorem offered (x : SX) : (offers L B s x).Nonempty := by
  obtain ⟨F,i,rfl⟩ := (levels (D:=Dₛ) zₛ X).full x
  obtain ⟨n,a,h,_⟩ := carries_exists L v (F,i)
  exact ⟨_,(F,i),n,a,rfl,h,rfl⟩

noncomputable def offerRank (v : Roots B s) (x : SX) : α :=
  wellFounded_lt.min _ (offered L v x)

theorem offer_mem (x : SX) : offerRank L v x ∈ offers L B s x :=
  wellFounded_lt.min_mem _ _

theorem offer_interval (x : SX) :
    offerRank L v x ∈ Set.Ioo (kappa B (s ∅) 1) (kappa B (s ∅) 2) := by
  constructor
  · obtain ⟨p,n,a,_,h,e⟩ := offer_mem L v x
    obtain ⟨d,l,g⟩ := h.depth L
    exact (probe_above L v g (Nat.zero_lt_of_lt l)).trans_eq e
  obtain ⟨F,i,rfl⟩ := (levels (D:=Dₛ) zₛ X).full x
  obtain ⟨n,a,h,l⟩ := carries_exists L v (F,i)
  have e : probe B (s ∅) a ∈ offers L B s ((levels (D:=Dₛ) zₛ X).put F i) :=
    ⟨(F,i),n,a,rfl,h,rfl⟩
  exact lt_of_le_of_lt (wellFounded_lt.min_le e) l

theorem offer_increasing : StrictMono (offerRank L v) := by
  intro x y l
  obtain ⟨p,n,a,py,h,e⟩ := offer_mem L v y
  obtain ⟨F,i,rfl⟩ := (levels (D:=Dₛ) zₛ X).full x
  rw [←py,level_lt] at l
  obtain ⟨m,c,g,d⟩ := h.down L v l
  have t : probe B (s ∅) c ∈ offers L B s ((levels (D:=Dₛ) zₛ X).put F i) :=
    ⟨_,m,c,(level_eq _ _ _ _ _).mpr (twin_grow _ _ _),g,rfl⟩
  exact lt_of_le_of_lt (wellFounded_lt.min_le t) (d.trans_eq e)

noncomputable def into_interval (v : Roots B s) :
    SX ↪o Set.Ioo (kappa B (s ∅) 1) (kappa B (s ∅) 2) :=
  OrderEmbedding.ofStrictMono (fun x => ⟨offerRank L v x,offer_interval L v x⟩)
    (fun _ _ h => offer_increasing L v h)

omit v

local notation "CX" => (Position (D:=initial L) (root L) (X ⊕ₗ ℕ))
noncomputable def pin (X : Type) [LinearOrder X] (i : ℕ) : Position (D:=initial L) (root L) (X ⊕ₗ ℕ) :=
  (levels (D:=initial L) (root L) (X ⊕ₗ ℕ)).put ∅ (sig L (uL i))

theorem pin_value [WellFoundedLT CX] (i : ℕ) :
    kappa (algebra (D:=initial L) (X ⊕ₗ ℕ) (root L))
      (factor (D:=initial L) (root L) ∅) i = pin L X i := by
  rw [address L,gamma_factor,RealizeQiLeast.initial_gamma]
  rfl

theorem embedded_in_band [WellFoundedLT CX] :
    Nonempty (SX ↪o Set.Ioo (pin L X 1) (pin L X 2)) := by
  rw [←pin_value,←pin_value]
  exact ⟨into_interval L (factors _)⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.offer_increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.into_interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.embedded_in_band
