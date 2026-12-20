import LogicUnity.CrossRepo.JointPinsWellorderLeastExtension

/-!
# The domains before and after each coordinate
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}

open ShiftIteration

variable (z)
local notation "Pt" => Position z X
local notation "E" => earlier (X := X) z
local notation "K" => exposeOld (X := X) z
local notation "T" => canonical z X
local notation "place" => Diagram.put (levels z X)


noncomputable def axes (X : Type) [LinearOrder X] (i : ℕ) : Position z X → Position z X := face z i

def base (X : Type) [LinearOrder X] : Set (Position z X) := Set.range (canonical z X).seed

def through (x : X) : Set Pt := K x '' E x

def domains (X : Type) [LinearOrder X] : Set (Set (Position z X)) :=
  insert (base z X) (Set.range (through (X := X) z))

theorem base_sub (x : X) : base z X ⊆ E x := by
  rintro _ ⟨i,rfl⟩
  exact (T).ready x i

theorem before_closed (x : X) (i : ℕ) {a : Pt} (w : a ∈ E x) : axes z X i a ∈ E x := by
  obtain ⟨F,n,v,rfl⟩ := w
  exact ⟨F,_,v,(face_put z i F n).symm⟩

theorem before_sub (x : X) : E x ⊆ through z x :=
  fun _ v => ⟨_,before_closed z x 0 v,(T).absorb x v⟩

theorem through_sub (l : x < y) : through z x ⊆ E y := by
  rintro _ ⟨a,h,rfl⟩
  exact (T).enter l h

theorem through_mono : Monotone (through (X := X) z) := by
  intro x y l
  rcases l.lt_or_eq with t|rfl
  · exact (through_sub z t).trans (before_sub z y)
  exact le_rfl

theorem first_domain : base z X ∈ domains z X := .inl rfl
theorem last_domain (x : X) : through z x ∈ domains z X := .inr (Set.mem_range_self x)

theorem base_le (S : Set Pt) (s : S ∈ domains z X) : base z X ⊆ S := by
  rcases s with rfl|⟨x,rfl⟩
  · exact Set.Subset.refl _
  exact (base_sub z x).trans (before_sub z x)

theorem split (x : X) (S : Set Pt) (s : S ∈ domains z X) :
    S ⊆ E x ∨ through z x ⊆ S := by
  rcases s with rfl|⟨y,rfl⟩
  · exact .inl (base_sub z x)
  exact (lt_or_ge y x).imp (through_sub z) (fun h => through_mono z h)

theorem nested : Nested (domains z X) := by
  intro S s R r
  rcases s with rfl|⟨x,rfl⟩
  · exact .inl (base_le z R r)
  rcases split z x R r with t|t
  · exact .inr (t.trans (before_sub z x))
  exact .inl t

theorem closed : ∀ S ∈ domains z X, ∀ i a, a ∈ S → axes z X i a ∈ S := by
  rintro S (rfl|⟨x,rfl⟩) i _ h
  · obtain ⟨n,rfl⟩ := h
    exact ⟨_,((T).start i n).symm⟩
  obtain ⟨a,t,rfl⟩ := h
  exact ⟨_,before_closed z x (i+1) t,((T).shift x i t).symm⟩

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.nested
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.closed
