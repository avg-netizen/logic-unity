import LogicUnity.CrossRepo.BOPathIntervalOffsets

/-!
# One internally reflecting image system attains the optimal common height
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}

open Projection (calls rank_le_calls)
open JointPinsFullDemandReduction
open SubtleOmega (imageSystem)

variable {v : Fin (n+1) → O} {s : ℕ}

variable (t : Feasible)

def Common (T : ImageSys O) (a : O) :=
  Inside T.Fact ∧ ∀ n, ∃ v : Fin (n+1) → O, Displays T v ∧ v (Fin.last n)<a

def Supported (T : ImageSys O) (a : O) :=
  ∀ xs l, T.Fact xs l → ∀ x∈xs,x<a

theorem Common.lower (u : Common T a) : minStage t ≤ a := by
  apply Ordinal.iSup_le
  intro k
  obtain ⟨v,w,h⟩ := u.2 k
  exact (min_le t ⟨T,v,u.1,w,rfl⟩).trans h.le

theorem attained : ∃ T, Common T (minStage t) ∧ Supported T (minStage t) := by
  obtain ⟨T,h,b,f⟩ := assemble t
  refine ⟨T,⟨h,?_⟩,b⟩
  intro n
  obtain ⟨v,w,e⟩ := f n
  exact ⟨v,w,e.trans_lt (offset_lt t _)⟩

theorem least_common :
    IsLeast {a : O | ∃ T, Common T a} (minStage t) := by
  obtain ⟨T,h,_⟩ := attained t
  exact ⟨⟨T,h⟩,fun _ ⟨_,u⟩=>u.lower t⟩

theorem Common.certificates (h : Common T a) (w : Valid P) :
    ∃ θ : ℕ → O, Cert T.toSys P θ ∧ ∀ i, θ i < a := by
  obtain ⟨v,p,q⟩ := h.2 (P.length+1)
  exact ⟨_,p.cert w (s:=0) (by omega),fun _=>(p.1.monotone (Fin.le_last _)).trans_lt q⟩

theorem Common.realizes (h : Common T a) : Feasible := by
  intro n
  obtain ⟨v,w,k⟩ := h.2 n
  exact ⟨_,T,v,h.1,w,rfl⟩

theorem common_iff : (∃ T, Common T a ∧ Supported T a) ↔ ∃ t : Feasible, minStage t ≤ a := by
  constructor
  · rintro ⟨_,h,_⟩
    exact ⟨h.realizes,h.lower _⟩
  · rintro ⟨s,l⟩
    obtain ⟨T,⟨u,w⟩,r⟩ := attained s
    exact ⟨T,⟨u,fun i=>(w i).imp fun _ h=>⟨h.1,h.2.trans_le l⟩⟩,
      fun _ _ d _ m=>(r _ _ d _ m).trans_le l⟩


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Common.lower
#print axioms LogicUnity.CrossRepo.BOPath.Interval.attained
#print axioms LogicUnity.CrossRepo.BOPath.Interval.least_common
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Common.certificates
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Common.realizes
#print axioms LogicUnity.CrossRepo.BOPath.Interval.common_iff
