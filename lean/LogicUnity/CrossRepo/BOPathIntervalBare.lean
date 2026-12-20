import LogicUnity.CrossRepo.BOPathIntervalCountable

/-!
# Bounded realizations from arbitrary image systems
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

namespace Bare

def Available := ∀ k, ∃ (T : ImageSys O) (v : Fin (k+1) → O), Displays T v

def BoundedAt (T : ImageSys O) (x : O) :=
  Answers T.Fact (fun top y=> top ≤ x → y ≤ x)

def Fits (T : ImageSys O) (k : ℕ) (x : O) :=
  BoundedAt T x ∧ ∃ v : Fin (k+1) → O, Displays T v ∧ v (Fin.last k) ≤ x

theorem available (t : Feasible) : Available := by
  intro k
  obtain ⟨_,T,v,_,d,_⟩ := t k
  exact ⟨T,v,d⟩

theorem from_inside (h : Inside T.Fact) (x : O) : BoundedAt T x := by
  intro xs top l v F e
  obtain ⟨g,s,r⟩ := h _ _ _ v _ e
  exact ⟨g,fun _ m b=>(s _ m).le.trans b,r⟩

open Restriction

theorem compress (d : Displays T v) : ∃ a<ω₁, ∃ U, Fits U n a ∧ Supported U a := by
  obtain ⟨Y,b,w,r⟩ := hull T (fun _ _=>True) (Set.countable_range v)
  obtain ⟨a,t,⟨E⟩⟩ := countable_chart w
  have u (i) : v i∈Y := b (Set.mem_range_self i)
  refine ⟨a,t,image E r (no_limit T),⟨?_,_,display E r (no_limit T) d u,
    (coord E (u (Fin.last n))).le⟩,fun _ _ h=>h.1⟩
  intro xs top l h F e
  obtain ⟨g,s,q⟩ := respond E r (no_limit T) _ _ _ h _ e
  exact ⟨g,fun _ v _=>(s _ v).1.le,q⟩

theorem Fits.first (h : Fits T n x) (t : k≤n) : Fits T k x := by
  obtain ⟨p,v,d,g⟩ := h
  let f : Fin (k+1) → Fin (n+1) := Fin.castLE (Nat.succ_le_succ t)
  exact ⟨p,v ∘ f,d.select (fun _ _ e=>e),(d.1.monotone (Fin.le_last _)).trans g⟩

end Bare


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.available
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.from_inside
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.compress
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.Fits.first
