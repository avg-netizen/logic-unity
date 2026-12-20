import LogicUnity.CrossRepo.BOPathIntervalBareBounds

/-!
# Assembly with internal answers at the selected cuts only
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

variable (t : Available)

def Respect (x y : O) := ∀ k, x ≤ start t (k+1) → y ≤ start t (k+1)

noncomputable def blocks (A : ℕ → ImageSys O)
    (w : ∀ i, BoundedAt (A i) (width t i)) : Blocks where
  base := start t
  inc := start_strict t
  systems := A
  rule := Respect t
  accepts_lt := fun h _ k=>h.le.trans k
  available := by
    intro i xs top l d F e
    obtain ⟨f,q,k⟩ := w i _ _ _ d _ e
    refine ⟨f,?_,k⟩
    intro y v g
    rw [start] at g
    have r := q _ v ((strict _).le_iff_le.mp g)
    have u : up (start t i) (f y) ≤ start t (i+1) := by
      rw [start]
      exact (strict _).monotone r
    refine ⟨u,fun j s=>u.trans ((start_strict t).monotone ?_)⟩
    exact (start_strict t).lt_iff_lt.mp ((above _ top).trans_le s)

def Local (T : ImageSys O) (b : O) := ∀ n, ∃ x<b, Fits T n x

theorem assemble : ∃ T : ImageSys O,
    Supported T (stage t) ∧ Answers T.Fact (Respect t) ∧ ∀ n, Fits T n (start t (n+1)) := by
  choose A p using fits_width t
  let B := blocks t A (fun i=>(p i).1)
  refine ⟨B.joined,?_,B.reflect,?_⟩
  · rintro xs l ⟨i,w,_⟩ x m
    exact (w x m).2.trans_lt (start_lt t (i+1))
  · intro n
    obtain ⟨v,d,w⟩ := (p n).2
    have e : up (B.base n) (v (Fin.last n)) ≤ start t (n+1) := by
      rw [start]
      exact (strict _).monotone w
    refine ⟨?_,_,B.display n d e,e⟩
    intro xs top l h F u
    obtain ⟨f,q,k⟩ := B.reflect _ _ _ h _ u
    exact ⟨f,fun y m=>q y m n,k⟩

theorem attained : ∃ T, Local T (stage t) ∧ Supported T (stage t) := by
  obtain ⟨T,p,_,h⟩ := assemble t
  exact ⟨T,fun n=>⟨_,start_lt t _,h n⟩,p⟩

theorem least : IsLeast {b : O | 1<b ∧ IsPrincipal (·+·) b ∧ ∃ T, Local T b} (stage t) := by
  obtain ⟨T,h,_⟩ := attained t
  refine ⟨⟨above_one t,principal t,T,h⟩,?_⟩
  rintro b ⟨e,p,U,w⟩
  apply stage_le t p e
  intro i
  obtain ⟨x,s,r⟩ := w i
  exact (width_le t r).trans_lt s
end Bare


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.blocks
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.assemble
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.attained
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.least
