import LogicUnity.CrossRepo.BOPathIntervalDemand

/-!
# Minimum tops over all image systems with internal reflection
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

include t in
theorem Feasible.minimum (k : ℕ) :
    ∃ x, RealizesTop k x ∧ ∀ y, RealizesTop k y → x ≤ y := by
  obtain ⟨x,p,l⟩ := (@wellFounded_lt O _ _).has_min {x : O | RealizesTop k x} (t k)
  exact ⟨x,p,fun y e => not_lt.mp (l y e)⟩

noncomputable def minTop (k : ℕ) := (t.minimum k).choose
noncomputable def minStage := ⨆ k, minTop t k

theorem realizes_min (k : ℕ) : RealizesTop k (minTop t k) := (t.minimum k).choose_spec.1
theorem min_le (r : RealizesTop k x) : minTop t k ≤ x := (t.minimum k).choose_spec.2 _ r

theorem first_le (d : Displays T v) (u : Inside T.Fact) (j : Fin (n+1)) :
    minTop t j.val ≤ v j := by
  let f : Fin (j.val+1) → Fin (n+1) := Fin.castLE j.isLt
  exact min_le t ⟨T,v ∘ f,u,d.select (fun _ _ h=>h),rfl⟩

theorem min_strict : StrictMono (minTop t) := by
  intro i j h
  obtain ⟨T,v,p,q,w⟩ := realizes_min t j
  let a : Fin (j+1) := ⟨i,by omega⟩
  exact (first_le t q p a).trans_lt ((q.1 (show a<Fin.last j from h)).trans_eq w)

theorem min_lt (k : ℕ) : minTop t k < minStage t :=
  (min_strict t (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup _ _)

theorem min_split (k n : ℕ) :
    minTop t k + 1 + minTop t n ≤ minTop t (k+1+n) := by
  obtain ⟨T,v,p,q,w⟩ := realizes_min t (k+1+n)
  let a : Fin (k+1+n+1) := ⟨k,by omega⟩
  let f : Fin (n+1) → Fin (k+1+n+1) := fun i=>⟨k+1+i.val,by omega⟩
  have m : StrictMono f := fun _ _ h => Nat.add_lt_add_left h _
  have l (i) : v a < (v ∘ f) i := q.1 (by
    change k<k+1+i.val
    omega)
  have c := (q.select m).translate l
  have u := min_le t (k:=n) ⟨_,_,p.tail (v a),c,rfl⟩
  have e : f (Fin.last n) = Fin.last (k+1+n) := rfl
  refine (add_le_add (add_le_add (first_le t q p a) le_rfl) le_rfl).trans ?_
  exact ((strict (v a)).monotone u).trans_eq
    ((raise (l (Fin.last n))).trans ((congrArg v e).trans w))

theorem min_principal : IsPrincipal (·+·) (minStage t) := by
  intro x y p q
  obtain ⟨i,a⟩ := Ordinal.lt_iSup_iff.mp p
  obtain ⟨j,b⟩ := Ordinal.lt_iSup_iff.mp q
  exact ((add_le_add (a.le.trans le_self_add) b.le).trans (min_split t i j)).trans_lt (min_lt t _)


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Feasible.minimum
#print axioms LogicUnity.CrossRepo.BOPath.Interval.realizes_min
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_le
#print axioms LogicUnity.CrossRepo.BOPath.Interval.first_le
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_strict
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_split
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_principal
