import LogicUnity.CrossRepo.BOPathIntervalBlockSystem

/-!
# Placing each full demand below the supremum of the separate minima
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

noncomputable def offset : ℕ → O
  | 0 => 0
  | k+1 => up (offset k) (minTop t k)

theorem offset_strict : StrictMono (offset t) := strictMono_nat_of_lt_succ fun k => by
  rw [offset]
  exact above ..

theorem offset_lt (k : ℕ) : offset t k < minStage t := by
  induction k with
  | zero => exact min_pos _
  | succ k ih =>
    rw [offset]
    exact min_principal t (min_principal t ih (min_one t)) (min_lt t k)

theorem offset_sup : ⨆ i, offset t i = minStage t := by
  apply le_antisymm (Ordinal.iSup_le fun i=>(offset_lt t i).le)
  refine Ordinal.iSup_le fun i=>le_trans ?_ (Ordinal.le_iSup _ (i+1))
  rw [offset]
  exact le_add_self

theorem Blocks.display (B : Blocks) (i : ℕ) (d : Displays (B.systems i) v)
    (h : up (B.base i) (v (Fin.last n)) ≤ B.base (i+1)) :
    Displays B.joined (up (B.base i) ∘ v) := by
  refine ⟨(strict _).comp d.1, fun r t=>⟨i,?_,?_⟩⟩
  · intro x k
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp k
    exact ⟨above ..,((strict _).monotone (d.1.monotone (Fin.le_last z))).trans h⟩
  · rw [←List.map_map,Blocks.down_map]
    exact d.2 _ t

theorem assemble : ∃ T : ImageSys O,
    Inside T.Fact ∧ (∀ xs l, T.Fact xs l → ∀ x∈xs,x<minStage t) ∧
    ∀ n, ∃ v : Fin (n+1) → O, Displays T v ∧ v (Fin.last n)=offset t (n+1) := by
  choose S w u d h using (fun i=>show ∃ (S : ImageSys O) (w : Fin (i+1) → O),
    Inside S.Fact ∧ Displays S w ∧ w (Fin.last i)=minTop t i from realizes_min t i)
  let B := Blocks.internal (offset t) (offset_strict t) S u
  refine ⟨B.joined,B.reflect,?_,?_⟩
  · rintro xs l ⟨i,v,_⟩ x m
    exact (v x m).2.trans_lt (offset_lt t (i+1))
  · intro i
    have e : up (B.base i) (w i (Fin.last i))=offset t (i+1) := by
      rw [h i,offset]
      rfl
    exact ⟨_,B.display i (d i) e.le,e⟩


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.offset_strict
#print axioms LogicUnity.CrossRepo.BOPath.Interval.offset_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.offset_sup
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.display
#print axioms LogicUnity.CrossRepo.BOPath.Interval.assemble
