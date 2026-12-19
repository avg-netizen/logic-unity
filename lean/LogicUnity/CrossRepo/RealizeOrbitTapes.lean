import LogicUnity.CrossRepo.RealizeFiniteOrbits
import LogicUnity.CrossRepo.RealizeTapeMinimum
import LogicUnity.CrossRepo.AppReverseF

/-!
# Calibrating valid Qi tapes with and without a common orbit

The extra witness is a single word traversing the address list. It need
not be any of the witnesses on the raw rows. For ordinary row-wise
recognition we also give the lower bound forced by the mandatory prefix.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitTapes

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppDyadicCritical hiding read
open AppMixedSuffix (valid_bounded)
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver
open RealizeFiniteOrbits RealizeTapeRecognition OmegaLinedSeeds LaverDoughertyJech

variable {P : Pat} {N : ℕ} {xs : List ℕ}

def OrbitTape (P : Pat) (xs : List ℕ) : Prop :=
  Admitted P xs ∧ (witness xs 1).isSome = true

theorem fits (h : OrbitTape P xs) : Fits (P.length+1) xs :=
  ⟨h.1.length,h.1.sorted,h.2⟩

theorem on_segment (v : Valid P) (h : evalL N (uL (P.length+1)) ≠ 2^N) :
    OrbitTape P (segment N (P.length+1)) := by
  obtain ⟨⟨len,ord,w⟩,b⟩ := segment_fit h
  refine ⟨⟨v,len,ord,?_⟩,w⟩
  intro r m
  have ub := valid_bounded v r m
  have e : r.1.map (read (segment N (P.length+1))) = r.1.map (rail N) := by
    apply List.map_congr_left
    intro i u
    have l : i < (segment N (P.length+1)).length := by rw [len];exact Nat.lt_succ_of_le (ub i u)
    rw [RealizeTapeRecognition.read,List.getD_eq_getElem _ _ l]
    simp only [RealizeFiniteOrbits.segment,List.getElem_map,List.getElem_range]
  unfold test
  rw [e]
  have bm : ∀ j ∈ r.1.map (rail N), j < N := by
    intro j jm
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp jm
    exact (finite_generator_rail h).1 _ (ub i u)
  rw [witness_at bm]
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have row := v.rows i hi
  have rl := length_le_of_bounded row.increasing ub
  have rs := row.step_fits
  exact realize_indices h _ ub row.step_pos (by omega) (by omega) row.increasing

theorem visible_valid (v : Valid P) (n : ℕ) :
    evalL n (uL (P.length+1)) ≠ 2^n ↔
      ∃ ys, OrbitTape P ys ∧ ∀ i ∈ ys, i < n :=
  ⟨fun h => ⟨_,on_segment v h,(segment_fit h).2⟩,by
    rintro ⟨_,s,b⟩
    exact (visible _ _).mpr ⟨_,fits s,b⟩⟩

theorem unbounded {D : ℕ → Pat} (v : ∀ i, Valid (D i)) (l : ∀ i, i ≤ (D i).length+1) :
    FTotal ↔ ∀ i, ∃ ys, OrbitTape (D i) ys := by
  constructor
  · intro H i
    obtain ⟨n,e⟩ := H ((D i).length+1)
    exact ⟨_,on_segment (v i) e⟩
  · intro g i
    obtain ⟨ys,p⟩ := g i
    let n := ys.foldr max 0 + 1
    have b : ∀ j ∈ ys, j < n := fun _ m => Nat.lt_succ_of_le (mem_max m)
    have u : i < ys.length := by rw [p.1.length];exact Nat.lt_succ_of_le (l i)
    have a := (dominates (fits p) b i u).trans_lt (b _ (List.getElem_mem u))
    exact ⟨n,fun e => a.not_ge ((sigN_zero _ le_rfl).mp e)⟩

theorem all_valid : FTotal ↔ ∀ Q, Valid Q → ∃ ys, OrbitTape Q ys := by
  have va : Valid base := valid_iff_syntax.mpr (by decide)
  have v := AppReverseF.succExtN_valid va
  have l (i) : i ≤ (AppReverseF.succExtN base i).length+1 := by
    rw [AppReverseF.succExtN_length]
    omega
  constructor
  · intro H Q vQ
    obtain ⟨n,e⟩ := H (Q.length+1)
    exact ⟨_,on_segment vQ e⟩
  · intro H
    exact (unbounded v l).mpr (fun i => H _ (v i))

theorem mandatory (p : Admitted P xs) : Fits 3 (xs.take 4) := by
  have l := p.length
  have a := p.valid.base_len
  have h : 4 ≤ xs.length := by omega
  have e : [0,1,2,3].map (read xs) = xs.take 4 := by
    have r : [0,1,2,3] = List.range 4 := by decide
    rw [r]
    apply List.ext_getElem (by simp [h])
    intro i u w
    simp only [List.getElem_map,List.getElem_range,List.getElem_take,RealizeTapeRecognition.read]
    rw [List.getD_eq_getElem _ _ (by simp at u;omega)]
  have m : ([0,1,2,3],1) ∈ P := p.valid.starts.mem (by simp [base])
  refine ⟨by simp [h],p.sorted.take,?_⟩
  rw [← e]
  exact p.rows _ m

theorem base_lower (p : Admitted P xs) (H : Leveled) (i : ℕ) (hi : i < 4) :
    sig H (uL i) ≤ xs[i]'(by have := p.valid.base_len;rw [p.length];omega) := by
  have t := pointwise (mandatory p) H i (by rw [(mandatory p).1];exact hi)
  rw [List.getElem_take] at t
  exact t

end LogicUnity.CrossRepo.RealizeOrbitTapes

#print axioms LogicUnity.CrossRepo.RealizeOrbitTapes.on_segment
#print axioms LogicUnity.CrossRepo.RealizeOrbitTapes.visible_valid
#print axioms LogicUnity.CrossRepo.RealizeOrbitTapes.unbounded
#print axioms LogicUnity.CrossRepo.RealizeOrbitTapes.all_valid
#print axioms LogicUnity.CrossRepo.RealizeOrbitTapes.base_lower
