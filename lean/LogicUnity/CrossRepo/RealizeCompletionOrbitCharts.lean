import LogicUnity.CrossRepo.RealizeCompletionOrbitRows
import LogicUnity.CrossRepo.RealizeRowDrop
import LogicUnity.CrossRepo.RealizeTapePointwiseSharp

/-!
# The charts and minima preserved by shortening orbit rows

Every admitted chart survives. On charts starting with 0,1,2,4
this is exact, including pointwise minimality. No computation of
large critical values and no totality assumption is needed.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.OrbitRows

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeQiTrace RealizeTapeRecognition
open RealizeTapePointwise (read_pos read_lt)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {r : Row × ℕ} {i j k n : ℕ} {xs ys : List ℕ} {H : Leveled}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeTapePointwise (pointwise_iff base_sharp base_valid)
open RealizeTapePointwise (take_admitted)
open AppMixedSuffix (valid_bounded)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

/-- These are the least possible first four values. -/
def Ground (xs : List ℕ) : Prop :=
  ∀ j < 4, read xs j = read [0,1,2,4] j

theorem Ground.down {Q : Pat} (g : Ground xs) (a : Admitted Q ys) (b : ys ⊑ xs) :
    Ground ys := by
  have p := take_admitted a base_valid a.valid.starts
  have t := (pointwise_iff (base_sharp.least.1.length.trans p.length.symm)).mp
    (base_sharp.least.2 _ p)
  intro j h
  have e : j < (ys.take (base.length+2)).length := h.trans_eq p.length.symm
  have l : j < ys.length := e.trans_le (List.take_prefix _ _).length_le
  apply le_antisymm
  · exact ((pointwise_iff b.length_eq).mp b _ l).trans_eq (g j h)
  · exact (t _ h).trans_eq (RealizeTapePointwise.read_prefix (List.take_prefix _ _) e)

private theorem row_bound {N : ℕ} (v : Valid P) (a : xs.length = P.length+2)
    (b : ∀ i ∈ xs, i < N) (m : r ∈ P) :
    ∀ y ∈ r.1.map (read xs), y < N := by
  intro y h
  obtain ⟨j,jr,rfl⟩ := List.mem_map.mp h
  have l : j < xs.length := by rw [a];exact Nat.lt_succ_of_le (valid_bounded v r m j jr)
  rw [read_pos l]
  exact b _ (List.getElem_mem _)

theorem row_out (a : Admitted P xs) (m : r ∈ P) :
    (test xs (shorten r)).isSome = true := by
  have x := a.rows _ m
  unfold shorten
  dsimp only
  split
  · next h =>
    let n := r.1.length-r.2
    let N := xs.foldr max 0 + 1
    have b : ∀ i ∈ xs, i < N := fun _ z => Nat.lt_succ_of_le (RealizeRowSolver.mem_max z)
    have u := row_bound a.valid a.length b m
    have y : ((List.range n),1) ∈ P := by
      apply a.valid.starts.mem
      rcases h.2.1 with d|d <;> unfold n <;> rw [d] <;> decide
    obtain ⟨j,d⟩ := (witness_at (row_bound a.valid a.length b y) 1).mp (a.rows _ y)
    have l : (r.1.map (read xs)).length = n+r.2 := by
      rw [List.length_map];unfold n;omega
    have g : AppFiniteSourceSupply.Row N j ((r.1.map (read xs)).take n) 1 := by
      rw [←List.map_take,h.2.2]; exact d
    obtain ⟨f,z⟩ := (witness_at u _).mp x
    change (RealizeRowSolver.witness ((r.1.drop r.2).map (read xs)) 1).isSome = true
    rw [List.map_drop]
    exact (witness_at (N:=N) (fun _ hy => u _ (List.mem_of_mem_drop hy)) _).mpr
      ⟨_,RealizeRowSolver.drop_orbit l g z⟩
  · exact x

theorem admitted (a : Admitted P xs) : Admitted (reduce P) xs := by
  refine ⟨valid a.valid,by rw [length_reduce,a.length],a.sorted,?_⟩
  intro u m
  obtain ⟨r,t,rfl⟩ := List.mem_map.mp m
  exact row_out a t

theorem Ground.source {N : ℕ} (g : Ground xs) (b : 9 ≤ N) (t : n = 3 ∨ n = 4) :
    AppFiniteSourceSupply.Row N .gen ((List.range n).map (read xs)) 1 := by
  obtain ⟨c,p,q,d,_⟩ := RealizeTapePointwise.generator_small b
  have u : read xs 0 = 0 := g 0 (by decide)
  have v : read xs 1 = 1 := g 1 (by decide)
  have w : read xs 2 = 2 := g 2 (by decide)
  have x : read xs 3 = 4 := g 3 (by decide)
  rcases t with rfl|rfl
  · change AppFiniteSourceSupply.Row N .gen [read xs 0,read xs 1,read xs 2] 1
    rw [u,v,w]
    refine ⟨⟨by decide,c⟩,fun i h => ?_⟩
    change i+1 < 3 at h
    have : i < 2 := by omega
    interval_cases i
    · exact p
    · exact q
  · change AppFiniteSourceSupply.Row N .gen [read xs 0,read xs 1,read xs 2,read xs 3] 1
    rw [u,v,w,x]
    refine ⟨⟨by decide,c⟩,fun i h => ?_⟩
    change i+1 < 4 at h
    have : i < 3 := by omega
    interval_cases i
    · exact p
    · exact q
    · exact d

theorem row_in (v : Valid P) (g : Ground xs) (a : Admitted (reduce P) xs) (m : r ∈ P) :
    (test xs r).isSome = true := by
  have x := a.rows (shorten r) (List.mem_map_of_mem m)
  have len : xs.length = P.length + 2 := by rw [a.length,length_reduce]
  unfold shorten at x
  dsimp only at x
  split at x
  · next h =>
    let n := r.1.length-r.2
    let N := xs.foldr max 0 + 9
    have b : ∀ i ∈ xs, i < N := fun _ z => by have := RealizeRowSolver.mem_max z;unfold N;omega
    have u := row_bound v len b m
    have z : 9 ≤ N := Nat.le_add_left ..
    have l : (r.1.map (read xs)).length = n+r.2 := by
      rw [List.length_map];unfold n;omega
    have p : AppFiniteSourceSupply.Row N .gen ((r.1.map (read xs)).take n) 1 := by
      rw [←List.map_take,h.2.2];exact g.source z h.2.1
    have pos : ∀ y ∈ (r.1.map (read xs)).drop r.2, 0 < y := by
      intro y hy
      obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_drop,List.getElem_map]
      simp only [List.length_drop,List.length_map] at t
      obtain ⟨j,w,e⟩ := List.mem_iff_getElem.mp m
      have ord : Increasing r.1 := e ▸ (v.rows j w).increasing
      have f := List.pairwise_iff_getElem.mp ord 0 (r.2+i) (by omega) (by omega) (by omega)
      have p₀ : 0 < r.1[r.2+i] := by omega
      have p₁ := valid_bounded v r m _ (List.getElem_mem (by omega : r.2+i < r.1.length))
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (read_lt a.sorted p₀ (by omega))
    change (RealizeRowSolver.witness ((r.1.drop r.2).map (read xs)) 1).isSome = true at x
    rw [List.map_drop] at x
    exact (RealizeRowSolver.drop_iff l p (RealizeTapePointwise.generator_small z).1 u pos).mpr x
  · exact x

theorem ground_iff (v : Valid P) (g : Ground xs) :
    Admitted P xs ↔ Admitted (reduce P) xs :=
  ⟨admitted,fun a => ⟨v,by rw [a.length,length_reduce],a.sorted,fun _ => row_in v g a⟩⟩

theorem minimal_iff (v : Valid P) (g : Ground xs) :
    MinimalChart P xs ↔ MinimalChart (reduce P) xs := by
  constructor
  · intro m
    exact ⟨admitted m.1,fun _ a b => m.2 _ ((ground_iff v (g.down a b)).mpr a) b⟩
  · intro m
    exact ⟨(ground_iff v g).mpr m.1,fun _ a b => m.2 _ (admitted a) b⟩

end LogicUnity.CrossRepo.RealizeCompletion.OrbitRows

#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.admitted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.minimal_iff
