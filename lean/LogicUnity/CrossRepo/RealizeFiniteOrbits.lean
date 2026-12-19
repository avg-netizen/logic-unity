import LogicUnity.CrossRepo.RealizeRowSolver

/-!
# Exact recovery of F from finite orbit diagrams

At height N the generator has the pointwise least critical orbit among
all witnesses. Hence one unlabelled step-one action of k+1 points below
N exists exactly when uL k is nonidentity in table N. Such long rows
are test diagrams, not generally admissible as single raw Qi rows.
-/

namespace LogicUnity.CrossRepo.RealizeFiniteOrbits
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeRowSolver RealizeFiniteObservers LaverDoughertyJech

theorem stable {M N i : ℕ} (a : LTerm) (m : i < M) (n : i < N) :
    sigN M a = i ↔ sigN N a = i := by
  have u := sigN_project (le_max_left M N) a
  have v := sigN_project (le_max_right M N) a
  omega

theorem row_stable {M N : ℕ} {xs : List ℕ} (h : ∀ i ∈ xs, i < M) (g : ∀ i ∈ xs, i < N)
    (w : LTerm) (k : ℕ) : Row M w xs k ↔ Row N w xs k := by
  unfold AppFiniteSourceSupply.Row
  exact and_congr
    (exists_congr fun p => stable _ (h _ (List.getElem_mem p)) (g _ (List.getElem_mem p)))
    (forall_congr' fun i => forall_congr' fun p =>
      stable (.dot w (dyadic xs[i])) (h _ (List.getElem_mem p)) (g _ (List.getElem_mem p)))

theorem witness_at {N : ℕ} {xs : List ℕ} (h : ∀ i ∈ xs, i < N) (k : ℕ) :
    (witness xs k).isSome = true ↔ ∃ w, Row N w xs k := by
  let t : Test := ⟨xs,k,true⟩
  have g : ∀ i ∈ xs, i < cut [t] := bound (T:=[t]) (t:=t) (by simp)
  unfold witness
  rw [solve_iff]
  apply exists_congr
  intro w
  rw [← row_stable g h]
  simp only [passes,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq,check_iff]
  rfl

def orbit (N : ℕ) (a : LTerm) : ℕ → ℕ
  | 0 => sigN N a
  | k+1 => actN N a (orbit N a k)

theorem orbit_le (N : ℕ) (a : LTerm) (k : ℕ) : orbit N a k ≤ N := by
  cases k with
  | zero => exact sigN_le _ _
  | succ => exact sigN_le _ _

theorem orbit_gen (N k : ℕ) : orbit N .gen k = rail N k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit,ih]; exact (uL_finite_succ N k).symm

theorem orbit_app (N : ℕ) (a b : LTerm) (k : ℕ) :
    orbit N (.dot a b) k = actN N a (orbit N b k) := by
  induction k with
  | zero => exact sigN_app _ _ _
  | succ k ih => rw [orbit,ih,actN_app]; rfl

theorem orbit_min (N : ℕ) (a : LTerm) (k : ℕ) : rail N k ≤ orbit N a k := by
  induction a with
  | gen => exact (orbit_gen _ _).ge
  | dot a b _ ih =>
    rw [orbit_app]
    exact ih.trans (RealizeFiniteObservers.ge a (orbit_le _ _ _))

theorem positions {N : ℕ} {a : LTerm} {xs : List ℕ} (h : Row N a xs 1) :
    ∀ i (l : i < xs.length), xs[i] = orbit N a i := by
  obtain ⟨⟨p,e⟩,r⟩ := h
  intro i
  induction i with
  | zero => exact fun _ => e.symm
  | succ i ih =>
    intro l
    rw [← r i l,ih (by omega),orbit]

def Fits (k : ℕ) (xs : List ℕ) : Prop :=
  xs.length = k+1 ∧ xs.Pairwise (· < ·) ∧ (witness xs 1).isSome = true

def segment (N k : ℕ) := (List.range (k+1)).map (rail N)

theorem segment_fit {N k : ℕ} (e : evalL N (uL k) ≠ 2^N) :
    Fits k (segment N k) ∧ ∀ i ∈ segment N k, i < N := by
  obtain ⟨lo,m⟩ := finite_generator_rail e
  have b : ∀ i ∈ segment N k, i < N := by
    intro i p
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp p
    exact lo i (Nat.le_of_lt_succ (List.mem_range.mp h))
  refine ⟨⟨by simp [segment],?_,(witness_at b 1).mpr ⟨.gen,?_,?_⟩⟩,b⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj l
    simp only [segment,List.length_map,List.length_range] at hi hj
    simp only [segment,List.getElem_map,List.getElem_range]
    exact m i j l (by omega)
  · refine ⟨by simp [segment],?_⟩
    simp only [segment,List.getElem_map,List.getElem_range]
    rfl
  · intro i l
    simp only [segment,List.getElem_map,List.getElem_range]
    exact (uL_finite_succ N i).symm

theorem dominates {N k : ℕ} {xs : List ℕ} (h : Fits k xs) (b : ∀ i ∈ xs, i < N)
    (i : ℕ) (l : i < xs.length) : rail N i ≤ xs[i] := by
  obtain ⟨a,r⟩ := (witness_at b _).mp h.2.2
  exact (orbit_min N a i).trans_eq (positions r i l).symm

theorem visible (N k : ℕ) :
    evalL N (uL k) ≠ 2^N ↔ ∃ xs, Fits k xs ∧ ∀ i ∈ xs, i < N := by
  refine ⟨fun e => ⟨_,segment_fit e⟩,?_⟩
  rintro ⟨xs,h,b⟩ z
  have l : k < xs.length := by rw [h.1];omega
  have m := (dominates h b k l).trans_lt (b _ (List.getElem_mem l))
  exact m.not_ge ((sigN_zero _ le_rfl).mp z)

theorem calibration : FTotal ↔ ∀ k, ∃ xs, Fits k xs := by
  constructor
  · intro f k
    obtain ⟨n,e⟩ := f k
    exact ⟨_,(segment_fit e).1⟩
  · intro g k
    obtain ⟨xs,h⟩ := g k
    exact ⟨_,(visible (xs.foldr max 0 + 1) k).mpr
      ⟨xs,h,fun _ m => Nat.lt_succ_of_le (mem_max m)⟩⟩

theorem pointwise {k : ℕ} {xs : List ℕ} (h : Fits k xs) (H : Leveled)
    (i : ℕ) (l : i < xs.length) : sig H (uL i) ≤ xs[i] := by
  let N := xs.foldr max 0 + 1
  have b : ∀ t ∈ xs, t < N := fun _ p => Nat.lt_succ_of_le (mem_max p)
  have a := dominates h b i l
  have d := b _ (List.getElem_mem l)
  unfold rail at a
  rw [sigN_agrees H] at a
  omega

end LogicUnity.CrossRepo.RealizeFiniteOrbits

#print axioms LogicUnity.CrossRepo.RealizeFiniteOrbits.witness_at
#print axioms LogicUnity.CrossRepo.RealizeFiniteOrbits.orbit_min
#print axioms LogicUnity.CrossRepo.RealizeFiniteOrbits.visible
#print axioms LogicUnity.CrossRepo.RealizeFiniteOrbits.calibration
#print axioms LogicUnity.CrossRepo.RealizeFiniteOrbits.pointwise
