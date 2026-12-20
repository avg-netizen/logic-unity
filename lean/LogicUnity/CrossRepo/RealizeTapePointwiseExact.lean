import LogicUnity.CrossRepo.RealizeTapePointwiseBlock
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RealizeTapePointwiseFifth

/-!
# Exact chart and local minima for the incompatible tape

The cap threshold is exactly 256. Every successful cap selects
[0,1,2,4,16,256] and gives the local minima [0,1,2,4,8,256].
The only possible obstruction to global leastness of the selection
is a triple from 1 through some w between 8 and 15 inclusive.
A single visible fifth generator iterate supplies w = 8.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Counter

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeFiniteOrbits RealizeOrbitTapes
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open AppDyadicCritical (Leveled)

variable {n N : ℕ} {xs ys : List ℕ}

theorem optimal : Admitted tape (points 16 256) := chart (by decide) (by decide) jump16

theorem pool_threshold : pool tape n ≠ [] ↔ 256 ≤ n := by
  refine ⟨fun e => (bound (selected e).1).1.trans (selected e).2,?_⟩
  exact fun v => List.ne_nil_of_mem (pool_iff.mpr ⟨optimal,v⟩)

theorem dominates_iff (a : Admitted tape xs) :
    List.Forall₂ (· ≤ ·) (points 16 256) xs ↔ 16 ≤ read xs 4 := by
  refine ⟨fun h => (pointwise_iff (optimal.length.trans a.length.symm)).mp h 4 (by decide),?_⟩
  have l : xs.length = 6 := a.length
  rcases xs with _|⟨c,_|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨t,_|⟨q,qs⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  have o := a.sorted
  simp at o
  have s : (RealizeRowSolver.witness [c,x,y,z] 1).isSome = true :=
    a.rows _ (show ([0,1,2,3],1) ∈ tape by decide)
  obtain ⟨i,j⟩ := RealizeTapeGaps.four (by omega) (by omega) s
  intro k
  exact .cons (Nat.zero_le _) (.cons (by omega) (.cons (by omega) (.cons (by omega)
    (.cons k (.cons (bound a).1 .nil)))))

theorem selection (e : pool tape n ≠ []) : select tape n e = points 16 256 := by
  have a := (selected e).1
  have b := bound a
  have u := le_antisymm (last_le a optimal (global e optimal)) b.1
  exact (pointwise_minimal e optimal ((dominates_iff a).mpr (b.2.1 u).ge)).symm

theorem solve_exact (H : Leveled) :
    solve H tape = some (points 16 256,output tape (points 16 256)) := by
  rw [solve,dif_pos (valid_iff_syntax.mp valid),minimum,selection]

theorem envelope_exact (e : pool tape n ≠ []) : envelope tape n = points 8 256 := by
  have s := (finished optimal.length).mpr optimal
  have a : low tape n 2 ≤ 2 := lower e s (by decide : 2 < (points 16 256).length)
  have b := low_strict e (by decide : 0 < 1) (by decide)
  have c := low_strict e (by decide : 1 < 2) (by decide)
  have d : low tape n 3 ≤ 4 := lower e s (by decide : 3 < (points 16 256).length)
  have g : 4 ≤ low tape n 3 := by
    obtain ⟨p,l,_⟩ := best_at e (show 3 < tape.length+2 by decide)
    have v : Admitted base (best tape n 3) :=
      (finished l).mp ⟨base_valid,l.le,p.sorted,fun _ m => p.rows _ (List.mem_append_left _ m)⟩
    exact (pointwise_iff (base_sharp.least.1.length.trans v.length.symm)).mp
      (base_sharp.least.2 _ v) 3 (by decide)
  have y := exact_top e
  rw [selection] at y
  change low tape n 5 = 256 at y
  change [low tape n 0,low tape n 1,low tape n 2,low tape n 3,low tape n 4,low tape n 5] = _
  rw [show low tape n 0 = 0 by omega,show low tape n 1 = 1 by omega,
    show low tape n 2 = 2 by omega,le_antisymm d g,(local_coordinate e).1,y]
  rfl

theorem local_failure : pool tape 256 ≠ [] ∧ simultaneous tape 256 = false :=
  ⟨pool_threshold.mpr le_rfl,local_rejected (pool_threshold.mpr le_rfl)⟩

theorem no_lower_iff (a : Admitted tape xs) :
    (¬ ∃ ys, Admitted tape ys ∧ List.Forall₂ (· ≤ ·) ys (points 16 256) ∧
      List.Forall₂ (· ≤ ·) ys xs) ↔ read xs 4 < 16 := by
  constructor
  · intro h
    by_contra! d
    exact h ⟨_,optimal,(dominates_iff optimal).mpr le_rfl,(dominates_iff a).mpr d⟩
  rintro d ⟨ys,k,p,r⟩
  have e := local_failure.1
  rw [←selection e] at p
  rw [pointwise_minimal e k p,selection] at r
  exact d.not_ge ((dominates_iff a).mp r)

theorem least_iff :
    (∃ xs, Least tape xs) ↔ ¬ ∃ w t, 8 ≤ w ∧ w < 16 ∧ w < t ∧ Triple 1 w t := by
  rw [←below_iff]
  constructor
  · rintro ⟨xs,a,p⟩ ⟨ys,b,d⟩
    exact (no_lower_iff b).mpr d ⟨_,a,p _ optimal,p _ b⟩
  exact fun h => ⟨_,optimal,fun _ a => (dominates_iff a).mpr
    (le_of_not_gt fun d => h ⟨_,a,d⟩)⟩

theorem fixed_pair (h : evalL N (uL 5) ≠ 2^N) :
    ∃ t, Admitted tape (points 8 t) ∧ Admitted tape (points 16 256) ∧
      256 < t ∧ t < sigN N (uL 5) ∧ (∀ zs, OrbitTape tape zs → t < last zs) ∧
      ¬ ∃ ys, Admitted tape ys ∧ List.Forall₂ (· ≤ ·) ys (points 16 256) ∧
        List.Forall₂ (· ≤ ·) ys (points 8 t) := by
  obtain ⟨t,a,d⟩ := below_fifth h
  have k : read (points 8 t) 4 < 16 := by change 8 < 16;decide
  exact ⟨_,a,optimal,((bound a).2.2 k).2.2,d,fun _ o => d.trans_le (orbit_lower o _),
    (no_lower_iff a).mpr k⟩

end LogicUnity.CrossRepo.RealizeTapePointwise.Counter

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.optimal
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.pool_threshold
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.selection
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.solve_exact
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.envelope_exact
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.local_failure
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.least_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.fixed_pair
