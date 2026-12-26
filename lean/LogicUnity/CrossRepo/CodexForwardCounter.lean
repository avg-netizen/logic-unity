import LogicUnity.CrossRepo.CodexForwardFirst
import LogicUnity.CrossRepo.RealizeCompletionForcedSplit

/-!
# Failure of deterministic forward preservation

The first two heights with live offsets force the least solver
numeral to depart from the required answer. Such heights exist for
every power-of-two width at least sixteen and all sufficiently
large power-of-two bases under the usual Leveled assumption.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (pow_le pow_lt Scale Triple triple_iff)

variable {q d n m : ℕ}

open AppFiniteSourceSupply AppRibbonCopy RealizeAbstractTables RealizeFiniteOrbits
open RealizeQiUniversality

theorem FirstLive.failure (s : FirstLive q d n) (a : Range q d m) (H : Leveled)
    (wide : 16 ≤ d) (nm : n ≤ m) (close : m < n+2) :
    ¬ Every H q d m := by
  apply (a.bad_iff_failure H (by omega) fun _ f ok => s.full a wide close f ok).mpr
  obtain ⟨h,lo,hi,endpt⟩ := (s.1.higher a.toFrame nm).hit a.toFrame
  have u := s.bound a.toFrame wide close hi endpt.le
  have v := u.trans (pow_le (show q+d+d-4 ≤ q+d+(d-1) by omega))
  obtain ⟨w,t,e⟩ := a.affordable_action H lo endpt
  have j : d-1 < d := by omega
  refine ⟨d-1,j,_,(a.fits H).mp t,?_⟩
  have l : 2^(q+d+(d-1)) < 2^(q+m)+1 :=
    Nat.lt_succ_of_le (pow_le (by have := a.bottom;omega))
  rw [a.image_iff H j l ((a.word H).mp t).1,e _ j]
  exact (AppFiniteSourceSupply.moves_active v l).ne'

theorem eventually_affordable (H : Leveled) (wide : 16 ≤ d) :
    ∃ m, ∀ q, m ≤ q → (∃ i : ℕ, q = 2^i) → Affordable q d m := by
  obtain ⟨K,t⟩ := triple_above H (pow_lt (show d+d-8 < d+d by omega))
  let m := K+d+d+1
  have k : K < 2^m := (show K < m by omega).trans Nat.lt_two_pow_self
  refine ⟨m,?_⟩
  intro q l base
  have scale : Scale q q := by obtain ⟨i,rfl⟩ := base;exact Scale.pow i
  have tr := scale.triple (t _ k) (by omega) (by omega) l
  rw [←Nat.add_assoc q d d] at tr
  have cut : 2^(q+d+d) < 2^(q+m)+1 := Nat.lt_succ_of_le (pow_le (by omega))
  obtain ⟨h,c,_,e⟩ := (triple_iff ((pow_lt (by omega)).trans cut) cut
    (Nat.lt_succ_self _)).mp tr
  exact ⟨h,(pow_lt (by omega)).trans_eq c.symm,c.trans_lt (pow_lt (by omega)),e.le⟩

theorem first_live (H : Leveled) (wide : 16 ≤ d) (gap : ∃ i : ℕ, d = 2^i) :
    ∃ K, ∀ q > K, (∃ i : ℕ, q = 2^i) →
      ∃ n, Range q d n ∧ Range q d (n+1) ∧ FirstLive q d n := by
  classical
  obtain ⟨m,a⟩ := eventually_affordable H wide
  refine ⟨m+2+d+d,?_⟩
  intro q h base
  have has : ∃ n, Affordable q d n := ⟨m,a q (by omega) base⟩
  have r : Frame q d := ⟨by omega,by omega,base,gap⟩
  have s : FirstLive q d (Nat.find has) :=
    ⟨Nat.find_spec has,fun _ t => Nat.find_min' has t⟩
  have u := s.1.cost r
  have b := s.2 m (a q (by omega) base)
  exact ⟨_,⟨r,by omega,by omega⟩,⟨r,by omega,by omega⟩,s⟩

theorem failures (H : Leveled) (wide : 16 ≤ d) (gap : ∃ i : ℕ, d = 2^i) :
    ∃ K, ∀ q > K, (∃ i : ℕ, q = 2^i) →
      ∃ n, Range q d n ∧ Range q d (n+1) ∧
        ¬ Pass H q d n [d-1] ∧ ¬ Pass H q d (n+1) [d-1] := by
  obtain ⟨K,f⟩ := first_live H wide gap
  refine ⟨K,?_⟩
  intro q b base
  obtain ⟨n,r,v,s⟩ := f q b base
  exact ⟨n,r,v,fun hit => s.failure r H wide le_rfl (by omega)
    ((r.one_layout H (by omega)).mpr hit),
    fun hit => s.failure v H wide (by omega) (by omega)
      ((v.one_layout H (by omega)).mpr hit)⟩

theorem counterexample (H : Leveled) :
    ∃ q n, Range q 16 n ∧ Step (whole q 16 n [15]) (DyadicRows.index q 16) ∧
      input q 16 n ∈ RoadmapFront.front H (whole q 16 n [15]) ∧
      forward H (whole q 16 n [15]) (DyadicRows.index q 16) (input q 16 n) ∉
        RoadmapFront.front H (target (whole q 16 n [15]) (DyadicRows.index q 16)) := by
  obtain ⟨K,f⟩ := failures H (d:=16) le_rfl ⟨4,rfl⟩
  obtain ⟨n,r,_,bad,_⟩ := f (2^K) Nat.lt_two_pow_self ⟨K,rfl⟩
  exact ⟨_,_,r,r.step H (singleton (by decide) (by decide)) (by simp),r.front H _,bad⟩

theorem not_universal (H : Leveled) : ¬ DyadicTests.Universal H := by
  obtain ⟨q,n,_,step,minimal,bad⟩ := counterexample H
  exact fun all => bad (all _ _ step _ minimal)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.failures
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.counterexample
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.not_universal
