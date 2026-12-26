import LogicUnity.CrossRepo.CodexForwardNested

/-!
# Arbitrarily long runs of actual forward failures

All heights before the first live offset pass. At width 2^(k+4)
the next 2(k+1) consecutive heights fail on each of the last four
requests. At every such step the source chart is least and the
target also has a least chart, strictly below the admitted output.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (pow_le pow_lt Least)
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RealizeQiUniversality RealizeAbstractTables
open DyadicRows (index Picks)

variable {q d n m x i k : ℕ} {L : List ℕ}

theorem FirstLive.before (s : FirstLive q d n) (a : Range q d m) (H : Leveled)
    (early : m < n) : Every H q d m := by
  intro L p z
  apply (a.all_hits H p z).mpr
  intro i il
  have v := (p.2 _ il).2
  have f : Fits q d m (number q d m) := (a.earliest H).1
  have image := a.image_iff (N:=2^(q+m)+1) (w:=selected q d m) H v
    (Nat.lt_succ_of_le (pow_le (by have := a.bottom;omega)))
    ((a.word H).mp (a.winner_ok H)).1
  apply (a.check H v).mp
  apply image.mp
  by_contra bad
  obtain ⟨lo,hi,live⟩ := a.toFrame.offset (z:=2^(q+m)) f f.2.2.1 bad
    (pow_le (by have := a.bottom;omega)) v
  exact early.not_ge (s.2 m ⟨_,lo,hi.trans_lt (pow_lt (by omega)),Nat.le_of_lt_succ live⟩)

theorem FirstLive.last_only (s : FirstLive q d n) (a : Range q d m) (H : Leveled)
    (wide : 2^(k+4) ≤ d) (close : m < n+2*(k+1))
    (late : d ≤ i+4) (v : i < d) (f : Fits q d m x) :
    Base q d i x ↔ x = move (2^(q+(d+d))) (2^(q+m)) (seed q d) := by
  refine ⟨fun ok => a.full_unique H f ?_,fun eq => a.last_good H f eq v⟩
  by_contra bad
  obtain ⟨lo,hi,t⟩ := a.toFrame.offset_dvd (z:=2^(q+m)) f ok bad
    (pow_le (by have := a.bottom;omega)) le_rfl
  have b := s.bound_many a.toFrame wide close hi (Nat.le_of_lt_succ t)
  exact lo.not_ge (b.trans (pow_le (by omega)))

theorem FirstLive.fail_many (s : FirstLive q d n) (a : Range q d m) (H : Leveled)
    (wide : 2^(k+4) ≤ d) (nm : n ≤ m) (close : m < n+2*(k+1))
    (late : d ≤ i+4) (p : Picks d (i::L)) : ¬ Pass H q d m (i::L) := by
  have j := (p.2 i (by simp)).2
  obtain ⟨h,lo,hi,endpt⟩ := (s.1.higher a.toFrame nm).hit a.toFrame
  have u := s.bound_many a.toFrame wide close hi endpt.le
  have v := u.trans (pow_le (show q+d+d-4 ≤ q+d+i by omega))
  obtain ⟨w,t,e⟩ := a.affordable_action H lo endpt
  have l : 2^(q+d+i) < 2^(q+m)+1 := Nat.lt_succ_of_le (pow_le (by have := a.bottom;omega))
  have f := (a.fits H).mp t
  intro pass
  obtain ⟨y,le,g,ok⟩ := (a.arithmetic H p).mp pass _ f
  have eq := (s.last_only a H wide close late j g).mp ok
  have up : d+d < m := by have := s.1.cost a.toFrame;have := a.room;omega
  have r := (a.last_interval H up).mp ⟨f,((a.last_interval H up).mpr eq).2.trans_le le⟩
  have hit := (s.last_only a H wide close late j f).mpr r
  rw [a.image_iff H j l ((a.word H).mp t).1,e _ j] at hit
  exact (AppFiniteSourceSupply.moves_active v l).ne' hit

/-- The exact front membership failure is caused by the deterministic
choice, even with a least chart available on each side of the step. -/
theorem Range.strict_failure (a : Range q d m) (H : Leveled)
    (p : Picks d L) (ne : L ≠ []) (bad : ¬ Pass H q d m L) :
    let P := whole q d m L
    let j := index q d
    let xs := input q d m
    Step P j ∧ Least P xs ∧ Admitted (target P j) (forward H P j xs) ∧
      ∃ ys, Least (target P j) ys ∧ project P j ys = xs ∧ Smaller ys (forward H P j xs) := by
  let st := a.step H p ne
  have z := a.least H L
  have u := st.forward_ok H z.1
  have v := a.least_target st H
  refine ⟨st,z,u,_,v,st.project_splice z.1.length _,v.2 _ u,?_⟩
  intro eq
  apply bad
  rw [Pass,←eq]
  exact (RoadmapFront.exact_front H).mpr ⟨v.1,fun _ t b => antisymm b (v.2 _ t)⟩

theorem streak (H : Leveled) (k : ℕ) (wide : 2^(k+4) ≤ d) (gap : ∃ i : ℕ, d = 2^i) :
    ∃ K, ∀ q > K, (∃ i : ℕ, q = 2^i) →
      ∃ n, 4*d ≤ n ∧ (∀ m < n, Range q d m → Every H q d m) ∧
        ∀ m, n ≤ m → m < n+2*(k+1) → Range q d m ∧
          ∀ i, d ≤ i+4 → i < d → ¬ Pass H q d m [i] := by
  have b : 16 ≤ d := (pow_le (show 4 ≤ k+4 by omega)).trans wide
  obtain ⟨M,e⟩ := eventually_affordable H b
  obtain ⟨T,f⟩ := first_live H b gap
  refine ⟨T+M+2*(k+1),?_⟩
  intro q h base
  obtain ⟨n,r,_,s⟩ := f q (by omega) base
  have hi := s.2 M (e q (by omega) base)
  have lo := s.1.cost r.toFrame
  refine ⟨n,lo,fun m l a => s.before a H l,?_⟩
  intro m nm close
  have a : Range q d m := ⟨r.toFrame,by omega,by omega⟩
  exact ⟨a,fun i l v => s.fail_many a H wide nm close l (singleton (by omega) v)⟩

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.strict_failure
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.streak
