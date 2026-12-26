import LogicUnity.CrossRepo.CodexForwardStreak

/-!
# Last matching numeral as a repair for raised inputs

The greatest fitting numeral always yields the least target chart.
Before the first live offset this is the only fitting numeral.
For a whole run of heights and a request in the final four, this
is the only fitting numeral yielding a minimal target chart.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open AppDyadicCritical
open RealizeTapePointwise (Least pow_le pow_lt)
open DyadicRows (Picks index)

variable {q d n m x i k : ℕ} {L : List ℕ}

def greatestCode (q d n : ℕ) := move (2^(q+(d+d))) (2^(q+n)) (seed q d)

theorem Range.greatest_fit (a : Range q d n) (H : Leveled) :
    IsGreatest {x | Fits q d n x} (greatestCode q d n) := by
  rcases a.bottom.eq_or_lt with e|lt
  · rw [←e,greatestCode,move_self]
    exact ⟨(a.bottom_row H).mpr rfl,fun _ u => (a.only H u).le⟩
  have t := (a.last_interval H lt).mpr (show greatestCode q d n = _ from rfl)
  refine ⟨t.1,?_⟩
  intro x f
  rcases le_or_gt x (greatestCode q d n) with l|l
  · exact l
  exact ((a.last_interval H lt).mp ⟨f,t.2.trans l⟩).le

theorem Range.greatest_least (a : Range q d n) (H : Leveled)
    (p : Picks d L) (ne : L ≠ []) :
    Least (target (whole q d n L) (index q d))
      (result H q d n L (greatestCode q d n)) := by
  have f : Fits q d n (greatestCode q d n) := (a.greatest_fit H).1
  have good := (a.good H f p ne).2.mpr fun j u => a.last_good H f rfl (p.2 j u).2
  have m := (RoadmapFront.exact_front H).mp good
  have z := a.least_target (a.step H p ne) H
  rw [←m.2 _ z.1 (z.2 _ m.1)]
  exact z

theorem Range.unique_if (a : Range q d m) (H : Leveled)
    (no : ¬ Affordable q d m) (f : Fits q d m x) :
    x = greatestCode q d m := by
  apply a.full_unique H f
  by_contra bad
  obtain ⟨lo,hi,t⟩ := a.toFrame.offset_dvd (z:=2^(q+m)) f f.2.2.1 bad
    (pow_le (by have := a.bottom;omega)) le_rfl
  exact no ⟨_,lo,hi,Nat.le_of_lt_succ t⟩

theorem FirstLive.unique_before (s : FirstLive q d n) (a : Range q d m)
    (H : Leveled) (early : m < n) (f : Fits q d m x) :
    x = greatestCode q d m :=
  a.unique_if H (fun u => early.not_ge (s.2 m u)) f

theorem FirstLive.unique_good (s : FirstLive q d n) (a : Range q d m) (H : Leveled)
    (wide : 2^(k+4) ≤ d) (close : m < n+2*(k+1))
    (p : Picks d L) (il : i ∈ L) (late : d ≤ i+4) (f : Fits q d m x) :
    Good H q d m L x ↔ x = greatestCode q d m := by
  have u := (a.good H f p (List.ne_nil_of_mem il)).2
  exact ⟨fun g => (s.last_only a H wide close late (p.2 i il).2 f).mp (u.mp g i il),
    fun eq => u.mpr fun _ b => a.last_good H f eq (p.2 _ b).2⟩

theorem Range.fits_above (a : Range q d n)
    (nm : n ≤ m) (f : Fits q d n x) (ih : i < d) (bad : ¬ Base q d i x) :
    ∃ y, Fits q d m y ∧ ¬ Base q d i y := by
  rcases nm.eq_or_lt with rfl|lt
  · exact ⟨x,f,bad⟩
  have room := a.room
  have bottom := a.bottom
  have e := pow_lt (Nat.add_lt_add_left lt q)
  have z : Slice q d (2^(q+n)) x := f
  exact ⟨_,z.move_up e (pow_lt (by omega)),
    fun good => bad ((base_move e (pow_lt (by omega)) f.1).mp good)⟩

/-- The first departure from uniqueness is exactly the first failure.
The right side remembers any failure up to the current height. -/
theorem Range.ambiguous_iff (a : Range q d m) (H : Leveled) (wide : 16 ≤ d) :
    (∃ x y, Fits q d m x ∧ Fits q d m y ∧ x ≠ y) ↔
      ∃ n ≤ m, Range q d n ∧ ¬ Every H q d n := by
  classical
  constructor
  · rintro ⟨x,y,f,g,ne⟩
    have current : Affordable q d m := by
      by_contra no
      exact ne ((a.unique_if H no f).trans (a.unique_if H no g).symm)
    have has : ∃ n, Affordable q d n := ⟨m,current⟩
    have s : FirstLive q d (Nat.find has) :=
      ⟨Nat.find_spec has,fun _ t => Nat.find_min' has t⟩
    have b := s.2 m current
    have r : Range q d (Nat.find has) :=
      ⟨a.toFrame,by have := s.1.cost a.toFrame;omega,by have := a.top;omega⟩
    exact ⟨_,b,r,s.failure r H wide le_rfl (by omega)⟩
  rintro ⟨n,le,r,bad⟩
  have t : ∃ x, Fits q d n x ∧ ¬ Base q d (d-1) x := by
    by_contra! all
    exact bad ((r.arithmetic_all H (by omega)).mpr fun x f => ⟨x,le_rfl,f,all x f⟩)
  obtain ⟨x,f,v⟩ := t
  obtain ⟨y,g,w⟩ := r.fits_above le f (by omega) v
  exact ⟨y,_,g,(a.greatest_fit H).1,fun eq => w (a.last_good H g eq (by omega))⟩

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.greatest_least
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.FirstLive.unique_good
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.ambiguous_iff
