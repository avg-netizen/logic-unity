import LogicUnity.CrossRepo.RealizeTapePointwise
import LogicUnity.CrossRepo.RealizeTapePointwiseFourJump

/-!
# A valid tape with no pointwise least chart

After the mandatory rows take [0,3,4] and [1,4,5], each with
stride one. Every chart through the minimum fifth address, 8,
has a competitor with a strictly smaller last address and fifth
address at least 16. Thus a least top excludes the minimum fifth
address.

The improvement, the exclusion for every successful cap, and the
obstruction given a chart through 8 are unconditional. Visibility
of one explicit word supplies the chart. In particular totality
of the critical action suffices.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Counter

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open AppDyadicCritical (Leveled sig sig_zero dyadic)

def tape : Pat := base ++ [([0,3,4],1),([1,4,5],1)]

def points (x y : ℕ) := [0,1,2,4,x,y]

def probe : LTerm := .dot (pairWord 1 8) (dyadic 8)

variable {x y t n N : ℕ} {xs ys : List ℕ}

theorem valid : Valid tape := valid_iff_syntax.mpr (by decide)

theorem chart (a : 8 ≤ x) (b : x < y) (p : Triple 1 x y) :
    Admitted tape (points x y) := by
  refine ⟨valid,rfl,by simp [points];omega,?_⟩
  intro r m
  simp [tape,base] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact jump_pow 0
  · exact RealizeOrbitSeparation.admitted.rows ([0,1,2,3],1) (by decide)
  · exact (jump_pow 2).raise (by decide) (by decide) a
  · exact p

/-- The only nonidentity input used to supply the expensive branch. -/
theorem visible (h : evalL N probe ≠ 2^N) :
    Admitted tape (points 8 (sigN N probe)) := by
  have b : actN N (pairWord 1 8) 8 < N :=
    lt_of_le_of_ne (sigN_le N probe) (fun e => h ((sigN_zero probe le_rfl).mpr e.ge))
  have l : 8 < N := lt_of_not_ge fun a => b.ne (actN_sat a _)
  obtain ⟨c,d⟩ := pair_actions (by decide : 1 < 8) l
  have p : Triple 1 8 (sigN N probe) :=
    (triple_iff (by omega) l b).mpr ⟨_,c,d,rfl⟩
  have u := RealizeTapeGaps.triple (by decide : 1 < 8) p
  exact chart le_rfl (by omega) p

theorem supplied (H : Leveled) : Admitted tape (points 8 (sig H probe)) := by
  let N := sig H probe + 1
  have e : evalL N probe ≠ 2^N := mt (sig_zero H probe N).mp (Nat.not_succ_le_self _)
  have a := visible e
  rw [sigN_agrees H,min_eq_right (Nat.le_succ _)] at a
  exact a

private theorem front {c x y z w t : ℕ} (a : Admitted tape [c,x,y,z,w,t]) :
    Admitted RealizeOrbitSeparation.tape [c,x,y,z,w] := by
  refine ⟨RealizeOrbitSeparation.valid,rfl,?_,?_⟩
  · have h := a.sorted
    exact (List.pairwise_append.mp (show ([c,x,y,z,w] ++ [t]).Pairwise (· < ·) from h)).1
  · intro r m
    simp [RealizeOrbitSeparation.tape,base] at m
    rcases m with rfl|rfl|rfl
    · exact a.rows ([0,1,2],1) (by decide)
    · exact a.rows ([0,1,2,3],1) (by decide)
    · exact a.rows ([0,3,4],1) (by decide)

theorem fifth (a : Admitted tape xs) :
    8 ≤ read xs 4 ∧ (read xs 4 ≤ 8 → ∃ t, xs = points 8 t ∧ 8 < t ∧ Triple 1 8 t) := by
  have l : xs.length = 6 := a.length
  rcases xs with _|⟨c,_|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨t,_|⟨q,qs⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  obtain ⟨_,low,eq⟩ := RealizeOrbitSeparation.least (front a)
  change 8 ≤ w at low
  refine ⟨low,fun h => ?_⟩
  have e : [c,x,y,z,w] = [0,1,2,4,8] := eq (le_antisymm h low)
  simp only [List.cons.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := e
  have s := a.sorted
  simp at s
  exact ⟨t,rfl,by omega,a.rows ([1,4,5],1) (by decide)⟩

theorem improve (a : Admitted tape xs) (h : read xs 4 ≤ 8) :
    ∃ x y, 16 ≤ x ∧ y < last xs ∧ Admitted tape (points x y) := by
  obtain ⟨t,rfl,b,w⟩ := (fifth a).2 h
  obtain ⟨x,y,l,k,u,p⟩ := cheaper Four.jump w b
  exact ⟨x,y,l,u,chart (by omega) k p⟩

theorem selected_gap (e : pool tape n ≠ []) : 8 < read (select tape n e) 4 := by
  by_contra! h
  obtain ⟨_,_,_,l,p⟩ := improve (selected e).1 h
  exact l.not_ge (last_le (selected e).1 p (global e p))

theorem obstruction (a : Admitted tape xs) (h : read xs 4 ≤ 8) :
    ¬ ∃ ys, Least tape ys := by
  rintro ⟨ys,l⟩
  have f := (pointwise_iff (l.1.length.trans a.length.symm)).mp (l.2 _ a)
    4 (by rw [l.1.length];decide)
  obtain ⟨_,_,_,u,b⟩ := improve l.1 (f.trans h)
  exact u.not_ge (last_le l.1 b (pointwise_lex (List.forall₂_reverse_iff.mpr (l.2 _ b))))

theorem no_least_of_visible (h : evalL N probe ≠ 2^N) : ¬ ∃ ys, Least tape ys :=
  obstruction (visible h) le_rfl

theorem no_least (H : Leveled) : ¬ ∃ ys, Least tape ys :=
  obstruction (supplied H) le_rfl

theorem no_common (e : pool tape n ≠ []) (a : Admitted tape xs) (h : read xs 4 ≤ 8) :
    ¬ ∃ zs, Admitted tape zs ∧ List.Forall₂ (· ≤ ·) zs (select tape n e) ∧
      List.Forall₂ (· ≤ ·) zs xs := by
  rintro ⟨zs,k,p,q⟩
  have m := (pointwise_iff (k.length.trans a.length.symm)).mp q 4 (by rw [k.length];decide)
  rw [pointwise_minimal e k p] at m
  exact (selected_gap e).not_ge (m.trans h)

theorem pair_of_visible (h : evalL N probe ≠ 2^N) :
    ∃ xs ys, Admitted tape xs ∧ Admitted tape ys ∧ read xs 4 = 8 ∧ 8 < read ys 4 ∧
      last ys < last xs ∧ last xs < N ∧ ¬ ∃ zs, Admitted tape zs ∧
        List.Forall₂ (· ≤ ·) zs ys ∧ List.Forall₂ (· ≤ ·) zs xs := by
  have a := visible h
  let xs := points 8 (sigN N probe)
  have b : last xs < N :=
    lt_of_le_of_ne (sigN_le N probe) (fun e => h ((sigN_zero probe le_rfl).mpr e.ge))
  have e : pool tape (last xs) ≠ [] := List.ne_nil_of_mem (pool_iff.mpr ⟨a,le_rfl⟩)
  obtain ⟨_,_,_,u,p⟩ := improve a le_rfl
  exact ⟨xs,_,a,(selected e).1,rfl,selected_gap e,
    (last_le (selected e).1 p (global e p)).trans_lt u,b,no_common e a le_rfl⟩

theorem project : Project tape RealizeOrbitSeparation.pins := by
  have c := RealizeOrbitSeparation.admitted
  refine ⟨valid,by decide,c.sorted,fun r m => ?_⟩
  rcases List.mem_append.mp m with m|m
  · exact ((finished c.length).mpr c).rows r (List.mem_append_left _ m)
  rcases List.mem_cons.mp m with rfl|m
  · exact ((finished c.length).mpr c).rows _ (by decide)
  obtain rfl := List.mem_singleton.mp m
  change Pass [1,8] 1
  obtain ⟨w,d,t⟩ := finite_pair (by decide : 1 < 8) (by decide : 8 < 9)
  refine .inr ((witness_at (N:=9) (by decide) _).mpr ⟨w,⟨by decide,d⟩,?_⟩)
  intro i l
  obtain rfl : i = 0 := by simp at l;omega
  exact t

/-- The cap test computes 8 before any extension assumption. -/
theorem local_coordinate (e : pool tape n ≠ []) :
    low tape n 4 = 8 ∧ 8 < read (select tape n e) 4 := by
  obtain ⟨p,l,_⟩ := best_at e (show 4 < tape.length+2 by decide)
  have a : Admitted RealizeOrbitSeparation.tape (best tape n 4) := by
    refine (finished l).mp ⟨RealizeOrbitSeparation.valid,l.le,p.sorted,fun r m => p.rows _ ?_⟩
    exact List.mem_append_left [([1,4,5],1)] m
  have u := (RealizeOrbitSeparation.least a).2.1
  rw [←read_last a] at u
  exact ⟨le_antisymm (lower e project (by decide)) u,selected_gap e⟩

theorem local_rejected (e : pool tape n ≠ []) : simultaneous tape n = false := by
  apply Bool.eq_false_iff.mpr
  intro s
  obtain ⟨l,g⟩ := local_coordinate e
  rw [(success e s).2,read_envelope (by decide),l] at g
  exact g.false

theorem rejected (_H : Leveled) (e : pool tape n ≠ []) : simultaneous tape n = false :=
  local_rejected e

theorem coordinate (H : Leveled) (e : pool tape n ≠ []) :
    IsLeast {x | ∃ xs, Admitted tape xs ∧ read xs 4 = x} 8 ∧
      8 < read (select tape n e) 4 := by
  have h := minimum_at H e (show 4 < tape.length+2 by decide)
  rw [(local_coordinate e).1] at h
  exact ⟨h,selected_gap e⟩

theorem solution (H : Leveled) {ws : List LTerm}
    (h : RealizeTapeMinimum.solve H tape = some (xs,ws)) :
    Admitted tape xs ∧ 8 < read xs 4 ∧ last xs < sig H probe ∧ ¬ Least tape xs := by
  obtain ⟨a,_,l,_⟩ := RealizeTapeMinimum.specification H h
  have t : 8 < read xs 4 := by
    by_contra! v
    obtain ⟨_,_,_,s,p⟩ := improve a v
    exact s.not_ge (last_le a p (l _ p))
  obtain ⟨_,_,_,s,p⟩ := improve (supplied H) le_rfl
  exact ⟨a,t,(last_le a p (l _ p)).trans_lt s,fun d => no_least H ⟨_,d⟩⟩

end LogicUnity.CrossRepo.RealizeTapePointwise.Counter

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.improve
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.selected_gap
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_least_of_visible
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_least
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_common
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.pair_of_visible
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.local_coordinate
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.local_rejected
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.coordinate
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.solution
