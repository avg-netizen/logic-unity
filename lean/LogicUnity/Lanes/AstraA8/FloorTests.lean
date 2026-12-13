import LogicUnity.Lanes.AstraA8.FloorClean

/-! Neither moving side can occur in the clean part below Floor.F.
Remote there has only pure endpoints and no redirection at the later cut. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

open LogicUnity.Lanes.AstraA7 (Floor.F Stages.startTape)
open RawUnderExact RawRelativeClosure RawNodeProjection

def InFloor (x : Checked) := Under Floor.F x.output

theorem floor_high_last (h : Under Floor.F (P++[q])) (s : Six (P++[q])) (hi : 3≤hd q) :
    P=landing ∧ q=([3,4,5,6],1) := by
  rcases floor_clean h s.2.1 with e|u
  · exact List.append_singleton_inj.mp e
  have n := s.1.base_len
  have len : 2≤P.length := by
    by_contra! sm
    have e := s.1.starts.eq_of_length_le (by change _≤2;simp;omega)
    have : q∈base := by rw [e];simp
    simp [base] at this
    rcases this with rfl|rfl <;> contradiction
  obtain ⟨a,_,eq⟩ := (pure_rows s.1).mp u P.length (by simp) len
  rw [List.getElem_append_right (by omega)] at eq
  simp only [Nat.sub_self] at eq
  change q=nodeRow a _ at eq
  rw [eq] at hi
  unfold nodeRow at hi
  split at hi <;> contradiction

theorem floor_no_moving (h : InFloor x) (i : ℕ) : ¬MovingTest i y x := by
  rintro ⟨_,_,_,_,q,T,r,k,w,_,_,read,_⟩
  obtain ⟨_,_,_,_,_,u,g,b,_⟩ := read
  have reach := Below.chain (Below.step u g) b
  have a := floor_high_last (under_trans h (below_under.mp reach)) w.1 w.2.1
  have size := w.2.2.1
  rw [a.2] at size
  contradiction

theorem floor_no_side (h : InFloor x) (s : Side) (i : ℕ) : ¬MovingSide s i y x :=
  fun e=>floor_no_moving h i e.1

theorem floor_exposed (h : InFloor x) (e : Exposed x) : Pure x.output := by
  rcases floor_clean h x.six.2.1 with eq|u
  · obtain ⟨t,m,_,z⟩ := e.1
    have a : mapRow x.op.f t∈x.output := List.mem_append_right _ (List.mem_map_of_mem m)
    rw [eq] at a
    have low : ∀ t∈floorEntry, LowSource (src t) (hd t) t.1.length := by unfold LowSource;decide
    have lt := low _ a
    have u := (row_mem x.test.valid (List.mem_append_right _ m)).choose_spec
    rw [x.test.ren.src t (x.test.supported t m _ (head_mem u)),x.test.ren.head] at lt
    exact (z (by simpa only [mapRow,List.length_map] using lt)).elim
  exact u

theorem floor_remote (h : InFloor x) (r : Remote y x) :
    Pure x.output ∧ Pure y.output ∧ ¬Redirects y := by
  have g := r.1.1
  have py := floor_exposed (x:=y) (under_trans h (below_under.mp g.below)) r.1.2.2.1
  refine ⟨floor_exposed h r.1.2.1,py,?_⟩
  intro move
  obtain ⟨q,b,_,hi,_,eq,_⟩ := g.copy_caller move
  obtain ⟨_,a⟩ := floor_high_last (under_trans h (below_under.mp b)) (Below.six x.six b) hi
  rw [a] at eq
  change y.op.H.length+1=4 at eq
  have l := r.2.1
  obtain ⟨t,m,_⟩ := r.1.2.1.1
  have b := x.test.ren.baseLen
  have k := x.test.ren.le
  have := List.length_pos_of_mem m
  rw [x.out_len] at l
  omega

theorem floor_remote_wf : WellFounded (InRegion InFloor Remote) := by
  have good (z : Checked) (a : Acc Growth z) : Acc (InRegion InFloor Remote) z := by
    induction a with
    | intro z _ ih => exact .intro _ fun y e=>ih y e.1.1.1
  constructor
  intro x
  refine .intro _ fun y e=>good y ?_
  by_contra n
  exact Checked.bad_output n ((ranked_iff_acc y.six.1).mp
    (floor_clean_rank e.2.2 y.six.1 y.six.2.1))

theorem floor_tests :
    (∀ i, WellFounded (InRegion InFloor (MovingSide .early i)) ∧
      WellFounded (InRegion InFloor (MovingSide .split i))) ∧ WellFounded (InRegion InFloor Remote) := by
  have wf (s i) : WellFounded (InRegion InFloor (MovingSide s i)) :=
    ⟨fun _=>.intro _ fun _ e=>(floor_no_side e.2.1 s i e.1).elim⟩
  exact ⟨fun i=>⟨wf _ i,wf _ i⟩,floor_remote_wf⟩

theorem floor_six_closure :
    ∀ X, Under Floor.F X → Six X → Raw.case X=.M → Ranked X.dropLast → Ranked X :=
  fun _ h s _ _=>floor_clean_rank h s.1 s.2.1

#print axioms floor_high_last
#print axioms floor_no_moving
#print axioms floor_no_side
#print axioms floor_exposed
#print axioms floor_remote
#print axioms floor_remote_wf
#print axioms floor_tests
#print axioms floor_six_closure
end LogicUnity.Lanes.AstraA8.Transform

