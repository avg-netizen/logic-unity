import LogicUnity.Lanes.AstraA8.ReplicaCrossing

/-! One crossing condition for both moving cases. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

theorem MovingName.replica (e : MovingName i y x) (bad : ¬A y.output) :
    ∃ T k K d, x.op.K<+:T ∧ T<+:y.op.K ∧ T.length<y.op.f i ∧
      let p := x.op.f i
      Replica p (T.take (p-1)) K (T.drop (p-1)) d ∧
      Below x.output (Repeated p T k) ∧
      placed K p d (T.drop (p-1))<+:Repeated p T k ∧
      ¬A (placed K p d (T.drop (p-1))) := by
  obtain ⟨q,w,f,after,read,_⟩ := e.wide bad
  obtain ⟨⟨T,r,k,kt,ty,far,_,_,reach,g,b,_⟩,_⟩ := e.retain bad w f read after
  have s := six_step (Below.six x.six reach) g
  have n := fun ok=>f.fail (below_rank s.1 s.2.1 ok b).2.2.1
  have a := six_closed.pre y.six (List.prefix_append ..) y.test.right
  have baseT := x.test.right.trans kt
  have lo : 3≤x.op.f i := by have := x.test.ren.baseLen;have := e.2.2.1;omega
  obtain ⟨K,d,r,sub,no⟩ := replica_repeat (n:=k) (six_closed.pre a ty baseT)
    (acc_pre a.1 a.2.1 y.test.start baseT ty) lo ((e.used bad).2.trans kt.length_le) s n
  exact ⟨T,k,K,d,kt,ty,far,r,.step reach g,sub,no⟩

theorem MovingName.crossing (e : MovingName i y x) (bad : ¬A y.output) :
    ∃ p H K V d B t, p≤x.op.f i ∧ x.op.K<+:K ∧ ActiveCross p H K V d B t ∧
      Below x.output (placed K p d V) ∧
      Failure (placed K p d B) (mapRow (sh p d) t) := by
  obtain ⟨T,k,J,a,kt,_,_,rep,reach,pre,no⟩ := e.replica bad
  have sub := rep.2.2.2.2.1
  rw [List.take_append_drop] at sub
  obtain ⟨p,H,K,V,d,B,t,l,h,c,b,f⟩ := rep.active no
  exact ⟨p,H,K,V,d,B,t,l,kt.trans (sub.trans h),c,
    Below.chain (.pre reach pre rep.2.2.2.2.2.2.2.1.starts) b,f⟩

theorem MovingName.paid (e : MovingName i y x) (h : CrossingTest (Below x.output)) :
    A y.output := by
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,c,b,f⟩ := e.crossing bad
  exact f.fail (h _ _ _ _ _ _ _ c b)

abbrev AllCrossings := CrossingTest (fun _=>True)

theorem AllCrossings.localize (h : AllCrossings) (P : Pat) : CrossingTest (Below P) :=
  fun _ _ _ _ _ _ _ e _=>h _ _ _ _ _ _ _ e trivial

theorem AllCrossings.moving (h : AllCrossings) (i : ℕ) : WellFounded (MovingName i) := by
  rw [moving_iff,wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨w,t⟩
  exact Checked.bad_output (x:=w 1) (not_acc_iff_exists_descending_chain.mpr
    ⟨fun j=>w (1+j),rfl,fun j=>(t (1+j)).1.1.1.1⟩) ((t 0).1.paid (h.localize _))

theorem AllCrossings.side (h : AllCrossings) (s : Side) (i : ℕ) :
    WellFounded (MovingSide s i) := (h.moving i).mono fun _ _ a=>a.1.1

theorem all_crossings_of_late (h : LateClosure Six) : AllCrossings := by
  apply replicas_iff.mpr
  intro p H K V d r
  have s := r.2.2.2.2.2.2.2
  exact (ranked_iff_acc s.1).mp ((clean_iff_lateClosure six_closed).mpr h _ s.1 s.2.1 s)

theorem crossing_remote : LateClosure Six ↔ AllCrossings ∧ WellFounded Remote :=
  ⟨fun h=>⟨all_crossings_of_late h,(after_stationary.mp h).2⟩,
    fun ⟨h,w⟩=>after_stationary.mpr ⟨h.moving,w⟩⟩

#print axioms MovingName.replica
#print axioms MovingName.crossing
#print axioms MovingName.paid
#print axioms AllCrossings.localize
#print axioms AllCrossings.moving
#print axioms AllCrossings.side
#print axioms all_crossings_of_late
#print axioms crossing_remote
end LogicUnity.Lanes.AstraA8.Transform

