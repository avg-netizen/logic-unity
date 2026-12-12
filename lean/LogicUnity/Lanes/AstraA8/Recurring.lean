import LogicUnity.Lanes.AstraA8.Anchor

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption Frames Frames.Saved
open RawPairWords (Word L)
namespace Reentry
open Tower.Stack
variable {x y : Point} {z i : Config}

def lastFace (i : Config) (n : ℕ) := face i.b (i.b+3) (i.b+4+count n)

theorem face_data (f : OK i) (n : ℕ) :
    let q := lastFace i n
    (code (resumed i n)).getLast?=some q ∧ src q=i.b+3 ∧ hd q=0 ∧
    cost (src q) (hd q)=0 ∧ stamp q=(8,4,[0,1,2,3,i.b,i.b+3]) := by
  intro q
  have h := f.pos
  have l := f.lt
  refine ⟨?_,rfl,rfl,by simp [cost,q,lastFace,face,hd],?_⟩
  · let w := L.ptr 4 :: List.replicate (count n) (.pair 4 7)
    have eq : (resumed i n).w=w++[.pair 4 7] := by
      simp only [resumed,←count_eq,w,List.cons_append,List.replicate_succ']
    change (showAt i.U i.h i.b (resumed i n).w).getLast?=_
    rw [eq,snoc,List.getLast?_concat]
    simp [q,letter,addr,w,lastFace,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    congr 1;omega
  change (8,4,[0,1,2,3,i.b,i.b+3,i.b+4+count n,i.b+4+count n+1].filter
    (fun x=>decide (x≤ i.b+3)))=_
  simp [show ¬i.b+4+count n≤ i.b+3 by omega,show ¬i.b+4+count n+1≤ i.b+3 by omega]

theorem cycle (g : First i) {n : ℕ} (r : Route z (resumed i n)) (e : z.w=[.ptr 4])
    (m k : ℕ) :
    let t : Second z := ⟨i,n,g,r,e⟩
    ∃ b y, Request (interpret (ResumeAt i)) boundaryJob ∧
      Request b (interpret (ResumeAt i)) ∧ Request (lower t m k) b ∧
      Request (interpret (ResumeAt (restored y))) (lower t m k) ∧
      Tower.End y ∧ y.g < i.h ∧ Tower.baseOf z m <+: y.U ∧
      i.b+3*count m ≤ y.b ∧ i.b<y.b ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j)) (code (resumed i n)) ∧
        (resumed (restored y) j).w=(resumed i j).w ∧
        control (resumed (restored y) j).w=control (resumed i j).w := by
  intro t
  obtain ⟨b,b1,b2,_⟩ := dispatch g r e m k
  obtain ⟨u,eq,_⟩ := Tower.local_save (local_resume _ _) r
  change i.h=z.h at eq
  change i.U <+: z.U at u
  obtain ⟨a,p,ex,keep⟩ := Tower.opens (Tower.initial t m k).1
    (w:=List.replicate (2^(k+1)) _) rfl
  obtain ⟨x,s,lt,w,ux⟩ := load_below t p ex
  obtain ⟨y,d,stop,pre,gy⟩ := finish s.1
  have low := gy.trans_lt (lt.trans_eq eq.symm)
  have endy : Tower.End y := ⟨x,s,d,stop⟩
  have f := (at_ptr t.ok e).2 m
  have prod : Produces (Donors.family t m k) (printAt x) :=
    ⟨a,⟨p,ex⟩,control_rank f,w.symm⟩
  have kept : Tower.baseOf z m <+: y.U := by
    rw [ux] at pre
    simpa [Tower.startAt,Tower.donor] using keep.trans pre
  have size : i.b+3*count m≤y.b := by
    have ly : y.U.length+1=y.b := endy.ok.atU
    have lf : (Tower.baseOf z m).length+1=z.b+3*count m := f.atU
    have := g.ok.atU
    have := t.ok.atU
    have := kept.length_le
    have := u.length_le
    omega
  refine ⟨b,y,resume_request g,b1,b2,⟨_,⟨y,low.trans_eq eq,rfl,
    x,y,s,prod,d,stop,rfl⟩,fun _=>Iff.rfl⟩,endy,low,kept,size,?_,?_⟩
  · have := count_eq m
    have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    omega
  intro j
  refine ⟨?_,rfl,rfl⟩
  obtain ⟨fit,ps⟩ := route s.1 d
  obtain ⟨ok,h⟩ := decode fit stop
  rw [←h,w] at ps
  have q := (Donors.path (Tower.initial t m k).1 p).2
  have pt : Calls (Tower.tape a) (spill z m k) := by
    rw [←(Tower.initial t m k).2]
    rcases q with rfl|q
    · exact .refl
    exact q.to_reflTransGen
  have edge := ((open_root f).call k).trans ((at_ptr t.ok e).1.call m)
  have child := (resume g.ok g.choose_spec.2.2).2 n
  exact prepend ((resume ok rfl).1.call j)
    (ps.trans (pt.trans (edge.to_reflTransGen.trans (calls child r))))

theorem lower_test : FourTest ↔
    ∀ z, ∀ t : Second z, ∀ m k, Acc Request (lower t m k) := by
  rw [Donors.donor_requests]
  exact forall_congr' fun z=>forall_congr' fun t=>forall_congr' fun m=>forall_congr'
    fun k=>acc_iff.trans (acc_iff (o:=lower t m k)).symm

#print axioms face_data
#print axioms cycle
#print axioms lower_test
end Reentry
end LogicUnity.Lanes.AstraA8.Joint
