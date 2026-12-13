import LogicUnity.Lanes.AstraA7.OrbitAnchoredTwo

/-! The symbolic opening of two pairs works over an
arbitrary realizing archive before the anchored
site. Uniform readiness of the final copied block
comes from the new reflected W8 seed. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7)
variable {i : ℕ} {l : Site} {H : Pat}

def twoBefore (l : Site) (i : ℕ) : Pat :=
  duo l i++[rowNode l i (i+2),capRow l i (i+2) (i+3),
    rowNode l (i+2) (i+4),faceRow l i (i+2) (i+4) (i+5)]

def twoCap (l : Site) (i : ℕ) : R :=
  Stages.cap [l.h,l.b,l.c,i] (i+2) (i+4) 2

def twoWrite (i : ℕ) : Pat := duoAt (i+2) (i+4) (i+5) (i+6)

theorem two_left_template (l : Site) (i : ℕ) :
    Stages.block [l.h,l.b] l.c i 0 1=duo l i := rfl

theorem two_middle_template (l : Site) (i : ℕ) :
    Stages.block [l.h,l.b,l.c] i (i+2) 1 0=
      [rowNode l i (i+2),capRow l i (i+2) (i+3)] := rfl

theorem two_right_template (l : Site) (i : ℕ) :
    Stages.block [l.h,l.b,l.c,i] (i+2) (i+4) 2 0=
      [rowNode l (i+2) (i+4),faceRow l i (i+2) (i+4) (i+5),twoCap l i] := rfl

set_option maxHeartbeats 1500000 in
theorem two_cap_copy (pin : H.length+1=i) (late : l.c < i) :
    copied (H++twoBefore l i++[twoCap l i])=some (H++twoBefore l i++twoWrite i) := by
  obtain ⟨hb,bc,l2⟩ := l.ord
  let P := H++twoBefore l i
  let q := twoCap l i
  have long : 2 ≤ P.length := by simp [P,twoBefore,duo]
  have snapshot : ((P++[q]).drop (i-1)).take 2=duo l i := by
    unfold P twoBefore
    simp only [List.append_assoc]
    rw [show i-1=H.length by omega,List.drop_left,List.take_append_of_le_length (by simp [duo])]
    rfl
  rw [show H++twoBefore l i++[twoCap l i]=P++[q] from rfl,copied_concat (by omega : P.length≠1),copiedWith]
  have ex : q.1=[l.h,l.b,l.c,i,i+2,i+4,i+5,i+6,i+7] := by
    simp [q,twoCap,Stages.cap,List.range']
  have step : q.2=4 := rfl
  have p0 : fromEnd q.1 (q.2+2)=i := by rw [ex,step];rfl
  have p1 : fromEnd q.1 (q.2+1)=i+2 := by rw [ex,step];rfl
  change (if q.1.length < q.2+2 ∨ fromEnd q.1 (q.2+2)<1 then none else _)=_
  rw [if_neg (by rw [p0,ex,step];simp;omega),p0,p1,show i+2-i=2 by omega]
  rw [List.dropLast_concat,snapshot]
  have action :
      optMap (fun r : R=>(ap r.1 q.1 q.2).map (fun s=>(s,r.2))) (duo l i)=some (twoWrite i) := by
    rw [ex,step]
    unfold twoWrite duoAt duo rowRoot translated row w5 Stages.pair
    simp only [ap,optMap,fromEnd,List.length_cons,List.length_nil,List.getD_cons_succ,List.getD_cons_zero,
      show ¬ ((9:ℕ) < 6 ∨ i=0) by omega,if_false,apEntry]
    grind
  rw [action]
  rfl

theorem two_cap_M (pin : H.length+1=i) (late : l.c < i)
    (_v : Valid (H++twoBefore l i++[twoCap l i])) (st : Stable (H++twoBefore l i)) :
    Raw.case (H++twoBefore l i++[twoCap l i])=.M ∧
      M (H++twoBefore l i++[twoCap l i])=some (H++twoBefore l i++twoWrite i) := by
  obtain ⟨hb,bc,l2⟩ := l.ord
  let P := H++twoBefore l i
  have cp := two_cap_copy pin late (l:=l)
  have len : P.length=i+5 := by simp [P,twoBefore,duo] <;> omega
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];change P.length+1≠2;omega),
      cp,if_neg (by simp),kind_concat (by change P.length≠1;omega)]
    simp [twoCap,Stages.cap,List.range']
  have out : Stable (P++twoWrite i) := by
    intro T r mr sr
    rcases List.mem_append.mp mr with old|new
    · rw [List.append_assoc]
      exact st _ _ old sr
    simp only [twoWrite,duoAt,List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with rfl|rfl
    · apply triv_of_predecessor (r:=w5 (i+2) (i+4) (i+5) (i+6))
      · show i+4 < i+5
        omega
      change predecessor ((P++twoWrite i)++T) (i+5) ≤ i+4
      unfold predecessor
      rw [List.getD_append _ _ _ _ (by simp only [List.length_append];omega),
        List.getD_append _ _ _ _ (by omega)]
      have anchor : P.getD (i+5-1) ([],0)=faceRow l i (i+2) (i+4) (i+5) := by
        have tail : i+5-1=H.length+5 := by omega
        change (H++twoBefore l i).getD _ _=_
        rw [tail,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
        rfl
      rw [anchor]
      change i+4 ≤ i+4
      exact le_rfl
    · simp [Stages.pair,suitable] at sr
  exact M_of_triv cp (by simpa only [List.append_nil] using out [])


private theorem mRaw {P Q : Pat} (c : Raw.case P=.M) (e : M P=some Q) :
    rawStep P 0=some Q := by simp [rawStep,c,e]

/-- The two-pair packet has exactly three
deterministic opening calls, with no flexibility
in the rank equivalence used to discharge them. -/
theorem two_start_branch (pin : H.length+1=i) (late : l.c < i)
    (v : Valid (H++Stages.block [l.h,l.b] l.c i 0 2))
    (s : Stable (H++Stages.block [l.h,l.b] l.c i 0 2)) :
    Branch (H++Stages.block [l.h,l.b] l.c i 0 2) (fun _=>H++twoBefore l i++twoWrite i) := by
  obtain ⟨hb,bc,l2⟩ := l.ord
  let X := H++Stages.block [l.h,l.b] l.c i 0 2
  let D := H++duo l i
  let Y := D++Stages.block [l.h,l.b,l.c] i (i+2) 1 1
  let Z := H++twoBefore l i++[twoCap l i]
  let F := H++twoBefore l i++twoWrite i
  have first : Raw.case X=.M ∧ M X=some Y := by
    have sd : Stable (H++Stages.block [l.h,l.b] l.c i 0 1) := by
      apply stable_prefix v s
      rw [Stages.splitLast (q:=1),←List.append_assoc]
      exact List.prefix_append ..
    have g := Stages.grow (j:=0) (q:=1) pin (by rfl) (by simp; omega) late (by omega) v sd
    change Raw.case X=.M ∧ M X=some
      (H++Stages.block [l.h,l.b] l.c i 0 1++Stages.block [l.h,l.b,l.c] i (i+2) 1 1) at g
    rw [two_left_template] at g
    exact g
  have r1 := mRaw first.1 first.2
  have vy := raw_call_valid v r1
  have sy := raw_stable v s ⟨0,r1⟩
  have second : Raw.case Y=.M ∧ M Y=some Z := by
    have dlen : D.length+1=i+2 := by simp [D,duo];omega
    have sd : Stable (D++Stages.block [l.h,l.b,l.c] i (i+2) 1 0) := by
      apply stable_prefix vy sy
      change _ <+: D++Stages.block [l.h,l.b,l.c] i (i+2) 1 (0+1)
      rw [Stages.splitLast (q:=0),←List.append_assoc]
      exact List.prefix_append ..
    have g := Stages.grow (j:=1) (q:=0) dlen (by rfl) (by simp;omega)
      (show i < i+2 by omega) (show 3 ≤ i+2 by omega) vy sd
    change Raw.case Y=.M ∧ M Y=some
      (D++Stages.block [l.h,l.b,l.c] i (i+2) 1 0++
        Stages.block [l.h,l.b,l.c,i] (i+2) (i+2+(1+1+0)) 2 0) at g
    simpa only [D,Z,twoBefore,two_middle_template,two_right_template,List.append_assoc,
       List.cons_append,List.nil_append,show i+2+(1+1+0)=i+4 by omega] using g
  have r2 := mRaw second.1 second.2
  have vz := raw_call_valid vy r2
  have sz := raw_stable vy sy ⟨0,r2⟩
  have third : Raw.case Z=.M ∧ M Z=some F :=
    two_cap_M pin late vz (stable_prefix vz sz (List.prefix_append ..))
  have r3 := mRaw third.1 third.2
  refine ⟨fun _=>?_,?_⟩
  · exact (.single ⟨0,r3⟩ : Relation.TransGen (RawCallOrder.StepR rawStep) F Z).trans
      ((.single ⟨0,r2⟩ : Relation.TransGen (RawCallOrder.StepR rawStep) Z Y).trans
        (.single ⟨0,r1⟩))
  · have eq := (transRank first.1 first.2).trans
      ((transRank second.1 second.2).trans (transRank third.1 third.2))
    exact eq.trans ⟨fun p _=>p,fun p=>p 0⟩

#print axioms two_cap_copy
#print axioms two_cap_M
#print axioms two_start_branch
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
