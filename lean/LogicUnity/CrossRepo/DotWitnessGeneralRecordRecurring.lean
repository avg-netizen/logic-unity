import LogicUnity.CrossRepo.DotWitnessGeneralRecordActual
import LogicUnity.CrossRepo.RealizeCompletionForcedSplit

/-! A single free pivot before the last source makes every
attainable reply recur at arbitrarily late fresh records.
This is the unrestricted finite-signature form of the split
mechanism. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply RealizeTapePointwise
open RealizeCompletion.Raised (move move_self project_hit)

def FreePivot {n:ℕ} (s:Signature) (req:Fin n→ℕ) (j:ℕ):Prop :=
  s.crit≤s.lastSource ∧ j<s.lastSource ∧
    (∀ a∈s.fixed,a.1<j) ∧ ∀ i,req i<j

theorem FreePivot.requests {n:ℕ} {s:Signature} {req:Fin n→ℕ} {j:ℕ}
    (free:FreePivot s req j):ReqsBelow s req:=fun i=>(free.2.2.2 i).trans free.2.1

theorem Slice.before_any {s:Signature} {n z x j:ℕ} {req:Fin n→ℕ}
    (H:Leveled) (bd:Bounded s z) (sl:Slice s z x) (free:FreePivot s req j)
    (moving:s.lastSource<actN (z+1) (numeral x) j):
    ∃ K,∀ p>K,∃ y,Slice s p y∧y+2^z<2^p∧Reply req p y=Reply req z x := by
  let w:=numeral x
  let r:=actN (z+1) w j
  have mr:WordMatch s z w:=sl.2.2
  have rz:r<z:=by
    have t:=actN_strict_active free.2.1
      ((actN_mono (z+1) w free.2.1.le).trans_lt (mr.2.1.trans_lt (Nat.lt_succ_self _)))
    exact t.trans_eq mr.2.1
  obtain ⟨K,t⟩:=RealizeCompletion.triple_above H rz
  refine ⟨max K z,?_⟩
  intro p hi
  have zp:z<p:=(le_max_right _ _).trans_lt hi
  have rN:r<p+1:=rz.trans ((zp.trans (Nat.lt_succ_self _)))
  obtain ⟨g,gc,gr,gz⟩:=(triple_iff rN (zp.trans (Nat.lt_succ_self _))
    (Nat.lt_succ_self p)).1 (t p ((le_max_left _ _).trans_lt hi))
  have rb:s.lastSource<r:=moving
  have wj:actN (p+1) w j=r:=project_hit zp.le rfl rz.le
  have wb:actN (p+1) w s.lastSource=z:=project_hit zp.le mr.2.1 le_rfl
  have wc:sigN (p+1) w=s.crit:=project_sig_hit zp.le mr.1 bd.1.le
  have jr:j<r:=free.2.1.trans rb
  have early:evalL (p+1) (.dot g w)+2^z<2^p:=
    (RealizeRowSolver.split_order wj wb gc gr gz jr bd.2.1 rz (Nat.lt_succ_self _)).1
  have keep (a:ℕ) (aj:a<j):actN (p+1) (.dot g w) a=actN (z+1) w a:=by
    have ar:actN (z+1) w a<r:= actN_strict_active aj (by
      exact (actN_mono _ _ aj.le).trans_lt (rz.trans (Nat.lt_succ_self _)))
    have eq:actN (p+1) w a=actN (z+1) w a:=project_hit zp.le rfl (ar.trans rz).le
    have e:=actN_app (p+1) g w a
    rw [actN_fix ((aj.trans jr).trans_eq gc.symm),eq,
      actN_fix (ar.trans_eq gc.symm)] at e
    exact e
  have gc':sigN (p+1) (.dot g w)=s.crit:=by
    rw [sigN_app,wc,actN_fix ((free.1.trans_lt rb).trans_eq gc.symm)]
  have gp':actN (p+1) (.dot g w) s.lastSource=p:=by
    have e:=actN_app (p+1) g w s.lastSource
    rw [actN_fix (rb.trans_eq gc.symm),wb,gz] at e
    exact e
  have m':WordMatch s p (.dot g w):=
    ⟨gc',gp',fun a ha=>(keep a.1 (free.2.2.1 a ha)).trans (mr.2.2 a ha)⟩
  let y:=evalL (p+1) (.dot g w)
  have ys:=m'.slice (bd.mono zp.le)
  refine ⟨y,ys,early,?_⟩
  funext i
  have ran:=evalL_range (p+1) (.dot g w)
  exact ((RoadWitnessRigid.same_residue (RealizeTapePointwise.numeral_at ran.1 ran.2)).2 _).trans
    (keep _ (free.2.2.2 i))

theorem Slice.recurring {s:Signature} {n z x j:ℕ} {req:Fin n→ℕ}
    (H:Leveled) (bd:Bounded s z) (sl:Slice s z x) (free:FreePivot s req j)
    (moving:s.lastSource<actN (z+1) (numeral x) j) (N:ℕ):
    ∃ t>N,∃ y,Low s t y∧Reply req t y=Reply req z x := by
  let b:=max N z
  have zb:z≤b:=le_max_right _ _
  let w:=move z b x
  have sw:Slice s b w:=sl.transport bd zb
  have keep:=sl.reply_transport bd zb free.requests
  let req' : Fin 1→ℕ:=fun _=>j
  have keepj:=congrFun (sl.reply_transport (req:=req') bd zb (fun _=>free.2.1)) (0:Fin 1)
  change actN (b+1) (numeral w) j=actN (z+1) (numeral x) j at keepj
  obtain ⟨K,before⟩:=sw.before_any H (bd.mono zb) free (keepj.symm ▸ moving)
  let p:=max K b+1
  have bp:b<p:=Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨v,sv,early,reply⟩:=before p (Nat.lt_succ_of_le (le_max_left _ _))
  obtain ⟨t,bt,tp,y,sy,low,eq⟩:=sv.retract (bd.mono zb) bp.le
  have strict:b<t:=bt.lt_of_ne (by
    intro e
    subst t
    have :=pow_le tp
    unfold move at eq
    omega)
  refine ⟨t,(le_max_left _ _).trans_lt strict,y,⟨sy,low.resolve_left strict.ne'⟩,?_⟩
  have tr:=sy.reply_transport (bd.mono (zb.trans bt)) tp free.requests
  rw [eq,tr] at reply
  exact reply.trans keep

#print axioms Slice.before_any
#print axioms Slice.recurring
end LogicUnity.CrossRepo.DotWitnessGeneralRecord
