import LogicUnity.CrossRepo.DotWitnessGeneralRecordStabilization
import LogicUnity.CrossRepo.RealizeRowSolverOrder

/-! Exact link to the actual positive-row witness solver.
No special shape or stride, beyond a single varying last pin. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeTapePointwise RealizeRowSolver

def rowSignature (xs:List ℕ) (k:ℕ):Signature :=
  ⟨xs.getD 0 0,xs.getD (xs.length-k) 0,
   (List.range (xs.length-k)).map fun i=>(xs.getD i 0,xs.getD (i+k) 0)⟩

private theorem get_before_last {xs:List ℕ} {p i:ℕ} (h:i<xs.length):
    (xs++[p])[i]'(by simp;omega)=xs.getD i 0 := by
  rw [List.getElem_append_left h,List.getD_eq_getElem _ _ h]

private theorem get_last_pin (xs:List ℕ) (p:ℕ):
    (xs++[p])[xs.length]'(by simp)=p := by simp

theorem rowSignature_bounded {xs:List ℕ} {k p:ℕ}
    (kp:0<k) (kl:k≤xs.length) (small:∀ a∈xs,a<p):
    Bounded (rowSignature xs k) p := by
  have pos:0<xs.length:=kp.trans_le kl
  have ls:xs.length-k<xs.length:=by omega
  have get (i:ℕ) (l:i<xs.length):xs.getD i 0<p:=by
    rw [List.getD_eq_getElem _ _ l]
    exact small _ (List.getElem_mem l)
  refine ⟨get 0 pos,get _ ls,?_⟩
  intro a ha
  obtain ⟨i,il,rfl⟩:=List.mem_map.mp ha
  have il':i<xs.length-k:=List.mem_range.mp il
  exact ⟨get i (by omega),get (i+k) (by omega)⟩

theorem rowSignature_iff {xs:List ℕ} {k p:ℕ} (kp:0<k) (kl:k≤xs.length) (w:LTerm):
    Row (p+1) w (xs++[p]) k ↔ WordMatch (rowSignature xs k) p w := by
  have pos:0<xs.length:=kp.trans_le kl
  let j:=xs.length-k
  have ji:j<xs.length:=by unfold j;omega
  have je:j+k=xs.length:=Nat.sub_add_cancel kl
  constructor
  · intro a
    have c:=a.1.choose_spec
    rw [get_before_last pos] at c
    have last:=a.2 j (by simp [je])
    rw [get_before_last ji] at last
    have top:(xs++[p])[j+k]'(by simp [je])=p:=by simp [je]
    rw [top] at last
    refine ⟨c,last,?_⟩
    intro pair hp
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    have r:i<xs.length-k:=List.mem_range.mp hi
    have e:=a.2 i (by simp;omega)
    rw [get_before_last (by omega:i<xs.length),get_before_last (by omega:i+k<xs.length)] at e
    exact e
  · intro a
    refine ⟨⟨by simp,?_⟩,?_⟩
    · rw [get_before_last pos]
      exact a.1
    intro i h
    have le:i≤j:=by simp at h;unfold j;omega
    rcases le.lt_or_eq with lt|rfl
    · have v:=a.2.2 (xs.getD i 0,xs.getD (i+k) 0)
        (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)
      rw [get_before_last (by unfold j at lt;omega:i<xs.length),
        get_before_last (by unfold j at lt;omega:i+k<xs.length)]
      exact v
    · rw [get_before_last ji]
      have top:(xs++[p])[j+k]'(by simp [je])=p:=by simp [je]
      rw [top]
      exact a.2.1

theorem rowSolver_first_signature {xs:List ℕ} {k p:ℕ} {w:LTerm}
    (kp:0<k) (kl:k≤xs.length) (small:∀ a∈xs,a<p)
    (sol:witness (xs++[p]) k=some w):
    First (rowSignature xs k) p (evalL (p+1) w) := by
  have bd:=rowSignature_bounded kp kl small
  have max:∀ a∈(xs++[p]),a≤p:=by
    intro a h
    rcases List.mem_append.mp h with left|right
    · exact (small a left).le
    · exact (List.mem_singleton.mp right).le
  have spec:=witness_first sol (List.mem_append_right xs (by simp)) max
  have matched:WordMatch (rowSignature xs k) p w:=(rowSignature_iff kp kl w).1 spec.1
  refine ⟨matched.slice bd,?_⟩
  intro x hx
  have hx':Slice (rowSignature xs k) p x:=hx
  have wf:Row (p+1) (numeral x) (xs++[p]) k:=(rowSignature_iff kp kl _).2 hx'.2.2
  exact (spec.2 _ wf).trans_eq (RealizeTapePointwise.numeral_at hx'.1
    (hx'.2.1.le.trans (pow_le (Nat.le_succ _))))

theorem rowSolver_reply_eq {xs:List ℕ} {k p n:ℕ} {w:LTerm} {req:Fin n→ℕ}
    (_sol:witness (xs++[p]) k=some w) (_small:∀ a∈xs,a<p):
    Reply req p (evalL (p+1) w)=fun i=>actN (p+1) w (req i) := by
  -- This equality actually holds for every word, whether selected or not.
  have ran:=evalL_range (p+1) w
  funext i
  exact (RoadWitnessRigid.same_residue (RealizeTapePointwise.numeral_at ran.1 ran.2)).2 _

#print axioms rowSignature_iff
#print axioms rowSolver_first_signature
#print axioms rowSolver_reply_eq
end LogicUnity.CrossRepo.DotWitnessGeneralRecord
