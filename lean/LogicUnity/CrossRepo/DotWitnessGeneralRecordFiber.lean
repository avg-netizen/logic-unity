import LogicUnity.CrossRepo.DotWitnessGeneralRecordRecurring
import LogicUnity.CrossRepo.RealizeCompletionSplitOrder
import LogicUnity.CrossRepo.RealizeCompletionLabels

/-! Exact identification of the numerical reply front with the
actual full-completion fiber over an admitted chart. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA.Raw AppFiniteSourceSupply AppRibbonCopy
open RealizeTapePointwise RealizeRowSolver RealizeAbstractTables
open RealizeQiUniversality RealizeQiComparison RealizeQiTrace RealizeQiLeast
open RealizeTapeRecognition RealizeCompletion
open RoadmapFront

theorem finite_term_row_iff (H:Leveled) {xs:List ℕ} {k p:ℕ} {w:LTerm}
    (small:∀ a∈xs,a<p+1):
    Row (p+1) w xs k ↔ RowActs (initial H) (term (initial H) (root H) w) xs k := by
  have sm (i:ℕ) (h:i<xs.length):xs[i]<p+1:=small _ (List.getElem_mem h)
  constructor
  · intro a
    refine ⟨⟨a.1.choose,(finite_critical H (sm 0 a.1.choose)).1 a.1.choose_spec⟩,?_⟩
    intro i hi
    exact (finite_image H (sm i (by omega)).le (sm (i+k) hi)).1 (a.2 i hi)
  · intro a
    refine ⟨⟨a.1.choose,(finite_critical H (sm 0 a.1.choose)).2 a.1.choose_spec⟩,?_⟩
    intro i hi
    exact (finite_image H (sm i (by omega)).le (sm (i+k) hi)).2 (a.2 i hi)

theorem WordMatch.reply_action {s:Signature} {p n:ℕ} {w:LTerm} {req:Fin n→ℕ}
    (H:Leveled) (bd:Bounded s p) (rb:ReqsBelow s req) (m:WordMatch s p w):
    ∀ i,actN (p+1) w (req i)=(initial H).act (term (initial H) (root H) w) (req i) := by
  intro i
  have b:=m.2.1
  have u:actN (p+1) w (req i)<p+1:=
    (actN_mono _ _ (rb i).le).trans_lt (b.trans_lt (Nat.lt_succ_self _))
  exact (finite_image H (((rb i).trans bd.2.1).le.trans (Nat.le_succ _))
    u).1 rfl |>.symm

theorem Slice.semantic_reply {s:Signature} {p n x:ℕ} {req:Fin n→ℕ}
    (H:Leveled) (bd:Bounded s p) (rb:ReqsBelow s req) (a:Slice s p x):
    Reply req p x=fun i=>(initial H).act (term (initial H) (root H) (numeral x)) (req i) := by
  funext i
  exact a.2.2.reply_action H bd rb i

variable {P:Pat} {k n p:ℕ} {xs pre:List ℕ} {req:Fin n→ℕ} {s:Step P k}
variable {v:Fin n→ℕ}

theorem real_fiber_iff (H:Leveled) (ad:Admitted P xs)
    (pin:(P[k]'s.fit).1.map (read xs)=pre++[p])
    (kp:0<(P[k]'s.fit).2) (kl:(P[k]'s.fit).2≤pre.length)
    (small:∀ t∈pre,t<p)
    (rq:(ask P k).map (read xs)=List.ofFn req)
    (rb:ReqsBelow (rowSignature pre (P[k]'s.fit).2) req):
    s.Feasible H xs (List.ofFn v) ↔ Feasible (rowSignature pre (P[k]'s.fit).2) req p v := by
  let l:=(P[k]'s.fit).2
  let S:=rowSignature pre l
  let pins:=pre++[p]
  have bd:Bounded S p:=rowSignature_bounded kp kl small
  have sm:∀ a∈pins,a<p+1:=by
    intro a ha
    rcases List.mem_append.mp ha with a|a
    · exact (small _ a).trans (Nat.lt_succ_self _)
    · exact (List.mem_singleton.mp a) ▸ Nat.lt_succ_self _
  constructor
  · intro h
    obtain ⟨w,row,answer⟩:=s.pure_feasible ad h
    rw [pin] at row
    have fin:Row (p+1) w pins l:=(finite_term_row_iff H sm).2 row
    have m:WordMatch S p w:=(rowSignature_iff kp kl w).1 fin
    let x:=evalL (p+1) w
    refine ⟨x,m.slice bd,?_⟩
    have ran:=evalL_range (p+1) w
    have eq:evalL (p+1) (numeral x)=evalL (p+1) w:=
      RealizeTapePointwise.numeral_at ran.1 ran.2
    have vals:Reply req p x=(fun i=>(initial H).act (term (initial H) (root H) w) (req i)):=by
      funext i
      exact ((RoadWitnessRigid.same_residue eq).2 _).trans (m.reply_action H bd rb i)
    rw [answerAt,rq,List.map_ofFn] at answer
    exact vals.trans (List.ofFn_injective answer)
  · rintro ⟨x,m,eq⟩
    have fin:Row (p+1) (numeral x) pins l:=(rowSignature_iff kp kl _).2 m.2.2
    refine ⟨term (initial H) (root H) (numeral x),?_,?_⟩
    · rw [pin]
      exact (finite_term_row_iff H sm).1 fin
    · rw [rq,List.map_ofFn]
      exact congrArg List.ofFn ((m.semantic_reply H bd rb).symm.trans eq)

#print axioms finite_term_row_iff
#print axioms WordMatch.reply_action
#print axioms real_fiber_iff
end LogicUnity.CrossRepo.DotWitnessGeneralRecord
