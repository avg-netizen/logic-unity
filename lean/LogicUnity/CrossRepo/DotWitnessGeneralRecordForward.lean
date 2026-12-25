import LogicUnity.CrossRepo.DotWitnessGeneralRecordFiber
import LogicUnity.CrossRepo.RealizeCompletionMinimal

/-! Numerical Pareto minimality is precisely actual forward
minimality on a supplied minimal input chart. -/
namespace LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA.Raw AppFiniteSourceSupply AppRibbonCopy
open RealizeTapePointwise RealizeRowSolver RealizeAbstractTables
open RealizeQiUniversality RealizeQiComparison RealizeQiTrace RealizeQiLeast
open RealizeTapeRecognition RealizeCompletion
open RoadmapFront

theorem tuple_order {n:ℕ} (u v:Fin n→ℕ):
    List.Forall₂ (·≤·) (List.ofFn u) (List.ofFn v) ↔ u≤v := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨_,h⟩ i
    simpa using h i.1 (by simpa using i.2) (by simpa using i.2)
  · intro h
    refine ⟨by simp,fun i hi h'i=>?_⟩
    simpa using h ⟨i,by simpa using hi⟩

theorem list_represented {n:ℕ} {xs:List ℕ} (len:xs.length=n):
    ∃ u:Fin n→ℕ,List.ofFn u=xs := by
  subst n
  exact ⟨fun i=>xs[i],List.ofFn_get xs⟩

variable {P:Pat} {k n p:ℕ} {xs pre:List ℕ} {req:Fin n→ℕ} {s:Step P k}
variable {v:Fin n→ℕ}

theorem actual_minReply_iff (H:Leveled) (ad:Admitted P xs)
    (pin:(P[k]'s.fit).1.map (read xs)=pre++[p])
    (kp:0<(P[k]'s.fit).2) (kl:(P[k]'s.fit).2≤pre.length)
    (small:∀ t∈pre,t<p)
    (rq:(ask P k).map (read xs)=List.ofFn req)
    (rb:ReqsBelow (rowSignature pre (P[k]'s.fit).2) req):
    s.MinReply H xs (List.ofFn v) ↔
      Minimal (Feasible (rowSignature pre (P[k]'s.fit).2) req p) v := by
  have fiber (u:Fin n→ℕ):s.Feasible H xs (List.ofFn u) ↔
    Feasible (rowSignature pre (P[k]'s.fit).2) req p u:=
    real_fiber_iff H ad pin kp kl small rq rb
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨(fiber v).1 ok,fun u f le=>?_⟩
    have e:=h _ ((fiber u).2 f) ((tuple_order u v).2 le)
    exact (List.ofFn_injective e) ▸ le_rfl
  · rintro ⟨ok,h⟩
    refine ⟨(fiber v).2 ok,fun ys f le=>?_⟩
    have len:(ask P k).length=n:=by simpa using congrArg List.length rq
    obtain ⟨u,rfl⟩:=list_represented (f.len.trans len)
    have uv: u≤v:=(tuple_order _ _).1 le
    exact congrArg List.ofFn (le_antisymm uv (h ((fiber u).1 f) uv))

theorem actual_choice_first (H:Leveled) (ad:Admitted P xs)
    (pin:(P[k]'s.fit).1.map (read xs)=pre++[p])
    (kp:0<(P[k]'s.fit).2) (kl:(P[k]'s.fit).2≤pre.length)
    (small:∀ t∈pre,t<p):
    First (rowSignature pre (P[k]'s.fit).2) p (evalL (p+1) (choice P k xs)) := by
  have sol:=choice_at ad s.fit
  rw [test,pin] at sol
  exact rowSolver_first_signature kp kl small sol

theorem actual_chosen_reply (H:Leveled) (ad:Admitted P xs)
    (pin:(P[k]'s.fit).1.map (read xs)=pre++[p])
    (kp:0<(P[k]'s.fit).2) (kl:(P[k]'s.fit).2≤pre.length)
    (small:∀ t∈pre,t<p) (rq:(ask P k).map (read xs)=List.ofFn req)
    (rb:ReqsBelow (rowSignature pre (P[k]'s.fit).2) req):
    chosen H P k xs = List.ofFn (Reply req p (evalL (p+1) (choice P k xs))) := by
  let S:=rowSignature pre (P[k]'s.fit).2
  have bd:Bounded S p:=rowSignature_bounded kp kl small
  have f:=actual_choice_first (s:=s) H ad pin kp kl small
  let w:=choice P k xs
  have ran:=evalL_range (p+1) w
  have eq:evalL (p+1) (numeral (evalL (p+1) w))=evalL (p+1) w:=
    RealizeTapePointwise.numeral_at ran.1 ran.2
  have m:WordMatch S p w:=(WordMatch.same eq).1 f.1.2.2
  rw [chosen,rq,List.map_ofFn]
  congr 1
  funext i
  change image H (pure w) (req i)=actN (p+1) (numeral (evalL (p+1) w)) (req i)
  rw [←image_eq H,build,eval_pure]
  exact (m.reply_action H bd rb i).symm.trans ((RoadWitnessRigid.same_residue eq).2 _).symm

theorem actual_forward_iff (H:Leveled) (front:xs∈RoadmapFront.front H P)
    (pin:(P[k]'s.fit).1.map (read xs)=pre++[p])
    (kp:0<(P[k]'s.fit).2) (kl:(P[k]'s.fit).2≤pre.length)
    (small:∀ t∈pre,t<p) (rq:(ask P k).map (read xs)=List.ofFn req)
    (rb:ReqsBelow (rowSignature pre (P[k]'s.fit).2) req):
    forward H P k xs∈RoadmapFront.front H (target P k) ↔
      Minimal (Feasible (rowSignature pre (P[k]'s.fit).2) req p)
        (Reply req p (evalL (p+1) (choice P k xs))) := by
  have ad:=((exact_front H).1 front).1
  have a:=actual_chosen_reply (s:=s) H ad pin kp kl small rq rb
  rw [←actual_minReply_iff H ad pin kp kl small rq rb,←a,s.preservation_iff front,
    Step.MinReply,and_iff_right (s.chosen_ok H ad)]

#print axioms tuple_order
#print axioms actual_minReply_iff
#print axioms actual_choice_first
#print axioms actual_chosen_reply
#print axioms actual_forward_iff
end LogicUnity.CrossRepo.DotWitnessGeneralRecord
