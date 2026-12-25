import LogicUnity.CrossRepo.DotWitnessGeneralRecordAutomaticPivot

/-! A fixed finite pool of earlier words can never describe the
actual first numerical solver at all high roofs, even while the
finite minimal reply front has stabilized. -/
namespace LogicUnity.CrossRepo.RealizeCompletion.Step
open LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA.Raw AppFiniteSourceSupply AppRibbonCopy
open RealizeTapePointwise RealizeRowSolver RealizeAbstractTables
open RealizeQiUniversality RealizeQiComparison RealizeQiTrace RealizeQiLeast
open RealizeTapeRecognition RealizeCompletion
open RealizeCompletion.Raised (move)

theorem every_first_escapes_bounded {P:Pat} {k:ℕ} (s:Step P k)
    {xs:List ℕ} (H:Leveled) (ad:Admitted P xs) {z x:ℕ}
    (bd:Bounded (s.stepSignature xs) z) (a:Slice (s.stepSignature xs) z x) (B:ℕ) :
    ∃ K≥B,∀ p>K,∀ v,First (s.stepSignature xs) p v→
      ∀ t≤B,∀ y, v<move t p y := by
  let b:=max z B
  have zb:z≤b:=le_max_left _ _
  have Bb:B≤b:=le_max_right _ _
  have a':Slice (s.stepSignature xs) b (move z b x):=a.transport bd zb
  obtain ⟨K,before⟩:=a'.before_any H (bd.mono zb) (s.universal_free_pivot ad)
    (s.universal_free_pivot_moves ad a')
  refine ⟨max K b,Bb.trans (le_max_right _ _),?_⟩
  intro p kp v first t tB y
  have bp:b<p:=(le_max_right _ _).trans_lt kp
  obtain ⟨w,sw,early,_⟩:=before p ((le_max_left _ _).trans_lt kp)
  have vw:v≤w:=first.2 sw
  have tb:2^t≤2^b:=pow_le (tB.trans Bb)
  unfold move
  omega

theorem first_record_height_unbounded {P:Pat} {k:ℕ} (s:Step P k)
    {xs:List ℕ} (H:Leveled) (ad:Admitted P xs) {z x:ℕ}
    (bd:Bounded (s.stepSignature xs) z) (a:Slice (s.stepSignature xs) z x) (B:ℕ):
    ∃ K≥max B z,∀ p>K,∀ v,First (s.stepSignature xs) p v→
      ∃ t y, max B z<t ∧ t≤p∧
        First (s.stepSignature xs) t y ∧ Low (s.stepSignature xs) t y ∧
        (∀ u,t<u→u≤p→¬Record (s.stepSignature xs) u)∧
        v=move t p y ∧ Reply (s.requestVector xs) p v=Reply (s.requestVector xs) t y := by
  obtain ⟨K,bK,escape⟩:=s.every_first_escapes_bounded H ad bd a (max B z)
  refine ⟨K,bK,?_⟩
  intro p pk v first
  have zp:z≤p:=(le_max_right _ _).trans (bK.trans pk.le)
  obtain ⟨t,y,zt,tp,f,cond,last,eq,rep⟩:=first.latest_reply bd zp (s.all_requests_below ad)
  have tB:max B z<t:=by
    by_contra! le
    exact (escape p pk v first t le y).ne eq
  refine ⟨t,y,tB,tp,f,?_,last,eq,rep⟩
  rcases cond with e|low
  · exact False.elim ((le_max_right B z).not_gt (e ▸ tB))
  · exact low

#print axioms every_first_escapes_bounded
#print axioms first_record_height_unbounded
end LogicUnity.CrossRepo.RealizeCompletion.Step
