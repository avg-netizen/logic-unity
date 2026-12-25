import LogicUnity.CrossRepo.DotWitnessGeneralRecordForward

/-! Every suitable active completion row satisfies the numerical
signature geometry, including the request bound. No extra shape
hypothesis remains. -/
namespace LogicUnity.CrossRepo.RealizeCompletion.Step
open LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA.Raw RawBLPWellFormed AppFiniteSourceSupply AppRibbonCopy
open RealizeTapePointwise RealizeRowSolver RealizeAbstractTables
open RealizeQiUniversality RealizeQiComparison RealizeQiTrace RealizeQiLeast
open RealizeTapeRecognition RealizeCompletion
open RoadmapFront

variable {P:Pat} {k:ℕ} {xs:List ℕ} (s:Step P k)

def prePins (xs:List ℕ):List ℕ := (P[k]'s.fit).1.dropLast.map (read xs)
def roof (_s:Step P k) (xs:List ℕ):ℕ:=read xs (k+2)
def stepSignature (xs:List ℕ):Signature:=rowSignature (s.prePins xs) (P[k]'s.fit).2
def requestVector (_s:Step P k) (xs:List ℕ):Fin (ask P k).length→ℕ:=fun i=>read xs (ask P k)[i]

include s in
theorem row_addresses_split :
    (P[k]'s.fit).1=(P[k]'s.fit).1.dropLast++[k+2] := by
  let A:=(P[k]'s.fit).1.take ((P[k]'s.fit).1.length-2)
  have e:(P[k]'s.fit).1=A++[k+1,k+2]:=row_split_last (s.valid.rows k s.fit)
  have d:(P[k]'s.fit).1.dropLast=A++[k+1]:=by
    rw [e]
    simp
  rw [d, List.append_assoc]
  exact e

include s in
theorem pin_split :
    (P[k]'s.fit).1.map (read xs)=s.prePins xs++[s.roof xs] := by
  rw [prePins,roof,←List.map_singleton,←List.map_append,←s.row_addresses_split]

include s in
theorem pre_size : (s.prePins xs).length=2*(P[k]'s.fit).2 := by
  have len:=(suitable_size (s.valid.rows k s.fit) s.suit).1
  simp [prePins,len]

include s in
theorem pre_small (ad:Admitted P xs):∀ a∈s.prePins xs,a<s.roof xs := by
  intro a ha
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  have inc:=(s.valid.rows k s.fit).increasing
  change List.Pairwise (· < ·) (P[k]'s.fit).1 at inc
  rw [s.row_addresses_split,List.pairwise_append] at inc
  have strict:i<k+2:=inc.2.2 _ hi _ (by simp)
  exact read_lt ad.sorted strict (by rw [ad.length];have:=s.fit;omega)

include s in
theorem lastSource_eq_gapHi :
    (s.stepSignature xs).lastSource=read xs (gapHi (P[k]'s.fit)) := by
  have len:=s.pre_size (xs:=xs)
  have pos:2≤(P[k]'s.fit).2:=(suitable_size (s.valid.rows k s.fit) s.suit).2
  have idx:(P[k]'s.fit).2<(s.prePins xs).length:=by rw [len];omega
  have rr:(P[k]'s.fit).2<(P[k]'s.fit).1.length:=by
    rw [(suitable_size (s.valid.rows k s.fit) s.suit).1];omega
  unfold stepSignature rowSignature gapHi
  change (s.prePins xs).getD ((s.prePins xs).length-(P[k]'s.fit).2) 0=
    read xs ((P[k]'s.fit).1.getD (P[k]'s.fit).2 0)
  rw [len,show 2*(P[k]'s.fit).2-(P[k]'s.fit).2=(P[k]'s.fit).2 by omega,
    List.getD_eq_getElem _ _ idx,List.getD_eq_getElem _ _ rr]
  simp [prePins,List.getElem_map,List.getElem_dropLast]

include s in
theorem request_eq :
    (ask P k).map (read xs)=List.ofFn (s.requestVector xs) := by
  change (ask P k).map (read xs)=List.ofFn (read xs ∘ (ask P k).get)
  rw [←List.map_ofFn,List.ofFn_get]
  
include s in
theorem all_requests_below (ad:Admitted P xs):
    ReqsBelow (s.stepSignature xs) (s.requestVector xs) := by
  intro i
  have gi:((ask P k)[i.1]'i.2)<gapHi (P[k]'s.fit):=
    (s.gap.2 _ (List.getElem_mem i.2)).2
  rw [s.lastSource_eq_gapHi]
  exact read_lt ad.sorted gi (by
    have e:=(gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    rw [ad.length];have:=s.fit;omega)

include s in
theorem every_step_first (H:Leveled) (ad:Admitted P xs):
    First (s.stepSignature xs) (s.roof xs) (evalL (s.roof xs+1) (choice P k xs)) := by
  have kp:2≤(P[k]'s.fit).2:=(suitable_size (s.valid.rows k s.fit) s.suit).2
  exact actual_choice_first (s:=s) H ad s.pin_split (by omega)
    (by rw [s.pre_size];omega) (s.pre_small ad)

include s in
theorem every_step_forward_iff (H:Leveled) (front:xs∈RoadmapFront.front H P):
    forward H P k xs∈RoadmapFront.front H (target P k) ↔
      Minimal (DotWitnessGeneralRecord.Feasible (s.stepSignature xs) (s.requestVector xs) (s.roof xs))
        (Reply (s.requestVector xs) (s.roof xs) (evalL (s.roof xs+1) (choice P k xs))) := by
  have ad:=((exact_front H).1 front).1
  have kp:2≤(P[k]'s.fit).2:=(suitable_size (s.valid.rows k s.fit) s.suit).2
  exact actual_forward_iff (s:=s) H front s.pin_split (by omega)
    (by rw [s.pre_size];omega) (s.pre_small ad) s.request_eq (s.all_requests_below ad)

omit s in
theorem universal_iff_numeric (H:Leveled):
    RealizeCompletion.DyadicTests.Universal H ↔
      ∀ P k (s:Step P k) xs,xs∈RoadmapFront.front H P →
        Minimal (DotWitnessGeneralRecord.Feasible (s.stepSignature xs) (s.requestVector xs) (s.roof xs))
          (Reply (s.requestVector xs) (s.roof xs) (evalL (s.roof xs+1) (choice P k xs))) := by
  unfold RealizeCompletion.DyadicTests.Universal
  constructor
  · intro all P k s xs front
    exact (s.every_step_forward_iff H front).1 (all P k s xs front)
  · intro all P k s xs front
    exact (s.every_step_forward_iff H front).2 (all P k s xs front)

#print axioms all_requests_below
#print axioms every_step_forward_iff
#print axioms universal_iff_numeric
end LogicUnity.CrossRepo.RealizeCompletion.Step
