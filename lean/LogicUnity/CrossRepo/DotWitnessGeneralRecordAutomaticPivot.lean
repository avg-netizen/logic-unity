import LogicUnity.CrossRepo.DotWitnessGeneralRecordEveryStep
import LogicUnity.CrossRepo.RealizeTapePointwiseOriginBounds

/-! A suitable active row of an admitted chart always has the
free pivot needed by the general recurrence law: one index just
below its last source. All requests and fixed input pins are at
least two numerical units below that source. -/
namespace LogicUnity.CrossRepo.RealizeCompletion.Step
open LogicUnity.CrossRepo.DotWitnessGeneralRecord
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA.Raw RawBLPWellFormed AppFiniteSourceSupply AppRibbonCopy
open RealizeTapePointwise RealizeRowSolver RealizeAbstractTables
open RealizeQiUniversality RealizeQiComparison RealizeQiTrace RealizeQiLeast
open RealizeTapeRecognition RealizeCompletion
open RoadmapFront

variable {P:Pat} {k:ℕ} {xs:List ℕ} (s:Step P k)

theorem gapHi_ge_three : 3≤gapHi (P[k]'s.fit) := by
  let r:=P[k]'s.fit
  obtain ⟨len,two⟩:=suitable_size (s.valid.rows k s.fit) s.suit
  have lo:r.2-1<r.1.length:=by change (P[k]'s.fit).2-1<(P[k]'s.fit).1.length;omega
  have iz:0<r.2-1:=by change 0<(P[k]'s.fit).2-1;omega
  have inc:=List.pairwise_iff_getElem.mp (s.valid.rows k s.fit).increasing
  have pos:0<gapLo r:=by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ lo]
    exact (Nat.zero_le _).trans_lt (inc 0 (r.2-1) (by omega) lo iz)
  obtain ⟨i,mi⟩:=List.exists_mem_of_ne_nil (ask P k) (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero s.nz))
  have h:=s.gap.2 i mi
  change gapLo r < i ∧ i < gapHi r at h
  change 3≤gapHi r
  omega

theorem gapHi_room (ad:Admitted P xs) {i:ℕ} (iHi:i<gapHi (P[k]'s.fit)):
    read xs i+2≤(s.stepSignature xs).lastSource := by
  let b:=gapHi (P[k]'s.fit)
  let j:=max i 2
  have jb:j<b:=max_lt iHi (by have := s.gapHi_ge_three;omega)
  have jy:j<xs.length:=by
    have h: b<k+1:=(gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    rw [ad.length];have:=s.fit;omega
  have bys:b<xs.length:=by
    have h:b<k+1:=(gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    rw [ad.length];have:=s.fit;omega
  have lo:read xs 0+2≤read xs j:=by
    have h1:=read_lt ad.sorted (Nat.zero_lt_succ 0) (by omega:1<xs.length)
    change read xs 0 < read xs 1 at h1
    have h2:=read_lt ad.sorted (by unfold j;omega:1<j) jy
    omega
  have g:=origin_gap ad (by unfold j;omega:0<j) jb bys
  have le:read xs i≤read xs j:=by
    rcases (le_max_left i 2).lt_or_eq with lt|eq
    · exact (read_lt ad.sorted lt jy).le
    · rw [eq]
  rw [s.lastSource_eq_gapHi]
  change read xs i+2≤read xs b
  omega

theorem signature_fixed_input_below (ad:Admitted P xs)
    {a:ℕ×ℕ} (ha:a∈(s.stepSignature xs).fixed):
    a.1+2≤(s.stepSignature xs).lastSource := by
  let l:=(P[k]'s.fit).2
  let pre:=s.prePins xs
  have len:pre.length=2*l:=s.pre_size
  change a∈(List.range (pre.length-l)).map
    (fun i=>(pre.getD i 0,pre.getD (i+l) 0)) at ha
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  have il:i<l:=by have e:=List.mem_range.mp hi;rw [len] at e;omega
  have ip:i<pre.length:=by rw [len];omega
  have irow:i<(P[k]'s.fit).1.length:=by
    have e:=(suitable_size (s.valid.rows k s.fit) s.suit).1
    change i<(P[k]'s.fit).2 at il
    omega
  have lrow:l<(P[k]'s.fit).1.length:=by
    have e:=(suitable_size (s.valid.rows k s.fit) s.suit).1
    change (P[k]'s.fit).2<(P[k]'s.fit).1.length
    omega
  have less:(P[k]'s.fit).1[i]<gapHi (P[k]'s.fit):=by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ lrow]
    exact (List.pairwise_iff_getElem.mp (s.valid.rows k s.fit).increasing) i l irow lrow il
  have g:=s.gapHi_room ad less
  rw [List.getD_eq_getElem _ _ ip]
  change (s.prePins xs)[i]+2≤_
  simpa [prePins,List.getElem_map,List.getElem_dropLast] using g

theorem signature_crit_pair :
    ((s.stepSignature xs).crit,(s.stepSignature xs).lastSource)∈(s.stepSignature xs).fixed := by
  unfold stepSignature rowSignature
  have len:=s.pre_size (xs:=xs)
  have pos:0<(P[k]'s.fit).2:=(by have :=(suitable_size (s.valid.rows k s.fit) s.suit).2;omega)
  apply List.mem_map.mpr
  refine ⟨0,List.mem_range.mpr (by rw [len];omega),?_⟩
  simp [len,show 2*(P[k]'s.fit).2-(P[k]'s.fit).2=(P[k]'s.fit).2 by omega]

theorem universal_free_pivot (ad:Admitted P xs):
    FreePivot (s.stepSignature xs) (s.requestVector xs) ((s.stepSignature xs).lastSource-1) := by
  have c:=s.signature_fixed_input_below ad (s.signature_crit_pair (xs:=xs))
  refine ⟨by omega,by omega,fun a ha=>?_,fun i=>?_⟩
  · have b:=s.signature_fixed_input_below ad ha
    omega
  · have hi:((ask P k)[i.1]'i.2)<gapHi (P[k]'s.fit):=
      (s.gap.2 _ (List.getElem_mem i.2)).2
    have h:=s.gapHi_room ad hi
    change s.requestVector xs i+2≤(s.stepSignature xs).lastSource at h
    omega

theorem universal_free_pivot_moves {p x:ℕ} (ad:Admitted P xs)
    (a:Slice (s.stepSignature xs) p x):
    (s.stepSignature xs).lastSource <
      actN (p+1) (numeral x) ((s.stepSignature xs).lastSource-1) := by
  let S:=s.stepSignature xs
  have c:=s.signature_fixed_input_below ad (s.signature_crit_pair (xs:=xs))
  change S.crit+2≤S.lastSource at c
  have hit:actN (p+1) (numeral x) S.crit=S.lastSource:=
    a.2.2.2.2 _ (s.signature_crit_pair (xs:=xs))
  have b:actN (p+1) (numeral x) S.lastSource=p:=a.2.2.2.1
  have act:actN (p+1) (numeral x) S.crit<p+1:=
    (actN_mono _ _ (by omega:S.crit≤S.lastSource)).trans_lt (b.trans_lt (Nat.lt_succ_self _))
  exact hit.symm.trans_lt (actN_strict_active (by omega:S.crit<S.lastSource-1) act)

theorem every_reply_recurs (H:Leveled) (ad:Admitted P xs) {p x:ℕ}
    (bd:Bounded (s.stepSignature xs) p) (a:Slice (s.stepSignature xs) p x) (N:ℕ):
    ∃ t>N,∃ y,Low (s.stepSignature xs) t y∧
      Reply (s.requestVector xs) t y=Reply (s.requestVector xs) p x :=
  a.recurring H bd (s.universal_free_pivot ad) (s.universal_free_pivot_moves ad a) N

#print axioms gapHi_room
#print axioms universal_free_pivot
#print axioms every_reply_recurs
end LogicUnity.CrossRepo.RealizeCompletion.Step
