import LogicUnity.CrossRepo.DotIClosurePositiveRepairProperStep

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {p q r a b x y z d:Ω} {U V:Ultrafilter (Ω→Ω)}
variable {l n:ℕ} {W:List Ω}

include reg in
/-- The first birth after a false exterior roof, when a later
positive native row exists, is a singleton relative root. -/
theorem terminal_next_birth (R:RelativeRoot a) (N:¬PosCoreI p) (ap:Reach a p)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg a)
    (Br:reachBound reg a≤r) (rq:r<q)
    (T:Fact (W++[q]) l) (L:¬Fact (W++[r]) l) :
    ∃ y,r<y∧y≤q∧Fact (W++[y]) l∧(∀ z,r≤z→z<y→¬Fact (W++[z]) l)∧
      RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y := by
  let A:={y:Ω|r<y∧Fact (W++[y]) l}
  have ne:A.Nonempty:=⟨q,rq,T⟩
  let y:=wellFounded_lt.min A ne
  have Y:y∈A:=wellFounded_lt.min_mem A ne
  have prior:∀ z,r≤z→z<y→¬Fact (W++[z]) l:=by
    intro z rz zy
    rcases rz.eq_or_lt with eq|lt
    · exact eq ▸ L
    intro Z
    exact wellFounded_lt.not_lt_min A ⟨lt,Z⟩ zy
  exact ⟨y,Y.1,wellFounded_lt.min_le (s:=A) ⟨rq,T⟩,Y.2,prior,
    first_terminal_birth_singleton reg R N ap hd lo Br Y.1 Y.2 prior⟩

include reg in
/-- Co-recurrent signs force cofinally many actual singleton
birth roots. An eventually false gain instead has one such
birth at or beyond the boundary. This separates the two
possible mechanisms of the original positive cofinal gain. -/
theorem cofinal_terminal_gain_birth_dichotomy
    (R:RelativeRoot a) (N:¬PosCoreI p) (ap:Reach a p)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg a)
    (BD:reachBound reg a<d) (dq:d≤q)
    (T:Fact (W++[q]) l)
    (gain:∀ t<d,∃ y,t<y∧y<d∧¬Fact (W++[y]) l) :
    ((∀ t<d,∃ y,t<y∧y<d∧Fact (W++[y]) l∧
      RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y) ∨
      (∃ t<d,∃ y,d≤y∧y≤q∧Fact (W++[y]) l∧
        (∀ z,t≤z→z<y→¬Fact (W++[z]) l)∧
        RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y)) := by
  classical
  by_cases cof:∀ t<d,∃ y,t<y∧y<d∧Fact (W++[y]) l
  · left
    intro t td
    obtain ⟨r,tr,rd,L⟩:=gain _ (max_lt td BD)
    obtain ⟨q',rq',q'd,T'⟩:=cof _ rd
    obtain ⟨y,ry,yq,Y,_,root,inact,wall⟩:=terminal_next_birth reg R N ap hd lo
      ((le_max_right _ _).trans tr.le) rq' T' L
    exact ⟨y,(le_max_left _ _).trans_lt (tr.trans ry),yq.trans_lt q'd,Y,root,inact,wall⟩
  right
  push Not at cof
  obtain ⟨t,td,none⟩:=cof
  obtain ⟨r,tr,rd,L⟩:=gain _ (max_lt td BD)
  obtain ⟨y,ry,yq,Y,prior,root,inact,wall⟩:=terminal_next_birth reg R N ap hd lo
    ((le_max_right _ _).trans tr.le) (rd.trans_le dq) T L
  have dy:d≤y:=le_of_not_gt fun yd=>none _ ((le_max_left _ _).trans_lt (tr.trans ry)) yd Y
  exact ⟨r,rd,y,dy,yq,Y,prior,root,inact,wall⟩

include reg in
/-- At any relative root in the final band of a noncore
positive stage, its failure to be a global cut supplies a
genuine older-core-headed proper crossing. -/
theorem final_band_root_old_crossing (small:(Set.Iio b).Countable)
    (N:¬PosCoreI (posNext b)) (by':b≤y) (yD:y<posNext b)
    (R:RelativeRoot y) :
    ∃ p W l z,p<b∧PosCoreI p∧W.head?=some p∧Fact W l∧
      l+2≤W.length∧z∈W.dropLast∧y≤z := by
  have nc:¬Cut y:=(noncore_positive_band reg small N by' yD).2.1
  classical
  unfold Cut at nc
  push Not at nc
  obtain ⟨W,l,T,len,⟨v,hv,vy⟩,z,hz,yz⟩:=nc
  have ne:W≠[]:=by intro E;simp [E] at len
  let p:=W.head ne
  have hd:W.head?=some p:=List.head?_eq_some_head ne
  have py:p<y:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    have pw:=(fact_shape T).1
    rw [e] at pw hv
    rcases List.mem_cons.mp hv with e|e
    · exact e ▸ vy
    exact ((List.pairwise_cons.mp pw).1 _ e).trans vy
  have R':Reach p y:=(fact_head_reach T len hd hz).trim py.le yz
  have P:PosCoreI p:=by
    by_contra! J
    exact R.2 p py J R'
  have pb:p<b:=lt_of_not_ge fun J=>(noncore_positive_band reg small N J (py.trans yD)).1 P
  exact ⟨p,W,l,z,pb,P,hd,T,len,hz,yz⟩

/-- At the ACTUAL first-positive-cap residual, cofinally true
and false terminal signs require cofinally many SINGLETON
relative root births, every one crossed by an actual old
positive-core row. The two mechanisms must coexist at the
same points, not just at unrelated heights. -/
theorem actual_cap_cofinal_birth_crossings
    (small:(Set.Iio b).Countable) (Dnc:¬PosCoreI (posNext b))
    (N:¬PosCoreI p) (pD:p<posNext b)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg p)
    (dq:posNext b≤q) (T:Fact (W++[q]) l)
    (gain:∀ t<posNext b,∃ y,t<y∧y<posNext b∧¬Fact (W++[y]) l)
    (cof:∀ t<posNext b,∃ y,t<y∧y<posNext b∧Fact (W++[y]) l) :
    ∀ t<posNext b,∃ y,t<y∧y<posNext b∧Fact (W++[y]) l∧
      RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y∧
      ∃ p' V m z,p'<b∧PosCoreI p'∧V.head?=some p'∧Fact V m∧
        m+2≤V.length∧z∈V.dropLast∧y≤z := by
  obtain ⟨a,R,ap,pB⟩:=(component_exact reg N).exists
  have RP:Reach a p:=(global_reach_iff reg R.1).mpr ⟨ap,pB⟩
  have BD:reachBound reg a<posNext b:=reachBound_before_posNext reg small R.1 (ap.trans_lt pD)
  have lo':∀ z∈W,z<reachBound reg a:=fun z hz=>(lo _ hz).trans_le (global_laminar reg R.1 ap pB)
  have bD:b<posNext b:=(posNext_spec reg small).1.lt_of_ne (fun e=>Dnc (e ▸
    ((posNext_eq_iff reg small).mp e.symm)))
  rcases cofinal_terminal_gain_birth_dichotomy reg R N RP hd lo' BD dq T gain with births|late
  · intro t td
    obtain ⟨y,ty,yD,Y,root,inact,wall⟩:=births _ (max_lt td bD)
    exact ⟨y,(le_max_left _ _).trans_lt ty,yD,Y,root,inact,wall,
      final_band_root_old_crossing reg small Dnc ((le_max_right _ _).trans ty.le) yD root⟩
  · obtain ⟨t,td,y,Dy,_,_,prior,_,_,_⟩:=late
    obtain ⟨z,tz,zD,Z⟩:=cof _ td
    exact (prior _ tz.le (zD.trans_le Dy) Z).elim

#print axioms terminal_next_birth
#print axioms cofinal_terminal_gain_birth_dichotomy
#print axioms final_band_root_old_crossing
#print axioms actual_cap_cofinal_birth_crossings
end LogicUnity.CrossRepo.DotIClosurePositiveRepair