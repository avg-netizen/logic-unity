import LogicUnity.CrossRepo.DotIClosurePositiveRepairCellWall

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

/-- A cofinal terminal gain must reach a genuine flexible LEFT
coordinate relative to any lower positive cap. It is not enough
that a target is greater than the parameter: the finite rigidity
guards could still protect it. The flexible point appears at
the actual terminal Basic failure of a source-true live path. -/
theorem cofinal_gain_flexible_target (N:¬PosCoreI p)
    (BD:reachBound reg p<d) (dq:d≤q) (hd:W.head?=some p)
    (s:Suitable (W++[q]) l) (T:Fact (W++[q]) l)
    (pa:p≤a) (small:(Set.Iio a).Countable) (aD:posNext a<d)
    (uD:u<d)
    (loss:∀ t<d,∃ y,t<y∧y<d∧¬Fact (W++[y]) l) :
    ∃ (y:Ω) (e:RowState Ω),u<y∧y<d∧
      Relation.ReflTransGen (LiveEdge p (reachBound reg p) q) (W,l) e∧
      BoundedRow p (reachBound reg p) e.1 e.2∧
      Suitable (e.1++[q]) e.2∧Fact (e.1++[q]) e.2∧
      ¬Basic (BelowR Fact y) y (e.1++[y]) e.2∧
      ∃ x∈e.1.take e.2,a≤x∧¬PosRigidOver a x := by
  classical
  obtain ⟨y,ty,yd,L⟩:=loss _ (max_lt uD (max_lt BD aD))
  have By:reachBound reg p≤y:=(le_max_left _ _).trans ((le_max_right _ _).trans ty.le)
  have ay:posNext a≤y:=(le_max_right _ _).trans ((le_max_right _ _).trans ty.le)
  have len:l+1≤W.length:=by have := s.1;have := s.2;simp at *;omega
  obtain ⟨e,path,H,Q,J⟩:=terminal_basic_path reg N (BD.le.trans dq) By
    (true_bounded reg N hd len T) T L
  have s':Suitable (e.1++[q]) e.2:=by
    induction path with
    | refl=>exact s
    | @tail v w path E ih=>
      obtain ⟨x,y,s,R,A,eq⟩:=E.1
      have size:v.1.length=2*v.2:=by simpa using s.1
      have len':(extendPair v.1 v.2 x y).length=2*(v.2+1):=by
        have H:=extendPair_len (a:=x) (b:=y) size
        omega
      rw [eq]
      exact ⟨by simp [len'],by have := s.2;omega⟩
  refine ⟨y,e,(le_max_left _ _).trans_lt ty,yd,path,H,s',Q,J,?_⟩
  by_contra! K
  have sz:e.1.length=2*e.2:=by simpa using s'.1
  obtain ⟨P,plen,eq⟩:=paired_representation sz
  have ne:P≠[]:=by intro E';simp [E'] at plen;have := s'.2;omega
  let h:=P.head ne
  have head:P.head?=some h:=List.head?_eq_some_head ne
  have hp:h.1=p:=Option.some.inj ((paired_head (M:=[]) head).symm.trans (eq.symm ▸ H.1))
  have R:∀ v∈P,PosRigidOver a v.1:=by
    intro v hv
    by_cases lt:v.1<a
    · exact rigid_below lt
    have m:v.1∈e.1.take e.2:=by
      rw [←eq,←plen,paired_take_left]
      exact List.mem_map_of_mem hv
    exact K _ m (le_of_not_gt lt)
  have T':Fact (pairedProper P []++[q]) P.length:=by rwa [eq,plen]
  have lo:∀ z∈pairedProper P [],z<y:=fun z hz=>(H.2.2 _ (eq ▸ hz)).trans_le By
  have B:=basic_paired_lower_rigid head (by rw [plen];exact s'.2) T' (hp.symm ▸ pa) R
    (posCovers_mono_right ay (posNext_spec reg small).2.1) (yd.le.trans dq) lo
  exact J (by rwa [eq,plen] at B)

/-- Same genuine live-path witness, now located inside an
exact flat cell of ANY free positive inverse boundary map
at the earlier parameter. This is a direct use of the
positive-only semigroup exactness, not a signed assumption. -/
theorem cofinal_gain_flat_target (N:¬PosCoreI p)
    (BD:reachBound reg p<d) (dq:d≤q) (hd:W.head?=some p)
    (s:Suitable (W++[q]) l) (T:Fact (W++[q]) l)
    (pa:p≤a) (small:(Set.Iio a).Countable) (aD:posNext a<d)
    (uD:u<d) (V:FreePositiveLimit a S U)
    (loss:∀ t<d,∃ y,t<y∧y<d∧¬Fact (W++[y]) l) :
    ∃ (y:Ω) (e:RowState Ω),u<y∧y<d∧
      Relation.ReflTransGen (LiveEdge p (reachBound reg p) q) (W,l) e∧
      Fact (e.1++[q]) e.2∧¬Basic (BelowR Fact y) y (e.1++[y]) e.2∧
      ∃ x∈e.1.take e.2,a≤x∧pullBound reg U x=pullBound reg U (stepUp reg x) := by
  obtain ⟨y,e,uy,yd,path,_,_,Q,J,x,xm,ax,R⟩:=
    cofinal_gain_flexible_target reg N BD dq hd s T pa small aD uD loss
  exact ⟨y,e,uy,yd,path,Q,J,x,xm,ax,(V.flat_iff reg).mpr R⟩

#print axioms cofinal_gain_flexible_target
#print axioms cofinal_gain_flat_target
end LogicUnity.CrossRepo.DotIClosurePositiveRepair