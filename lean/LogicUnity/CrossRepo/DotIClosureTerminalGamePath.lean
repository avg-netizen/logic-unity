import LogicUnity.CrossRepo.DotIClosureTerminalGameBase

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B : Ω} {W : List Ω} {l : ℕ}

/-- The same genuine singleton continuation relation serves all
exterior roofs. It is defined once using the exact reach boundary. -/
def Edge (B : Ω) (s t : RowState Ω) : Prop :=
  ∃ x y,Suitable (s.1++[B]) s.2 ∧ ReqAt (s.1++[B]) s.2 [x] ∧
    Answer (BelowR Fact B) (s.1++[B]) s.2 [x] [y] ∧
    t=(extendPair s.1 s.2 x y,s.2+1)

def LiveEdge (p B q : Ω) (s t : RowState Ω) : Prop :=
  Edge B s t ∧ BoundedRow p B t.1 t.2 ∧ Fact (t.1++[q]) t.2

/-- Negative induction at the other roof cannot need an escaped
request or escaped reply: the source-true response is an actual
Answer at BOTH roofs. A finite native path ends at a Basic failure.
Its length may depend on the roof, but NOT its transition alphabet. -/
theorem terminal_basic_path (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (Br:reachBound reg p≤r) (H:BoundedRow p (reachBound reg p) W l)
    (T:Fact (W++[q]) l) (V:¬Fact (W++[r]) l) :
    ∃ e : RowState Ω,
      Relation.ReflTransGen (LiveEdge p (reachBound reg p) q) (W,l) e ∧
      BoundedRow p (reachBound reg p) e.1 e.2 ∧ Fact (e.1++[q]) e.2 ∧
      ¬Basic (BelowR Fact r) r (e.1++[r]) e.2 := by
  let B:=reachBound reg p
  have bad:=BadOne.complete V
  clear V
  induction bad with
  | @basic W l J=>exact ⟨(W,l),.refl,H,T,J⟩
  | @ask W l x s req fail ih=>
    have size:W.length=2*l:=by simpa using s.1
    have sq:Suitable (W++[q]) l:=⟨by simpa using s.1,s.2⟩
    have Rq:=req_change size (by have := s.2;omega)
      (fun z hz=>(H.2.2 z hz).trans_le Bq) req
    have sB:Suitable (W++[B]) l:=⟨by simpa using s.1,s.2⟩
    have RB:=req_change size (by have := s.2;omega) H.2.2 req
    obtain ⟨y,A,Q⟩:=fact_steps q W l T sq x Rq
    have K:BoundedRow p B (extendPair W l x y) (l+1):=
      true_bounded reg N (extended_head H sq) (child_nontrivial (x:=x) (y:=y) sq) Q
    have yB:y<B:=K.2.2 y (by simp [extendPair,expand])
    have E:=(answer_one_iff size).mp A
    have Ar:Answer (BelowR Fact r) (W++[r]) l [x] [y]:=
      (answer_one_iff size).mpr ⟨E.1,yB.trans_le Br,E.2.2⟩
    have AB:Answer (BelowR Fact B) (W++[B]) l [x] [y]:=
      (answer_one_iff size).mpr ⟨E.1,yB,E.2.2⟩
    obtain ⟨e,path,H',T',J⟩:=ih y Ar K Q
    have step:LiveEdge p B q (W,l) (extendPair W l x y,l+1):=
      ⟨⟨x,y,sB,RB,AB,rfl⟩,K,Q⟩
    exact ⟨e,(Relation.ReflTransGen.single step).trans path,H',T',J⟩

/-- Relative to fixed p and B, all changes of full terminal sign
have a finite live path in the one common game, ending at a
genuine Basic sign difference. This does not claim a single finite
path works at all roofs. -/
theorem terminal_discrepancy_basic (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (Br:reachBound reg p≤r) (H:BoundedRow p (reachBound reg p) W l)
    (C:¬(Fact (W++[q]) l↔Fact (W++[r]) l)) :
    ∃ d e, (d=q∨d=r) ∧
      Relation.ReflTransGen (Edge (reachBound reg p)) (W,l) e ∧
      BoundedRow p (reachBound reg p) e.1 e.2 ∧ Fact (e.1++[d]) e.2 ∧
      ¬(Basic (BelowR Fact q) q (e.1++[q]) e.2↔
        Basic (BelowR Fact r) r (e.1++[r]) e.2) := by
  classical
  by_cases T:Fact (W++[q]) l
  · have V:¬Fact (W++[r]) l:=fun K=>C (iff_of_true T K)
    obtain ⟨e,P,H',T',J⟩:=terminal_basic_path reg N Bq Br H T V
    have path:=P.mono (fun _ _ H=>H.1)
    exact ⟨q,e,.inl rfl,path,H',T',fun H=>J (H.mp (fact_unfold (by simp) T').1)⟩
  · have V:Fact (W++[r]) l:=Classical.byContradiction fun K=>C (iff_of_false T K)
    obtain ⟨e,P,H',T',J⟩:=terminal_basic_path reg N Br Bq H V T
    have path:=P.mono (fun _ _ H=>H.1)
    exact ⟨r,e,.inr rfl,path,H',T',fun H=>J (H.mpr (fact_unfold (by simp) T').1)⟩

#print axioms terminal_basic_path
#print axioms terminal_discrepancy_basic
end LogicUnity.CrossRepo.DotIClosureTerminalGame
