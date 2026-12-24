import LogicUnity.CrossRepo.DotIClosureRelativeReachResidual
import LogicUnity.CrossRepo.ImageCoreCofinalLiftSingleCoinduction
import LogicUnity.CrossRepo.DotIClosureSignedSpliceBadRank

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B : Ω} {W : List Ω} {l : ℕ}

/-- All live proper labels, including every new singleton reply,
are in a SINGLE fixed bounded region for a noncore head. -/
def BoundedRow (p B : Ω) (W : List Ω) (l : ℕ) : Prop :=
  W.head?=some p ∧ l+1≤W.length ∧ ∀ z∈W,z<B

theorem true_bounded (N:¬PosCoreI p) (hd:W.head?=some p)
    (len:l+1≤W.length) (T:Fact (W++[q]) l) :
    BoundedRow p (reachBound reg p) W l := by
  refine ⟨hd,len,?_⟩
  intro z hz
  have R:=fact_head_reach (b:=p) T (by simp;omega) (by
    obtain ⟨V,e⟩:=List.head?_eq_some_iff.mp hd;rw [e];simp)
    (z:=z) (by simpa using hz)
  exact ((global_reach_iff reg N).mp R).2

theorem extended_head {x y : Ω} (P:BoundedRow p B W l) (s:Suitable (W++[q]) l) :
    (extendPair W l x y).head?=some p := expand_head (by have := s.2;omega) P.1

theorem child_nontrivial {x y : Ω} (s:Suitable (W++[q]) l) :
    (l+1)+1≤(extendPair W l x y).length := by
  have e:=extendPair_len (a:=x) (b:=y) (by simpa using s.1)
  have k:=s.2
  omega

/-- Exact common game: Basic is tested at q, but every request and
every useful answer is tested at B. No q-dependent reply bound
or completion transition survives. -/
def Game (p B q : Ω) (P : List Ω→ℕ→Prop) : Prop :=
  (∀ W l,P W l→BoundedRow p B W l) ∧
  (∀ W l,P W l→Basic (BelowR Fact q) q (W++[q]) l) ∧
  OneStep B P

theorem terminal_game_iff (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (hd:W.head?=some p) (len:l+1≤W.length) :
    Fact (W++[q]) l ↔ ∃ P : List Ω→ℕ→Prop, P W l ∧ Game p (reachBound reg p) q P := by
  let B:=reachBound reg p
  constructor
  · intro T
    let P : List Ω→ℕ→Prop:=fun V n=>BoundedRow p B V n ∧ Fact (V++[q]) n
    refine ⟨P,⟨true_bounded reg N hd len T,T⟩,fun V n H=>H.1,
      fun V n H=>(fact_unfold (by simp) H.2).1,?_⟩
    intro V n H s x R
    have nlen:V.length=2*n:=by simpa using s.1
    have sq:Suitable (V++[q]) n:=⟨by simpa using s.1,s.2⟩
    have Rq:=req_change nlen (by have := s.2;omega)
      (fun z hz=>(H.1.2.2 z hz).trans_le Bq) R
    obtain ⟨y,A,J⟩:=fact_steps q V n H.2 sq x Rq
    have K:BoundedRow p B (extendPair V n x y) (n+1):=
      true_bounded reg N (extended_head H.1 sq) (child_nontrivial (x:=x) (y:=y) sq) J
    have yB:B>y:=K.2.2 y (by simp [extendPair,expand])
    have A':Answer (BelowR Fact B) (V++[B]) n [x] [y]:=
      (answer_one_iff nlen).mpr ⟨((answer_one_iff nlen).mp A).1,yB,
        ((answer_one_iff nlen).mp A).2.2⟩
    exact ⟨y,A',K,J⟩
  · rintro ⟨P,H,G⟩
    apply single_coinduct (P:=P) ?_ G.2.1 H
    intro V n J s x R
    have nlen:V.length=2*n:=by simpa using s.1
    have sB:Suitable (V++[B]) n:=⟨by simpa using s.1,s.2⟩
    have RB:=req_change nlen (by have := s.2;omega) ((G.1 V n J).2.2) R
    obtain ⟨y,A,K⟩:=G.2.2 V n J sB x RB
    have Z:=(answer_one_iff nlen).mp A
    exact ⟨y,(answer_one_iff nlen).mpr ⟨Z.1,Z.2.1.trans_le Bq,Z.2.2⟩,K⟩

/-- Roof-independent recurrence yields exact transfer whenever
the entire Basic profile increases. This is an arbitrary-width
coinduction, not a finite-budget comparison. -/
theorem basic_profile_transfer (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (Br:reachBound reg p≤r) (hd:W.head?=some p) (len:l+1≤W.length)
    (M:∀ V n,BoundedRow p (reachBound reg p) V n→
      Basic (BelowR Fact q) q (V++[q]) n→Basic (BelowR Fact r) r (V++[r]) n) :
    Fact (W++[q]) l→Fact (W++[r]) l := by
  intro T
  obtain ⟨P,H,G⟩:=(terminal_game_iff reg N Bq hd len).mp T
  exact (terminal_game_iff reg N Br hd len).mpr
    ⟨P,H,G.1,fun V n J=>M V n (G.1 V n J) (G.2.1 V n J),G.2.2⟩

#print axioms true_bounded
#print axioms terminal_game_iff
#print axioms basic_profile_transfer
end LogicUnity.CrossRepo.DotIClosureTerminalGame
