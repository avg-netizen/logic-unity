
import LogicUnity.CrossRepo.DotIClosureSignedSpliceLossStep
import LogicUnity.CrossRepo.DotIClosureShiftNativeTail

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked DotIClosureShiftNative
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

abbrev RowState (Ω : Type u) := List Ω × ℕ

/-- Stable steps use one fixed source request and one fixed genuine
source answer. Eventual image blockage and actual source truth
are both recorded, without asserting one map works for all stages. -/
def LossAdvance (c q : Ω) (U : Ultrafilter (Ω→Ω))
    (P Q : RowState Ω) : Prop :=
  ∃ x y,Suitable (P.1++[q]) P.2 ∧ ReqAt (P.1++[q]) P.2 [x] ∧
    Answer (BelowR Fact q) (P.1++[q]) P.2 [x] [y] ∧
    (∀ᶠ f in U.toFilter,ImageBlocked c q P.1 P.2 (spliceAt c id f x) f) ∧
    Q=(extendPair P.1 P.2 x y,P.2+1) ∧ EvLoss c q U Q.1 Q.2

def LossReach (c q : Ω) (U : Ultrafilter (Ω→Ω)) := Relation.ReflTransGen (LossAdvance c q U)

/-- Either an actual finite continuation reaches a genuine escaped
input/request cut, or a single infinite chain of source-native
completion rows exists, with an actual eventual mixed loss on
every row. No illicit countable-intersection of ultrafilter events
is taken. -/
theorem loss_chain_or_stop (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (aq : a<q) (small : (Set.Iio q).Countable)
    (L : EvLoss c q U W l) :
    (∃ P,LossReach c q U (W,l) P ∧ LossStop c q U P.1 P.2) ∨
    (∃ P : ℕ→RowState Ω,P 0=(W,l) ∧ ∀ i,LossAdvance c q U (P i) (P (i+1))) := by
  classical
  by_cases existsStop : ∃ P,LossReach c q U (W,l) P ∧ LossStop c q U P.1 P.2
  · exact .inl existsStop
  right
  let Z := {P : RowState Ω // LossReach c q U (W,l) P ∧ EvLoss c q U P.1 P.2}
  let start : Z := ⟨(W,l),.refl,L⟩
  have step (P : Z) : ∃ Q : Z,LossAdvance c q U P.1 Q.1 := by
    rcases ev_loss_step reg u v E aq small P.2.2 with N|⟨x,y,s,R,A,J,L⟩
    · exact (existsStop ⟨P.1,P.2.1,N⟩).elim
    let Q : RowState Ω := (extendPair P.1.1 P.1.2 x y,P.1.2+1)
    have B : LossAdvance c q U P.1 Q := ⟨x,y,s,R,A,J,rfl,L⟩
    exact ⟨⟨Q,P.2.1.tail B,L⟩,B⟩
  choose next N using step
  let V : ℕ→Z := Nat.rec start (fun _ P=>next P)
  exact ⟨fun i=>(V i).1,rfl,fun i=>N (V i)⟩

/-- The infinite alternative is a real chain of unbounded suitable
source widths; the inserted requests AND answers are strictly
increasing at the same fixed roof. -/
theorem infinite_loss_geometry {P : ℕ→RowState Ω}
    (start : P 0=(W,l)) (step : ∀ i,LossAdvance c q U (P i) (P (i+1))) :
    ∃ X Y : ℕ→Ω,
      StrictMono X ∧ StrictMono Y ∧ (∀ i,X i<q ∧ Y i<q) ∧
      (∀ i,(P i).2=l+i ∧ (P i).1.length=2*(l+i)) ∧
      ∀ i,(P (i+1)).1=extendPair (P i).1 (P i).2 (X i) (Y i) := by
  classical
  have get (i : ℕ) : ∃ x y,Suitable ((P i).1++[q]) (P i).2 ∧
      ReqAt ((P i).1++[q]) (P i).2 [x] ∧
      Answer (BelowR Fact q) ((P i).1++[q]) (P i).2 [x] [y] ∧
      P (i+1)=(extendPair (P i).1 (P i).2 x y,(P i).2+1) := by
    obtain ⟨x,y,s,R,A,_,e,_⟩:=step i
    exact ⟨x,y,s,R,A,e⟩
  choose X Y s R A eq using get
  have len (i) : (P i).1.length=2*(P i).2 := by have := (s i).1;simp at this;omega
  have stride (i) : (P i).2=l+i := by
    induction i with
    | zero=>rw [start];simp
    | succ i ih=>rw [eq i];simp [ih];omega
  have eqW (i) : (P (i+1)).1=extendPair (P i).1 (P i).2 (X i) (Y i) :=
    congrArg Prod.fst (eq i)
  have eql (i) : (P (i+1)).2=(P i).2+1 := congrArg Prod.snd (eq i)
  have xmem (i) : X i∈((P (i+1)).1++[q]).take (P (i+1)).2 := by
    rw [List.take_append_of_le_length (by have := len (i+1);omega),eqW,eql]
    rw [pair_take (len i)]
    simp
  have ymem (i) : Y i∈(P (i+1)).1 := by rw [eqW];simp [extendPair,expand]
  have xx (i) : X i<X (i+1) :=
    ((R (i+1)).2.2 _ (by simp)).1 _ (xmem i)
  have yy (i) : Y i<Y (i+1) := ((answer_one_iff (len (i+1))).mp (A (i+1))).1 _ (ymem i)
  exact ⟨X,Y,strictMono_nat_of_lt_succ xx,strictMono_nat_of_lt_succ yy,
    fun i=>⟨req_lt (len i) (R i),((answer_one_iff (len i)).mp (A i)).2.1⟩,
    fun i=>⟨stride i,(len i).trans (congrArg (2*·) (stride i))⟩,eqW⟩

#print axioms loss_chain_or_stop
#print axioms infinite_loss_geometry
end LogicUnity.CrossRepo.DotIClosureSignedSplice
