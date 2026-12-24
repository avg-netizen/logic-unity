
import LogicUnity.CrossRepo.DotIClosureSignedSpliceBadRank
import LogicUnity.CrossRepo.DotIClosureSignedSpliceRankLimit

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
variable {a b c q x y : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

noncomputable def imageCost (c q : Ω) (P : RowState Ω) (f : Ω→Ω) : Ordinal.{u} :=
  badCost (spliceAt c id f q) (P.1.map (spliceAt c id f)) P.2

def ImageRankBlocked (c q : Ω) (W : List Ω) (l : ℕ) (x : Ω) (f : Ω→Ω) : Prop :=
  ImageBlocked c q W l x f ∧
  ∀ y,Answer (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)++[spliceAt c id f q]) l [x] [y] →
    badCost (spliceAt c id f q) (extendPair (W.map (spliceAt c id f)) l x y) (l+1) <
      imageCost c q (W,l) f

def RankAdvance (c q : Ω) (U : Ultrafilter (Ω→Ω)) (P Q : RowState Ω) : Prop :=
  LossAdvance c q U P Q ∧ ∀ᶠ f in U.toFilter,imageCost c q Q f < imageCost c q P f

/-- The fixed source Answer used in a stable step remains a true
native intermediate Answer in the image eventually. -/
theorem fixed_answer_event (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (s : Suitable (W++[q]) l)
    (R : ReqAt (W++[q]) l [x])
    (A : Answer (BelowR Fact q) (W++[q]) l [x] [y]) :
    ∀ᶠ f in U.toFilter,Answer (BelowR Fact (spliceAt c id f q))
      (W.map (spliceAt c id f)++[spliceAt c id f q]) l
        [spliceAt c id f x] [spliceAt c id f y] := by
  classical
  have size : W.length=2*l := by have := s.1;simp at this;omega
  have P := (answer_one_iff size).mp A
  have xq := req_lt size R
  have low : ∀ z∈extendPair W l x y,z<q := by
    intro z hz
    simp only [extendPair,expand,List.mem_append,List.mem_singleton] at hz
    rcases hz with ((h|rfl)|h)|rfl
    exacts [(P.1 _ (List.mem_of_mem_take h)).trans P.2.1,xq,
      (P.1 _ (List.mem_of_mem_drop h)).trans P.2.1,P.2.1]
  let F := insert y (W++[q]).toFinset
  have sub (z : Ω) (hz : z∈W++[q]) : z∈F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
  have iy : y∈F := Finset.mem_insert_self ..
  refine ((E (extendPair W l x y) (l+1) low).and (splice_mono_event reg u v F)).mono ?_
  intro f ⟨Q,M⟩
  let σ := spliceAt c id f
  have len' : (W.map σ).length=2*l := by simpa
  refine (answer_one_iff len').mpr ⟨?_,M _ iy _ (sub _ (by simp)) P.2.1,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    exact M _ (sub _ (List.mem_append_left _ hw)) _ iy (P.1 _ hw)
  · rw [←extendPair_map];exact Q.mp P.2.2

/-- Choose blocked requests by ORDINAL MINIMAL native negative
rank. A stable continuation now has an actual strict decrease
of the least image-negative rank, not merely a new bad row. -/
theorem ranked_loss_step (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (aq : a<q) (small : (Set.Iio q).Countable)
    (L : EvLoss c q U W l) :
    LossStop c q U W l ∨ ∃ Q,RankAdvance c q U (W,l) Q := by
  classical
  obtain ⟨T,N⟩:=L
  rcases U.em (fun f=>Basic (BelowR Fact (spliceAt c id f q)) (spliceAt c id f q)
    (W.map (spliceAt c id f)++[spliceAt c id f q]) l) with B|B
  · have Q : ∀ᶠ f in U.toFilter,∃ x,ImageRankBlocked c q W l x f := by
      refine (N.and B).mono ?_
      intro f ⟨N,B⟩
      obtain ⟨x,s,R,K⟩:=rank_blocked N B
      exact ⟨x,⟨s,R,fun y A=>(K y A).1⟩,fun y A=>(K y A).2⟩
    let w (f : Ω→Ω) := if H : ∃ x,ImageRankBlocked c q W l x f then H.choose else q
    have Q' : ∀ᶠ f in U.toFilter,ImageRankBlocked c q W l (w f) f :=
      Q.mono fun f h=>by simp only [w,dif_pos h];exact h.choose_spec
    by_cases stable : ∃ x<q,∀ᶠ f in U.toFilter,w f=spliceAt c id f x
    · right
      obtain ⟨x,xq,H⟩:=stable
      have J : ∀ᶠ f in U.toFilter,ImageRankBlocked c q W l (spliceAt c id f x) f :=
        (Q'.and H).mono fun _ ⟨Q,h⟩=>h ▸ Q
      have J' := J.mono (fun _ Q=>Q.1)
      obtain ⟨s,R⟩:=fixed_request_pull reg u v J'
      obtain ⟨y,A,V⟩:=fact_steps q W l T s x R
      let P : RowState Ω := (extendPair W l x y,l+1)
      have step : LossAdvance c q U (W,l) P :=
        ⟨x,y,s,R,A,J',rfl,V,advance_fixed reg u v E T s R A J'⟩
      refine ⟨P,step,?_⟩
      refine (J.and (fixed_answer_event reg u v E s R A)).mono ?_
      intro f ⟨K,A⟩
      have H := K.2 _ A
      simpa only [imageCost,P,extendPair_map] using H
    left
    right
    have s : Suitable (W++[q]) l := by
      obtain ⟨f,J⟩:=Q'.exists
      simpa [Suitable] using J.1.1
    have len : W.length=2*l := by have := s.1;simp at this;omega
    have roof : ∀ᶠ f in U.toFilter,w f<spliceAt c id f q :=
      Q'.mono fun f J=>req_lt (by simpa using len : (W.map (spliceAt c id f)).length=2*l) J.1.2.1
    have escape (z) (zq : z<q) : ∀ᶠ f in U.toFilter,w f≠spliceAt c id f z :=
      (U.em (fun f=>w f=spliceAt c id f z)).resolve_left (fun h=>stable ⟨z,zq,h⟩)
    obtain ⟨t,G⟩:=gap_cut reg u v roof escape
    refine ⟨w,t,G,?_,?_,Q'.mono fun _ J=>J.1⟩
    · intro z hz
      have zq := before_last T _ (List.mem_of_mem_take hz)
      by_contra! tz
      obtain ⟨f,J,K⟩:=(Q'.and (G.2.2 z tz zq.le)).exists
      have R := J.1.2.1.2.2 (w f) (by simp)
      have E : spliceAt c id f z∈(W.map (spliceAt c id f)++[spliceAt c id f q]).take l := by
        rw [←List.map_singleton,←List.map_append,←List.map_take,
          List.take_append_of_le_length (by omega)]
        exact List.mem_map_of_mem hz
      exact K.asymm (R.1 _ E)
    · intro z hz
      by_contra! zt
      obtain ⟨f,J,K⟩:=(Q'.and (G.2.1 z zt)).exists
      have R := J.1.2.1.2.2 (w f) (by simp)
      have E : spliceAt c id f z∈(W.map (spliceAt c id f)++[spliceAt c id f q]).drop l := by
        rw [←List.map_singleton,←List.map_append,←List.map_drop,
          List.drop_append_of_le_length (by omega)]
        exact List.mem_map_of_mem (List.mem_append_left _ hz)
      exact K.asymm (R.2 _ E)
  exact .inl (.inl (ev_basic_input_gap reg u v E aq small T B))

/-- Complete rank-sensitive loss alternative. A finite path to a
real input/request gap, or a genuine infinite stable source chain
whose actual image-negative ranks descend eventually and whose
ordinary eventual ordinal bounds stabilize at one nonzero limit.
This identifies a substantive new rank-limit obstruction instead
of claiming that a varying-image negative induction is impossible. -/
theorem ranked_loss_alternative (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (aq : a<q) (small : (Set.Iio q).Countable)
    (L : EvLoss c q U W l) :
    (∃ P,LossReach c q U (W,l) P ∧ LossStop c q U P.1 P.2) ∨
    (∃ P : ℕ→RowState Ω,P 0=(W,l) ∧
      (∀ i,RankAdvance c q U (P i) (P (i+1))) ∧
      ∃ N r,0<r ∧ (∀ p,¬p⋖r) ∧ ∀ n,N≤n→
      evBound U (imageCost c q (P n))=r ∧
      (∀ᶠ f in U.toFilter,imageCost c q (P n) f<r) ∧
      ∀ p<r,∀ᶠ f in U.toFilter,p < imageCost c q (P n) f) := by
  classical
  by_cases existsStop : ∃ P,LossReach c q U (W,l) P ∧ LossStop c q U P.1 P.2
  · exact .inl existsStop
  right
  let Z := {P : RowState Ω // LossReach c q U (W,l) P ∧ EvLoss c q U P.1 P.2}
  let start : Z := ⟨(W,l),.refl,L⟩
  have step (P : Z) : ∃ Q : Z,RankAdvance c q U P.1 Q.1 := by
    rcases ranked_loss_step reg u v E aq small P.2.2 with N|⟨Q,K⟩
    · exact (existsStop ⟨P.1,P.2.1,N⟩).elim
    obtain ⟨x,y,s,R,A,J,eq,L⟩:=K.1
    exact ⟨⟨Q,P.2.1.tail K.1,L⟩,K⟩
  choose next J using step
  let V : ℕ→Z := Nat.rec start (fun _ P=>next P)
  let P (i : ℕ) := (V i).1
  have K (i) : RankAdvance c q U (P i) (P (i+1)) := J (V i)
  exact ⟨P,rfl,K,infinite_ev_descent_limit (fun i=>imageCost c q (P i)) (fun i=>(K i).2)⟩

#print axioms fixed_answer_event
#print axioms ranked_loss_step
#print axioms ranked_loss_alternative
end LogicUnity.CrossRepo.DotIClosureSignedSplice
