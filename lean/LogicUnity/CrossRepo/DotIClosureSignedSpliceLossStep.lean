
import LogicUnity.CrossRepo.DotIClosureSignedSpliceInputGap
import LogicUnity.CrossRepo.DotIClosureSignedSpliceGainTrace

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative DotIClosureLinked
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q x y : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

def ImageBlocked (c q : Ω) (W : List Ω) (l : ℕ) (x : Ω) (f : Ω→Ω) : Prop :=
  let σ := spliceAt c id f
  Suitable (W.map σ++[σ q]) l ∧ ReqAt (W.map σ++[σ q]) l [x] ∧
    ∀ y,Answer (BelowR Fact (σ q)) (W.map σ++[σ q]) l [x] [y] →
      ¬Fact (extendPair (W.map σ) l x y++[σ q]) (l+1)

def EvLoss (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  Fact (W++[q]) l ∧
    ∀ᶠ f in U.toFilter,¬Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l

def EvRequestGap (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  ∃ w : (Ω→Ω)→Ω,∃ t,GapCut c q t U w ∧
    (∀ z∈W.take l,z<t) ∧ (∀ z∈W.drop l,t≤z) ∧
    ∀ᶠ f in U.toFilter,ImageBlocked c q W l (w f) f

def LossStop (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  BasicInputGap c q U W l ∨ EvRequestGap c q U W l

/-- Pull back a stable image request on finite signed support.
The source true row supplies its ordinary shape. -/
theorem fixed_request_pull (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (J : ∀ᶠ f in U.toFilter,ImageBlocked c q W l (spliceAt c id f x) f) :
    Suitable (W++[q]) l ∧ ReqAt (W++[q]) l [x] := by
  classical
  let F := insert x (W++[q]).toFinset
  obtain ⟨f,B,M⟩:=(J.and (splice_mono_event reg u v F)).exists
  let σ := spliceAt c id f
  have sub (z : Ω) (hz : z∈W++[q]) : z∈F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
  have ix : x∈F := Finset.mem_insert_self ..
  have ref (y z : Ω) (hy : y∈F) (hz : z∈F) (yz : σ y<σ z) : y<z := by
    by_contra! h
    rcases h.eq_or_lt with e|e
    · exact yz.ne (congrArg σ e.symm)
    exact yz.asymm (M _ hz _ hy e)
  have s : Suitable (W++[q]) l := by simpa [Suitable] using B.1
  have req : ReqAt ((W++[q]).map σ) l [σ x] := by
    simpa only [List.map_append,List.map_singleton] using B.2.1
  refine ⟨s,by
    refine ⟨by simp,by simp,?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    have R := req.2.2 (σ z) (by simp)
    constructor
    · intro y hy
      apply ref _ _ (sub _ (List.mem_of_mem_take hy)) ix
      exact R.1 _ (by rw [←List.map_take];exact List.mem_map_of_mem hy)
    · intro y hy
      apply ref _ _ ix (sub _ (List.mem_of_mem_drop hy))
      exact R.2 _ (by rw [←List.map_drop];exact List.mem_map_of_mem hy)⟩

/-- A fixed genuine source Answer transfers eventually by the exact
lower signed support. The blocked image request then gives a
source-positive/image-negative continuation at the SAME roof. -/
theorem advance_fixed (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (T : Fact (W++[q]) l)
    (s : Suitable (W++[q]) l) (R : ReqAt (W++[q]) l [x])
    (A : Answer (BelowR Fact q) (W++[q]) l [x] [y])
    (J : ∀ᶠ f in U.toFilter,ImageBlocked c q W l (spliceAt c id f x) f) :
    ∀ᶠ f in U.toFilter,¬Fact ((extendPair W l x y).map (spliceAt c id f)++[spliceAt c id f q]) (l+1) := by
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
  refine ((E (extendPair W l x y) (l+1) low).and ((splice_mono_event reg u v F).and J)).mono ?_
  intro f ⟨Q,M,K⟩
  let σ := spliceAt c id f
  have len' : (W.map σ).length=2*l := by simpa
  have A' : Answer (BelowR Fact (σ q)) (W.map σ++[σ q]) l [σ x] [σ y] := by
    refine (answer_one_iff len').mpr ⟨?_,M _ iy _ (sub _ (by simp)) P.2.1,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
      exact M _ (sub _ (List.mem_append_left _ hw)) _ iy (P.1 _ hw)
    · rw [←extendPair_map];exact Q.mp P.2.2
  rw [extendPair_map]
  exact K.2.2 _ A'

theorem ev_loss_step (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (aq : a<q) (small : (Set.Iio q).Countable)
    (L : EvLoss c q U W l) :
    LossStop c q U W l ∨
      ∃ x y,Suitable (W++[q]) l ∧ ReqAt (W++[q]) l [x] ∧
        Answer (BelowR Fact q) (W++[q]) l [x] [y] ∧
        (∀ᶠ f in U.toFilter,ImageBlocked c q W l (spliceAt c id f x) f) ∧
        EvLoss c q U (extendPair W l x y) (l+1) := by
  classical
  obtain ⟨T,N⟩:=L
  rcases U.em (fun f=>Basic (BelowR Fact (spliceAt c id f q)) (spliceAt c id f q)
    (W.map (spliceAt c id f)++[spliceAt c id f q]) l) with B|B
  · have Q : ∀ᶠ f in U.toFilter,∃ x,ImageBlocked c q W l x f := by
      refine (N.and B).mono ?_
      intro f ⟨N,B⟩
      have bad := BadOne.complete N
      cases bad with
      | basic no=>exact (no B).elim
      | @ask _ _ x s R no=>exact ⟨x,s,R,fun y A=>(no _ A).sound⟩
    let w (f : Ω→Ω) := if H : ∃ x,ImageBlocked c q W l x f then H.choose else q
    have Q' : ∀ᶠ f in U.toFilter,ImageBlocked c q W l (w f) f :=
      Q.mono fun f h=>by simp only [w,dif_pos h];exact h.choose_spec
    by_cases stable : ∃ x<q,∀ᶠ f in U.toFilter,w f=spliceAt c id f x
    · right
      obtain ⟨x,xq,H⟩:=stable
      have J : ∀ᶠ f in U.toFilter,ImageBlocked c q W l (spliceAt c id f x) f :=
        (Q'.and H).mono fun _ ⟨Q,h⟩=>h ▸ Q
      obtain ⟨s,R⟩:=fixed_request_pull reg u v J
      obtain ⟨y,A,V⟩:=fact_steps q W l T s x R
      exact ⟨x,y,s,R,A,J,V,advance_fixed reg u v E T s R A J⟩
    left
    right
    have s : Suitable (W++[q]) l := by
      obtain ⟨f,J⟩:=Q'.exists
      simpa [Suitable] using J.1
    have len : W.length=2*l := by have := s.1;simp at this;omega
    have roof : ∀ᶠ f in U.toFilter,w f<spliceAt c id f q :=
      Q'.mono fun f J=>req_lt (by simpa using len : (W.map (spliceAt c id f)).length=2*l) J.2.1
    have escape (z) (zq : z<q) : ∀ᶠ f in U.toFilter,w f≠spliceAt c id f z :=
      (U.em (fun f=>w f=spliceAt c id f z)).resolve_left (fun h=>stable ⟨z,zq,h⟩)
    obtain ⟨t,G⟩:=gap_cut reg u v roof escape
    refine ⟨w,t,G,?_,?_,Q'⟩
    · intro z hz
      have zq := before_last T _ (List.mem_of_mem_take hz)
      by_contra! tz
      obtain ⟨f,J,K⟩:=(Q'.and (G.2.2 z tz zq.le)).exists
      have R := J.2.1.2.2 (w f) (by simp)
      have E : spliceAt c id f z∈(W.map (spliceAt c id f)++[spliceAt c id f q]).take l := by
        rw [←List.map_singleton,←List.map_append,←List.map_take,
          List.take_append_of_le_length (by omega)]
        exact List.mem_map_of_mem hz
      exact K.asymm (R.1 _ E)
    · intro z hz
      by_contra! zt
      obtain ⟨f,J,K⟩:=(Q'.and (G.2.1 z zt)).exists
      have R := J.2.1.2.2 (w f) (by simp)
      have E : spliceAt c id f z∈(W.map (spliceAt c id f)++[spliceAt c id f q]).drop l := by
        rw [←List.map_singleton,←List.map_append,←List.map_drop,
          List.drop_append_of_le_length (by omega)]
        exact List.mem_map_of_mem (List.mem_append_left _ hz)
      exact K.asymm (R.2 _ E)
  exact .inl (.inl (ev_basic_input_gap reg u v E aq small T B))

#print axioms fixed_request_pull
#print axioms advance_fixed
#print axioms ev_loss_step
end LogicUnity.CrossRepo.DotIClosureSignedSplice
