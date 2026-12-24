
import LogicUnity.CrossRepo.DotIClosureSignedSpliceOutputEscape
import LogicUnity.CrossRepo.DotIClosureShiftNativeTrace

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
variable {b c q u0 v0 : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

def ImageOneReply (c q : Ω) (W : List Ω) (l : ℕ) (u0 w : Ω) (f : Ω→Ω) : Prop :=
  let σ := spliceAt c id f
  Answer (BelowR Fact (σ q)) (W.map σ++[σ q]) l [σ u0] [w] ∧
    Fact (extendPair (W.map σ) l (σ u0) w++[σ q]) (l+1)

def EvReplyEscape (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) (u0 : Ω) : Prop :=
  Suitable (W++[q]) l ∧ ReqAt (W++[q]) l [u0] ∧
    (∀ᶠ f in U.toFilter,∃ w,ImageOneReply c q W l u0 w f) ∧
    ∀ H : Finset Ω,(∀ z∈H,z<q) →
      ∀ᶠ f in U.toFilter,∀ w,ImageOneReply c q W l u0 w f →
        w∉H.image (spliceAt c id f)

/-- Requests are transported by the actual finite increasing splice
on their parameters; no global order embedding is assumed. -/
theorem req_event (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (R : ReqAt (W++[q]) l [u0]) :
    ∀ᶠ f in U.toFilter,ReqAt (W.map (spliceAt c id f)++[spliceAt c id f q]) l
      [spliceAt c id f u0] := by
  let F := insert u0 (W++[q]).toFinset
  refine (splice_mono_event reg u v F).mono ?_
  intro f M
  let σ := spliceAt c id f
  have sub (z : Ω) (hz : z∈W++[q]) : z∈F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
  have iu : u0∈F := Finset.mem_insert_self ..
  rw [←List.map_singleton,←List.map_append]
  refine ⟨by simp,by simp,?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  have P := R.2.2 u0 (by simp)
  constructor
  · intro y hy
    rw [←List.map_take] at hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    exact M _ (sub _ (List.mem_of_mem_take hx)) _ iu (P.1 _ hx)
  · intro y hy
    rw [←List.map_drop] at hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    exact M _ iu _ (sub _ (List.mem_of_mem_drop hx)) (P.2 _ hx)

theorem image_reply_event (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (s : Suitable (W++[q]) l) (R : ReqAt (W++[q]) l [u0])
    (T : ∀ᶠ f in U.toFilter,Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l) :
    ∀ᶠ f in U.toFilter,∃ w,ImageOneReply c q W l u0 w f := by
  refine (T.and (req_event reg u v R)).mono ?_
  intro f ⟨V,Q⟩
  exact fact_steps _ _ _ V (by simpa [Suitable] using s) _ Q

/-- A stable successful mapped reply of a fixed source label has a
genuine source Answer at the least changed roof. This only uses
lower exactness on the single finite expanded row. -/
theorem fixed_reply_pull (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (s : Suitable (W++[q]) l)
    (R : ReqAt (W++[q]) l [u0]) (vq : v0<q)
    (A : ∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (spliceAt c id f v0) f) :
    Answer (BelowR Fact q) (W++[q]) l [u0] [v0] := by
  classical
  let F := insert v0 (W++[q]).toFinset
  have len : W.length=2*l := by have := s.1;simp at this;omega
  have sub (z : Ω) (hz : z∈W++[q]) : z∈F :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
  have iv : v0∈F := Finset.mem_insert_self ..
  have reflect (f : Ω→Ω) (M : ∀ x∈F,∀ y∈F,x<y→spliceAt c id f x<spliceAt c id f y)
      (x y : Ω) (hx : x∈F) (hy : y∈F) (h : spliceAt c id f x<spliceAt c id f y) : x<y := by
    by_contra! xy
    rcases xy.eq_or_lt with e|e
    · exact h.ne (congrArg _ e.symm)
    exact h.asymm (M _ hy _ hx e)
  obtain ⟨f,Q,M⟩:=(A.and (splice_mono_event reg u v F)).exists
  have len' : (W.map (spliceAt c id f)).length=2*l := by simpa
  have B := (answer_one_iff len').mp Q.1
  have low (z) (hz : z∈W) : z<v0 :=
    reflect f M _ _ (sub _ (List.mem_append_left _ hz)) iv (B.1 _ (List.mem_map_of_mem hz))
  have uq := req_lt len R
  have Z : ∀ z∈extendPair W l u0 v0,z<q := by
    intro z hz
    simp only [extendPair,expand,List.mem_append,List.mem_singleton] at hz
    rcases hz with ((h|rfl)|h)|rfl
    exacts [(low _ (List.mem_of_mem_take h)).trans vq,uq,
      (low _ (List.mem_of_mem_drop h)).trans vq,vq]
  obtain ⟨g,J,Q⟩:=((E _ _ Z).and A).exists
  refine (answer_one_iff len).mpr ⟨low,vq,J.mpr ?_⟩
  rw [extendPair_map]
  exact ((answer_one_iff (by simpa using len : (W.map (spliceAt c id g)).length=2*l)).mp Q.1).2.2

/-- Exact actual eventual-gain descent. At every later node a *fixed*
source request and a genuinely successful fixed source reply are
used; either the native Basic has a genuine escaped test output,
or every successful image reply escapes all prescribed finite
source pools. There is no imposed completion depth. -/
inductive EvGainPath (c q : Ω) (U : Ultrafilter (Ω→Ω)) : List Ω→ℕ→Prop
  | reflection {W : List Ω} {l : ℕ}
      (E : EvBasicEscape c q U W l) : EvGainPath c q U W l
  | request {W : List Ω} {l : ℕ} {u0 : Ω}
      (E : EvReplyEscape c q U W l u0) : EvGainPath c q U W l
  | later {W : List Ω} {l : ℕ} {u0 v0 : Ω}
      (s : Suitable (W++[q]) l) (R : ReqAt (W++[q]) l [u0])
      (A : Answer (BelowR Fact q) (W++[q]) l [u0] [v0])
      (J : ∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (spliceAt c id f v0) f)
      (next : EvGainPath c q U (extendPair W l u0 v0) (l+1)) :
      EvGainPath c q U W l

theorem eventual_gain_path (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (N : ¬Fact (W++[q]) l)
    (T : ∀ᶠ f in U.toFilter,Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l) :
    EvGainPath c q U W l := by
  classical
  have Bad := BadOne.complete N
  clear N
  induction Bad with
  | basic no => exact .reflection (ev_basic_escape reg u v E no T)
  | @ask W l u0 s R no ih =>
    by_cases good : ∃ w<q,∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (spliceAt c id f w) f
    · obtain ⟨w,wq,J⟩:=good
      have A := fixed_reply_pull reg u v E s R wq J
      have next : ∀ᶠ f in U.toFilter,
          Fact ((extendPair W l u0 w).map (spliceAt c id f)++[spliceAt c id f q]) (l+1) :=
        J.mono fun f Q=>by rw [extendPair_map];exact Q.2
      exact .later s R A J (ih _ A next)
    refine .request ⟨s,R,image_reply_event reg u v s R T,?_⟩
    intro H low
    have K : ∀ᶠ f in U.toFilter,∀ w∈H,¬ImageOneReply c q W l u0 (spliceAt c id f w) f := by
      apply (eventually_all_finset H).mpr
      intro w hw
      exact (U.em (fun f=>ImageOneReply c q W l u0 (spliceAt c id f w) f)).resolve_left
        (fun J=>good ⟨w,low _ hw,J⟩)
    refine K.mono ?_
    intro f Q w T hw
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    exact Q _ hz T

#print axioms req_event
#print axioms fixed_reply_pull
#print axioms eventual_gain_path
end LogicUnity.CrossRepo.DotIClosureSignedSplice
