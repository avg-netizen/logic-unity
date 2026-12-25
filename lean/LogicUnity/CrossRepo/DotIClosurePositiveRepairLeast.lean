import LogicUnity.CrossRepo.DotIClosurePositiveRepairSparse

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs:List Ω} {l:ℕ}

/-- Any incoming pin from BELOW the fixed parameter is enough:
its first pin ancestor is sparse, and provides the adjacency
marker needed for a strict retreat. -/
theorem PositiveLimit.retreat_pin_boundary (v:PositiveLimit b S U)
    (C:HighPreserved c U) (pb:p<b) (P:Pin p y) (E:y⋖c) :
    HighPreserved y U := by
  obtain ⟨r,rp,U,P'⟩:=P.first_below
  exact v.retreat_sparse_boundary reg C (rp.trans_lt pb) U.sparse E (P'.at_succ E)

/-- Non-sparse positive cores are genuinely approached by
positive cores, not just by arbitrary ordinal points. -/
theorem nonsparse_core_origins (C:PosCoreI p) (N:¬Sparse p) :
    ∀ t<p,∃ r,t<r∧r<p∧Pin r p∧PosCoreI r := by
  intro t tp
  have e:¬∀ r<p,(∀ z∈({t}:Finset Ω),z<r)→∀ q,¬Fact [r,p,q] 1:=
    fun H=>N ⟨{t},by simpa using tp,H⟩
  push Not at e
  obtain ⟨r,rp,L,q,T⟩:=e
  exact ⟨r,L _ (by simp),rp,⟨q,T⟩,core_of_reach_core (triple T) C⟩

/-- The exact sparse atomic obstruction implies upward motion.
It cannot occur at all in a downward positive limit. -/
theorem PositiveLimit.atomic_up (v:PositiveLimit b S U)
    (C:HighPreserved (stepUp reg b) U) (pb:p<b) (sp:Sparse p)
    (T:Fact [p,b,stepUp reg b] 1) :
    ∀ᶠ f in U.toFilter,b≤f b := by
  have J:=v.retreat_sparse_boundary reg C pb sp (cov_step reg b) T
  exact J b le_rfl

/-- Real residual at the least HIGH-PRESERVED boundary of the
relative component. A sparse core-headed defect has collapsed
to the single adjacent edge at b; all other core-headed
defects force a cofinal chain of earlier positive-core pins.
In the latter case the original last cut lies strictly below
the failing head. Noncore defects are confined to the original
bounded component and have their own cap strictly above b. -/
theorem least_component_residual (v:PositiveLimit b S U)
    (N:¬PosCoreI b) (bs:b<S) (Bad:PositiveDenied reg b F)
    (A:Cut a) (ab:a≤b) :
    ∃ r c xs l p,RelativeRoot r∧Reach r b∧b<c∧c≤reachBound reg r∧c<S∧
      HighPreserved c U∧SplitRow F b c xs l∧xs.head?=some p∧p<c∧
      Fact xs l∧(∀ᶠ f in U.toFilter,PositiveLoss c xs l f)∧
      ((p<b∧PosCoreI p∧
          ((Sparse p∧c=stepUp reg b∧Fact [p,b,c] 1∧
            ∀ᶠ f in U.toFilter,b≤f b)∨
           (a<p∧¬Sparse p∧∀ t<p,∃ r,t<r∧r<p∧Pin r p∧PosCoreI r)))∨
       (¬PosCoreI p∧r≤p∧b<reachBound reg p∧
          ∀ z∈xs.dropLast,z<reachBound reg p)) := by
  obtain ⟨r,R,Rb,br,rs⟩:=component_internal_positive reg
    (positiveLimit_iff.mpr ⟨U,v⟩) N bs
  obtain ⟨c,bc,cs,high,min,atom⟩:=least_boundary_sparse reg v N bs
  have cr:c≤reachBound reg r:=min _ br rs (fun z B=>v.high_side reg R.1 Rb.1 B)
  obtain ⟨xs,l,T,L⟩:=uniform_positive_error reg v Bad bc cs high
  have trueRow:Fact xs l:=(L.exists.choose_spec).1
  have len:=T.len
  have ne:xs≠[]:=by intro e;simp [e] at len
  let p:=xs.head ne
  have hd:xs.head?=some p:=List.head?_eq_some_head ne
  have pc:p<c:=by
    obtain ⟨z,hz,_,zc⟩:=T.low
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    have pair:=T.strict
    rw [e] at pair hz
    rcases List.mem_cons.mp hz with e|e
    · exact e ▸ zc
    exact ((List.pairwise_cons.mp pair).1 _ e).trans zc
  have ap:a≤p:=by
    by_contra! pa
    obtain ⟨z,hz,bz,zc⟩:=T.low
    obtain ⟨w,hw,cw⟩:=T.upper
    have zz:z∈xs.dropLast:=by
      rw [←List.dropLast_append_getLast ne] at hz
      rcases List.mem_append.mp hz with in'|last
      · exact in'
      have eq:z=xs.getLast ne:=List.mem_singleton.mp last
      have wle:w≤xs.getLast ne:=by
        obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hw
        rw [List.getLast_eq_getElem ne]
        exact low_of_at T.strict (by omega : xs.length-1<xs.length) (by omega : i≤xs.length-1) le_rfl
      exact (zc.trans_le cw).not_ge (wle.trans_eq eq.symm) |>.elim
    exact (A trueRow T.len ⟨p,List.mem_of_head? hd,pa⟩ z zz).not_ge (ab.trans bz)
  refine ⟨r,c,xs,l,p,R,Rb,bc,cr,cs,high,T,hd,pc,trueRow,L,?_⟩
  by_cases P:PosCoreI p
  · have pr:p<r:=lt_of_not_ge fun rp=>(relative_wall reg R.1 rp (pc.trans_le cr)).1 P
    have pb:p<b:=pr.trans_le Rb.1
    refine .inl ⟨pb,P,?_⟩
    by_cases sparse:Sparse p
    · have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
        refine (eventually_all_finset F).mpr ?_
        intro z hz
        by_cases Z:c≤z
        · exact (high z Z).mono (fun _ J _=>J)
        exact Eventually.of_forall (fun _ J=>(Z J).elim)
      obtain ⟨f,⟨M,_⟩,B,L'⟩:=((v F).and (FH.and L)).exists
      obtain ⟨eq,tr⟩:=atom F xs l p f M B T hd pb sparse L'
      exact .inl ⟨sparse,eq,tr,v.atomic_up reg (eq ▸ high) pb sparse (eq ▸ tr)⟩
    have ap':a<p:=ap.lt_of_ne fun eq=>sparse (eq ▸ A.first.sparse)
    exact .inr ⟨ap',sparse,nonsparse_core_origins P sparse⟩
  have cbounds:=component_bounds reg R P (pc.trans_le cr)
  have Wne:xs.dropLast≠[]:=by
    intro E
    have len':xs.dropLast.length=0:=by simp [E]
    rw [List.length_dropLast] at len'
    omega
  let q:=xs.getLast ne
  let W:=xs.dropLast
  have eq:W++[q]=xs:=List.dropLast_append_getLast ne
  have hd':W.head?=some p:=by
    have eq':xs.head?=W.head?:=by
      rw [←eq]
      cases hW:W with
      | nil=>exact (Wne (show xs.dropLast=[] from hW)).elim
      | cons w tl=>simp
    exact eq'.symm.trans hd
  have cq:c≤q:=by
    obtain ⟨z,hz,cz⟩:=T.upper
    rw [←eq] at hz
    rcases List.mem_append.mp hz with e|e
    · exact cz.trans ((List.pairwise_append.mp (eq.symm ▸ T.strict)).2.2 z e q (by simp)).le
    · exact cz.trans_eq (List.mem_singleton.mp e)
  have B:b<reachBound reg p:=lt_of_not_ge fun BP=>by
    have Q:=finished_component_positive reg v P BP bc cq hd' (eq.symm ▸ T.len)
    rw [eq] at Q
    obtain ⟨f,L',Q'⟩:=(L.and Q).exists
    exact Q' L'
  refine .inr ⟨P,le_of_not_gt fun pr=>B.not_ge ((cbounds.2 pr).trans Rb.1),B,?_⟩
  intro z hz
  exact ((global_reach_iff reg P).mp (fact_head_reach trueRow T.len hd hz)).2

#print axioms PositiveLimit.retreat_pin_boundary
#print axioms nonsparse_core_origins
#print axioms PositiveLimit.atomic_up
#print axioms least_component_residual
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
