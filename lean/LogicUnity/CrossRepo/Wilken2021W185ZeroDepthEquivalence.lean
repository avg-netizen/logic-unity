import LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
namespace LogicUnity.CrossRepo.Wilken2021W185ZeroDepthEquivalence
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
open LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (queried)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W179WideProperExtension
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open LogicUnity.CrossRepo.Wilken2021W183UnitSingletonNoExtension
open LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
noncomputable section
private theorem head_map_end (r : List O) (ne : r≠[]) :
    headVal (r.map tEnd)=tEnd (headVal r) := by
  cases r with
  | nil => exact (ne rfl).elim
  | cons a t => rfl

private theorem all_singleton_of_head_bound (g : Grid) (x : O)
    (ne : ∀ r∈g,r≠[]) (links : SingleLinks g)
    (wide : ∀ r∈g,1 < r.length → x < tEnd (headVal r))
    (B : tEnd (firstVal g) ≤ x) :
    ∀ r∈g, r.length=1 := by
  induction g with
  | nil => simp
  | cons a t ih =>
    have n := ne a (by simp)
    have e : a.length=1 := by
      have p := List.length_pos_iff.2 n
      by_contra nh
      exact (wide a (by simp) (by omega)).not_ge B
    obtain ⟨u,v,eh⟩ := List.exists_cons_of_ne_nil n
    have ev : v=[] := by rw [eh] at e; simpa using e
    have ua : a=[u] := by rw [eh,ev]
    intro r R
    rcases List.mem_cons.1 R with E|H
    · exact E.symm ▸ e
    · cases t with
      | nil => simp at H
      | cons b t =>
        apply ih (fun y M => ne y (List.mem_cons_of_mem _ M)) ?_ (fun y M W => wide y (List.mem_cons_of_mem _ M) W) ?_ r H
        · intro k v z w M
          exact links (a::k) v z w (by simp [M])
        · have Bt : tEnd u≤x := by simpa [ua,firstVal,firstRow,headVal] using B
          exact (links [] u b t (by simp [ua])).trans Bt

private theorem floor_root_eq {x : O} (root : x ∈ range upsilon) (e : IsEps x) :
    floorBase x=x := by
  obtain ⟨j,rfl⟩ := root
  rw [floorBase,root_index j,max_eq_left (one_lt_of_eps e).le]

private theorem no_candidates_first (g : Grid) : ¬(candidates g 1).Nonempty := by
  rintro ⟨a,h⟩
  obtain ⟨_,_,i,_,_⟩ := candidate_exact.1 h
  omega

private theorem first_root_unit_lt (c : IndexChain) {x : O}
    (P : endpoint c.rows 1 1=x) (L : upsilon (initialSegment c.rows).1 < x) (E : IsEps x) :
    (unit c.rows 1).value < x := by
  rw [unit_virtual (no_candidates_first _)]
  obtain ⟨r,t,R⟩ := List.exists_cons_of_ne_nil c.nonempty
  have rn := c.nonemptyRow r (by simp [R])
  have F : fallback c.rows 1=fallback [r] 1 := by rw [R]; exact fallback_append (g := [r]) (by simp) t (by simp)
  have l : (initialSegment [r]).1=(initialSegment c.rows).1 := by rw [R]; rfl
  have a : headVal (r.map tEnd)=x := by
    rw [head_map_end r rn,← P,endpoint,nth_head,R]
    rfl
  have sig : signature [r]=[] := by
    change scan (initialSegment [r]).1 1 none [headVal (r.map tEnd)]=[]
    rw [a,l,scan,if_neg L.not_gt]
    rfl
  rw [F,fallback,sig]
  change 1+upsilon (initialSegment [r]).1 < x
  rw [← max_root,l]
  exact max_lt L (one_lt_of_eps E)

private theorem fresh_fallback (p : Grid) (u : O) (x : O)
    (X : tEnd u=x) (H : ∀ z∈(assoc p).map headVal,x≤z) :
    let g := p++[[u]]
    let l := (initialSegment g).1
    (fallback g g.length).value =
      if x < upsilon l then floorBase x else max (upsilon l) 1 := by
  subst x
  by_cases pn : p=[]
  · subst p
    let l := (initialSegment ([[u]]:Grid)).1
    have sig : signature [[u]]=scan l 1 none [tEnd u] := rfl
    by_cases b : tEnd u < upsilon l
    · have S : signature ([[u]]:Grid)=[(1,upsilonSeg (tEnd u))] := by rw [sig,scan,if_pos b]; rfl
      change (fallback ([[u]]:Grid) 1).value=(if tEnd u < upsilon l then floorBase (tEnd u) else _)
      rw [if_pos b,fallback,S]
      simp [floorBase,max_root]
    · have S : signature ([[u]]:Grid)=[] := by rw [sig,scan,if_neg b]; rfl
      change (fallback ([[u]]:Grid) 1).value=(if tEnd u < upsilon l then floorBase (tEnd u) else _)
      rw [if_neg b,fallback,S]
      exact (max_root _).symm
  · let g := p++[[u]]
    let l := (initialSegment g).1
    have E : l=(initialSegment p).1 := congrArg Prod.fst (initial_append pn [[u]])
    have S := exact_fallback p pn u H
    have Sb : (if tEnd u < upsilon l then _ else _) := E.symm ▸ S
    change (fallback g g.length).value=_
    by_cases z : tEnd u < upsilon l
    · exact (if_pos z ▸ Sb).1.trans (if_pos z).symm
    · exact (congrArg UnitRef.value (if_neg z ▸ Sb).1).trans (if_neg z).symm

theorem strict_virtual_closed_roof_is_single_root (c : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) (p : Grid) (u : O) (shape : c.rows=p++[[u]])
    (N : ¬ (candidates c.rows c.rows.length).Nonempty)
    (B : (unit c.rows c.rows.length).value < tEnd u)
    (roof : tEnd u=infOp (unit c.rows c.rows.length).value) :
    c.rows=[[tEnd u]] ∧ value fixedOps c.rows=tEnd u ∧ tEnd u ∈ range upsilon := by
  let g := c.rows
  let x := tEnd u
  let l := (initialSegment g).1
  let a := (unit g g.length).value
  have good := good_regular c G.1 nz
  have u0 := good.pos [u] (by simp [shape]) u (by simp)
  have xp : IsAddPrincipal x := tEnd_spec u0
  have xf : x < ω₁ := (tEnd_le u0).trans_lt (G.2.2 [u] (by simp [shape]) u (by simp))
  have il : 1 ≤ g.length := List.length_pos_iff.2 c.nonempty
  have lg : g.length=p.length+1 := by simp [g,shape]
  have oc : a < ω₁ := B.trans xf
  obtain ⟨⟨k,K,anc⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 g.length il le_rfl).1
  obtain ⟨S,Sb,_⟩ := Scope.ofAnchor K anc oc
  change S.stack.base=a at Sb
  have root : x∈range upsilon := by
    change x=infOp a at roof
    rw [roof,← Sb,S.stack.shared_inf S.legal,Block.floor,← upsilon_add_one]
    exact ⟨_,rfl⟩
  have eps : IsEps x := by
    obtain ⟨k,ke⟩ := root
    rw [← ke]
    exact upsilon_eps k (by intro z; exact xp.2 (by simp [z,upsilon_zero] at ke; exact ke.symm))
  have U : (unit g g.length)=fallback g g.length := unit_virtual N
  have Q : query x (historyAt 0 p)=none := by
    cases Q' : query x (historyAt 0 p) with
    | none => rfl
    | some e =>
      have pick : picked g p.length=some e := by
        unfold picked
        rw [show g=p++[[u]] from shape,head_last,hist_prefix,query_compress]
        exact Q'
      have adr := (picked_named (show p.length < g.length by rw [lg]; omega) pick).1
      rw [← lg,U] at adr
      have v := congrArg Prod.snd adr
      change (fallback g g.length).address.2=e.1.2+1 at v
      rw [fallback_zero_column] at v
      omega
  obtain ⟨pL,_,cross⟩ := List.isChain_append.1 (chain_links.2 (show Good (p++[[u]]) from shape ▸ good).links)
  have hn : ∀ h∈p,h≠[] := fun h H => good.rows _ (by rw [shape]; exact List.mem_append_left _ H)
  have T : ∀ v,p.getLast?=some [v] → x ≤ tEnd v := by
    intro v V
    exact cross [v] (by simp [V]) [u] (by simp) v rfl
  have pre := fresh_minimum p x hn (chain_links.1 pL) Q T
  have avg : ∀ h∈p, x ≤ tEnd (headVal h) := by
    intro h H
    have M : headVal (h.map tEnd)∈(assoc p).map headVal :=
      List.mem_map_of_mem (List.mem_map_of_mem H)
    rw [head_map_end _ (hn _ H)] at M
    exact pre _ M
  have FU := fresh_fallback p u x rfl pre
  change (fallback (p++[[u]]) (p++[[u]] : Grid).length).value =
    (if x < upsilon (initialSegment (p++[[u]])).1 then floorBase x else max (upsilon (initialSegment (p++[[u]])).1) 1) at FU
  rw [← shape] at FU
  have Fa' : a=(if x < upsilon l then floorBase x else max (upsilon l) 1) := (congrArg UnitRef.value U).trans FU
  have low : ¬ x < upsilon l := by
    intro low
    have M := Fa'.trans ((if_pos low).trans (floor_root_eq root eps))
    exact B.ne M
  have Fa : a=max (upsilon l) 1 := Fa'.trans (if_neg low)
  have xF : x=upsilon (l+1) := by
    change x=infOp a at roof
    rwa [Fa,← upsilon_add_one] at roof
  have rawbound : firstVal g ≤ x := by rw [xF]; exact G.1.2.1.2.1
  have pn : p=[] := by
    by_contra pN
    obtain ⟨r,t,R⟩ := List.exists_cons_of_ne_nil pN
    have fp : firstVal p=firstVal g := by rw [show g=p++[[u]] from shape,R]; rfl
    have rm : r∈p := by simp [R]
    have hr : headVal r=firstVal p := by rw [R]; rfl
    have f0 : firstVal p≠0 := by
      rw [← hr]
      cases e : r with
      | nil => exact (hn _ rm e).elim
      | cons v w => exact good.pos r (by rw [shape]; exact List.mem_append_left _ rm) v (by simp [e])
    have firstx : tEnd (firstVal p)=x :=
      le_antisymm ((tEnd_le f0).trans (fp.trans_le rawbound)) (hr ▸ avg _ rm)
    have rawx : firstVal p=x := le_antisymm (fp.trans_le rawbound) (firstx.symm.trans_le (tEnd_le f0))
    have sing : ∀ h∈p,h.length=1 := all_singleton_of_head_bound p x hn (chain_links.1 pL)
      (fun h M W => wide_heads_above p x Q M W) firstx.le
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.1 (sing r rm)
    have vx : v=x := by rw [← rawx,← hr,hv]; rfl
    have r1 : rowAt g 1=[x] := by simp [g,shape,R,hv,vx,rowAt]
    have xend : tEnd x=x := tEnd_of_principal xp.1 xp.2
    have ep1 : endpoint g 1 1=x := by rw [endpoint,nth_head,r1]; exact xend
    have n2 : 1 < g.length := by rw [lg,R]; simp
    have d2 := row_lookup (g:=g) (i:=2) (by omega) (by omega)
    have m2 : rowAt g 2∈c.rows := List.mem_of_getElem? d2
    have h2 : x ≤ endpoint g 2 1 := by
      rw [endpoint,nth_head]
      rw [shape] at m2
      rcases List.mem_append.1 m2 with h|h
      · exact avg _ h
      · rw [List.mem_singleton.1 h]
        exact le_rfl
    have n2raw : nth g 2 1≠0 := by
      rw [nth_head]
      cases V : rowAt g 2 with
      | nil => exact (good.rows _ m2 V).elim
      | cons v w => exact good.pos _ m2 v (by simp [V])
    have end_low : x ≤ nth g 2 1 := h2.trans (tEnd_le n2raw)
    have base1 : (maxBase g 1).value=(unit g 1).value := by
      change (baseAt g 1 (rowAt g 1).length).value=_
      rw [r1]; rfl
    have lEnd : lastEnd g 1=x := by rw [lastEnd,r1]; exact xend
    have KK := G.1.2.2.2 1 le_rfl n2
    have K1 : nth g 2 1 < log ω (x/(unit g 1).value)+1 := by
      have K' := KK.1
      unfold critical at K'
      rwa [r1,if_pos (by simp),ep1] at K'
    have Dv : x/(unit g 1).value ≤ x :=
      Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le (unit_one_le G.1.1 il))
    have NX : nth g 2 1=x := end_low.antisymm' ((Order.lt_add_one_iff.1 K1).trans ((log_le_self _ _).trans Dv))
    have lt : upsilon l < x := by rw [xF]; exact upsilon_strictMono (lt_add_one _)
    have L := first_root_unit_lt c ep1 lt eps
    have Bad := KK.2 (by rwa [base1,lEnd]) (lEnd.symm ▸ eps)
    exact Bad (NX.trans lEnd.symm)
  have Uraw : u=x := by
    have A : firstVal g=u := by simp [g,shape,pn,firstVal,firstRow,headVal]
    exact le_antisymm (A ▸ rawbound) (tEnd_le u0)
  have Sh : c.rows=[[x]] := by simp [shape,pn,Uraw]
  refine ⟨Sh,?_,root⟩
  have Kx : fixedOps.kappa [] x=x := (fixed_kappa_global x xf xp).trans (if_pos root)
  unfold value
  rw [Sh]
  change valueAt fixedOps [[x]] 1 1=x
  simp [valueAt,indexValue,evalArgument,ers,ref,nth,entryAt,Kx]

theorem zero_depth_iff_no_proper_extension (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (ordinary : value fixedOps c.rows ∉ range upsilon) :
    fixedDepth c.rows=some 0 ↔ ¬ ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows := by
  have nz : c.rows≠[[0]] := by
    intro Z
    have K0 : fixedOps.kappa [] 0=0 := by
      change (trackingPair [] 0).1=_
      have ct : (0:O)<ω₁ := (natCast_lt_omega0 0).trans omega0_lt_omega_one
      rw [trackingPair,if_pos rfl,dif_pos ct,globalFix.eq_def,dif_pos rfl]
    have V : value fixedOps c.rows=0 := by
      rw [Z]
      change valueAt fixedOps [[0]] 1 1=0
      simp [valueAt,indexValue,evalArgument,ers,ref,nth,entryAt,K0]
    exact ordinary ⟨0,upsilon_zero.trans V.symm⟩
  by_cases W : 1 < (rowAt c.rows c.rows.length).length
  · exact wide_depth_zero_iff_no_extension c G T W
  let i := c.rows.length
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have R := row_lookup (g:=c.rows) il le_rfl
  have rn := c.nonemptyRow _ (List.mem_of_getElem? R)
  have w : (rowAt c.rows c.rows.length).length=1 := by
    have pos : 0 < (rowAt c.rows c.rows.length).length := List.length_pos_iff.2 rn
    omega
  by_cases M : nextRows c.rows=none
  · let p := c.rows.dropLast
    let r := c.rows.getLast c.nonempty
    have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
    have R' : rowAt c.rows c.rows.length=r := by rw [E]; simp [rowAt]
    obtain ⟨u,ur⟩ := List.length_eq_one_iff.1 (R' ▸ w)
    have Sh : c.rows=p++[[u]] := by rw [E,ur]
    let a := (unit c.rows i).value
    let x := tEnd u
    have last : lastEnd c.rows i=x := by simp [i,Sh,x,lastEnd,rowAt]
    have X : endpoint c.rows i 1=x := by simp [i,x,Sh,endpoint,nth,entryAt]
    have mb : (maxBase c.rows i).value=a := by
      change (baseAt c.rows i (rowAt c.rows i).length).value=_
      rw [show (rowAt c.rows i).length=1 from w]
      rfl
    have h : choose 1 a x=none := by
      unfold nextRows at M
      change (choose (rowAt c.rows i).length (maxBase c.rows i).value (lastEnd c.rows i)).map _=none at M
      rw [show (rowAt c.rows i).length=1 from w,mb,last] at M
      simpa using M
    rcases (choose_none_iff ..).1 h with ⟨up,Rx⟩|⟨_,eq⟩|⟨bad,_⟩
    · exfalso
      have u0 := (good_regular c G.1 nz).pos [u] (by simp [Sh]) u (by simp)
      have ct : x < ω₁ := (tEnd_le u0).trans_lt (G.2.2 [u] (by simp [Sh]) u (by simp))
      obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i il le_rfl).1
      obtain ⟨S,B,C⟩ := Scope.ofAnchor L A (up.trans ct)
      change S.stack.base=a at B
      have H : x ≤ infOp a := (X.symm ▸ cap.trans_eq C.symm).trans
        ((stack_cap_le_inf S.legal).trans_eq (congrArg infOp B))
      obtain ⟨j,J⟩ := Rx
      have low := infinity_below_root (S.stack.baseE S.legal) (B.trans_lt (up.trans_eq J.symm))
      rw [B,J] at low
      have roof : x=infOp a := H.antisymm low
      by_cases N : (candidates c.rows i).Nonempty
      · exact (named_unit_no_strict_closed_roof c G nz il le_rfl N) ⟨X.symm ▸ up,X.symm ▸ roof⟩
      · obtain ⟨_,eq,rt⟩ := strict_virtual_closed_roof_is_single_root c G nz p u Sh N up roof
        exact ordinary (eq.symm ▸ rt)
    · exact unit_singleton_zero_iff_no_extension c G w (eq.trans last.symm) nz
    · exact (bad rfl).elim
  · exact nonterminal_singleton_zero_iff_no_extension c G T nz w M

#print axioms zero_depth_iff_no_proper_extension

#print axioms strict_virtual_closed_roof_is_single_root
end
end LogicUnity.CrossRepo.Wilken2021W185ZeroDepthEquivalence
