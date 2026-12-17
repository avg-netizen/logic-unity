import LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
namespace LogicUnity.CrossRepo.Wilken2021W209RejectedNuSibling
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (nextRows nextRows_eq_ec)
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower (operator_nu_strict_base)
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored ceiling)
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization (stack_mu)
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier

open LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment (tsExt_bounded)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixed_kappa_global)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
noncomputable section


private def nuSibling (p : Grid) (r : List O) (z : O) (nonempty : ∀ q∈p, q≠[]) : IndexChain :=
  ⟨p++[r++[z]],by simp,by
    intro q H
    rcases List.mem_append.1 H with H|H
    · exact nonempty q H
    · rw [List.mem_singleton.1 H]
      simp⟩

theorem nu_sibling_iff (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Gd : GuardedRegular d) (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u y : O)
    (C : c.rows=p++[pre++[u]]) (D : d.rows=p++[pre++[u,y]]) :
    (∃ e : IndexChain, e.rows=p++[pre++[u,y+1]] ∧ GuardedRegular e ∧ Tracking e) ↔
      y<segmentMu (tEnd u) := by
  let r := pre++[u]
  let i := p.length+1
  let j := r.length
  have cr : c.rows=p++[r] := C
  have dr : d.rows=p++[r++[y]] := by simpa [r,List.append_assoc] using D
  have il : 1 ≤ i := by simp [i]
  have jl : 1 ≤ j := by simp [j,r]
  have dl : d.rows.length=i := by simp [dr,i]
  have dj : j<(rowAt d.rows i).length := by simp [dr,i,j,rowAt]
  have de : endpoint d.rows i j=tEnd u := by simp [endpoint,nth,entryAt,dr,i,j,r]
  have v : nth d.rows i (j+1)=y := by simp [nth,entryAt,dr,i,j,r]
  obtain ⟨eps,bnd⟩ := edge_current Gd.1.1 il dl.ge jl dj
  rw [de] at eps
  rw [de,v] at bnd
  have muGuard : ¬IsLimitUpsilonRoot (tEnd u) := de ▸ Gd.2.1 i j il dl.ge jl dj
  constructor
  · rintro ⟨e,Es,H,_⟩
    have E : e.rows=p++[r++[y+1]] := by simpa [r,List.append_assoc] using Es
    have el : e.rows.length=i := by simp [E,i]
    have ej : j<(rowAt e.rows i).length := by simp [E,i,j,rowAt]
    have B := (edge_current H.1.1 il el.ge jl ej).2
    have uE : endpoint e.rows i j=tEnd u := by simp [endpoint,nth,entryAt,E,i,j,r]
    have vE : nth e.rows i (j+1)=y+1 := by simp [nth,entryAt,E,i,j,r]
    rw [uE,vE] at B
    exact Order.add_one_le_iff.1 B
  · intro sub
    let e := nuSibling p r (y+1) (fun q H => c.nonemptyRow q (cr.symm ▸ List.mem_append_left _ H))
    have E : e.rows=p++[r++[y+1]] := rfl
    have Es : e.rows=p++[pre++[u,y+1]] := by simpa [r,List.append_assoc] using E
    have head (z : O) : headVal (r++[z])=headVal r := by
      cases re : r with
      | nil =>
        have F : r≠[] := by simp [r]
        exact (F re).elim
      | cons a b => rfl
    have Hsame := same_head_first p (head y)
    have fst : firstVal d.rows=firstVal c.rows := by simpa only [dr,cr] using Hsame
    have guard : firstVal c.rows ≠ upsilon (initialSegment c.rows).1 := by
      intro s
      have F : (initialSegment d.rows).1=(initialSegment c.rows).1 := congrArg (fun x => (upsilonSeg x).1) fst
      obtain ⟨v,Z⟩ := Gd.1.2.1.2.2.1 (fst.trans (s.trans (congrArg upsilon F.symm)))
      have L := congrArg List.getLast? (dr.symm.trans Z)
      simp at L
      have L' := congrArg List.length L
      simp [r] at L'
    have entry (R : r.length=1) :
        (unit c.rows i).value < endpoint c.rows i 1 := by
      have wd : 1<(rowAt d.rows i).length := by
        rw [show rowAt d.rows i=r++[y] by simp [dr,i,rowAt]]
        simp [R]
      have t := Gd.1.2.2.1 i il dl.ge wd
      have ue := same_head_unit p (show r++[y]≠[] by simp) (show r≠[] by simp [r]) (head y)
      have ep : endpoint d.rows i 1=endpoint c.rows i 1 := by
        rw [endpoint,endpoint,nth_head,nth_head,dr,cr]
        simpa [i,rowAt] using congrArg tEnd (head y)
      rw [ep] at t
      rw [dr] at t
      rw [ue,← cr] at t
      exact t
    have nu : NuRegularRows e.rows := by
      intro q Q
      rw [E] at Q
      rcases List.mem_append.1 Q with Q|Q
      · exact G.1.1 q (cr.symm ▸ List.mem_append_left _ Q)
      · rw [List.mem_singleton.1 Q]
        obtain ⟨ord,links⟩ := Gd.1.1 _ (by rw [dr]; simp : r++[y]∈d.rows)
        constructor
        · simpa using ord
        · apply List.isChain_append.2
          refine ⟨(List.isChain_append.1 links).1,by simp,?_⟩
          intro a A b B
          have aU : u=a := by simpa [r,List.getLast?_append] using A
          have bV : y+1=b := by simpa using B
          rw [← aU,← bV]
          exact ⟨eps,Order.add_one_le_iff.2 sub⟩
    have R : KappaNuUpsilon e := nu_regular_extension c e p r (y+1) cr E G.1 nu nz (lt_add_one y).bot_lt.ne' guard entry
    have MD := nu_md_shape c e p pre u (y+1) C Es G.2.1 muGuard
    have u0 : u≠0 := (good_regular c G.1 nz).pos r (by rw [cr]; simp) u (by simp [r])
    have uct : u<ω₁ := G.2.2 r (by rw [cr]; simp) u (by simp [r])
    have xct : tEnd u<ω₁ := (tEnd_le u0).trans_lt uct
    have sc : y+1<ω₁ := ((Order.add_one_le_iff.2 sub).trans (segmentMu_le_inf eps muGuard)).trans_lt
      (infOp_lt_omega1 (.inr eps) xct)
    have count : ∀ q∈e.rows, ∀ z∈q, z<ω₁ := by
      intro q H z Z
      rw [E] at H
      rcases List.mem_append.1 H with H|H
      · exact G.2.2 q (cr.symm ▸ List.mem_append_left _ H) z Z
      · rw [List.mem_singleton.1 H] at Z
        rcases List.mem_append.1 Z with Z|Z
        · exact G.2.2 r (by rw [cr]; simp) z Z
        · exact (List.mem_singleton.1 Z).symm ▸ sc
    refine ⟨e,Es,⟨R,MD,count⟩,.intro e R ?_ ?_⟩
    · intro q H
      rw [E] at H
      rcases prefix_nu_cases p r (y+1) H with P|P
      · have Eq : q=c := by
          have E : q.rows=c.rows := P.trans cr.symm
          cases q
          cases c
          cases E
          rfl
        exact Eq.symm ▸ T
      · rw [← cr] at P
        exact tracking_prefix T P
    · intro H
      have w : 1<(rowAt e.rows e.rows.length).length := by simp [E,rowAt,r]
      exact (w.ne' H).elim


theorem nonmaximal_nu_rejection_forces_380_5a (c d : IndexChain)
    (G : GuardedRegular c) (T : Tracking c) (Gd : GuardedRegular d) 
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u y : O)
    (C : c.rows=p++[pre++[u]]) (D : d.rows=p++[pre++[u,y]])
    (outside : value fixedOps c.rows∉range upsilon) (nonmax : ec c≠some d.rows)
    (reject : ¬∃ e : IndexChain, e.rows=p++[pre++[u,y+1]] ∧ GuardedRegular e ∧ Tracking e) :
    ∃ b : O, ∃ pr : List O, pre=pr++[b] ∧
      tEnd b < tEnd u ∧ IsEps (tEnd u) ∧ tEnd u=segmentMu (tEnd b) ∧
      tEnd u < globalLambda (tEnd b) ∧ y=segmentMu (tEnd u) := by
  let r := pre++[u]
  let i := p.length+1
  let j := r.length
  let a := (maxBase c.rows i).value
  let x := tEnd u
  have cr : c.rows=p++[r] := C
  have dr : d.rows=p++[r++[y]] := by simpa [r,List.append_assoc] using D
  have il : 1 ≤ i := by simp [i]
  have jl : 1 ≤ j := by simp [j,r]
  have dl : d.rows.length=i := by simp [dr,i]
  have cl : c.rows.length=i := by simp [cr,i]
  have dj : j<(rowAt d.rows i).length := by simp [dr,i,j,rowAt]
  have cj : (rowAt c.rows i).length=j := by simp [cr,i,j,rowAt]
  have de : endpoint d.rows i j=x := by simp [endpoint,nth,entryAt,dr,i,j,r,x]
  have ce : lastEnd c.rows i=x := by simp [cr,i,lastEnd,rowAt,r,x]
  have v : nth d.rows i (j+1)=y := by simp [nth,entryAt,dr,i,j,r]
  obtain ⟨eps,bnd⟩ := edge_current Gd.1.1 il dl.ge jl dj
  rw [de] at eps
  rw [de,v] at bnd
  have dn : d.rows≠[[0]] := by
    intro Z
    have H := congrArg List.getLast? (dr.symm.trans Z)
    have L := congrArg List.length (Option.some.inj (by simpa using H :
      some (r++[y])=some [0]))
    simp [r] at L
  have aLt : a<x := by
    by_cases j1 : j=1
    · have hh : headVal (r++[y])=headVal r := by
        cases re : r with
        | nil =>
          have Ne : r≠[] := by simp [r]
          exact (Ne re).elim
        | cons => rfl
      have bEq : a=(unit c.rows i).value := by
        change (baseAt c.rows i (rowAt c.rows i).length).value=_
        rw [cj,j1]
        rfl
      have unitEq := same_head_unit p (show r++[y]≠[] by simp) (show r≠[] by simp [r]) hh
      have wide : 1<(rowAt d.rows i).length := j1 ▸ dj
      have H := Gd.1.2.2.1 i il dl.ge wide
      rw [← j1,de] at H
      rw [dr,unitEq,← cr] at H
      exact bEq ▸ H
    · have j2 : 1<j := jl.lt_of_ne (Ne.symm j1)
      have eq : a=endpoint c.rows i (j-1) := by
        change (baseAt c.rows i (rowAt c.rows i).length).value=_
        rw [base_previous_column _ _ _ (cj.symm ▸ j2),cj]
      have E : endpoint d.rows i (j-1)=endpoint c.rows i (j-1) := by
        simp [endpoint,nth,entryAt,dr,cr,i,List.getElem?_append_left (by change j-1-1<j; omega)]
      have H := nonfinal_strict Gd.1 il dl.ge (by omega : 1≤j-1) (by omega : j-1<j) dj
      rwa [E,← eq,de] at H
  have J : indexOf c=choose j a x := by
    change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_
    rw [cl,cj,ce]
  have xr : x∉range upsilon := by
    intro root
    by_cases j1 : j=1
    · have i1 := nonfinal_root_in_first_row d Gd dn il dl.ge jl dj (de ▸ root)
      have pn : p=[] := by
        apply List.length_eq_zero_iff.1
        change p.length+1=1 at i1
        omega
      have prn : pre=[] := by
        apply List.length_eq_zero_iff.1
        change (pre++[u]).length=1 at j1
        simp at j1
        simpa using j1
      have single : c.rows=[[u]] := by simp [C,pn,prn]
      have two : d.rows=[[u,y]] := by simp [D,pn,prn]
      have H := one_row_root_head d Gd (dl.trans i1) (by simp [two,rowAt]) (by
        exact ((congrArg₂ (endpoint d.rows) i1 j1).symm.trans de) ▸ root)
      have F : u=upsilon ((initialSegment d.rows).1+1) := by simpa [nth,entryAt,two] using H
      have P : IsAddPrincipal u := F.symm ▸ epsP₁₉ (upsilon_succ_eps _)
      have uc : u<ω₁ := G.2.2 [u] (by simp [single]) _ (by simp)
      have U : value fixedOps c.rows=fixedOps.kappa [] u := by
        simp [single,value,rowAt,valueAt,indexValue,evalArgument,ers,ref,nth,entryAt]
      have ur : u∈range upsilon := ⟨_,F.symm⟩
      rw [U,fixed_kappa_global _ uc P,paperGlobalPrincipal,if_pos ur] at outside
      exact outside ur
    · have j2 : 1<j := jl.lt_of_ne (Ne.symm j1)
      have h : indexOf c=none := J.trans ((choose_none_iff _ _ _).2 (.inl ⟨aLt,root⟩))
      have stop : ec c=none := by rw [ec,h]; rfl
      have W : 1<(rowAt c.rows c.rows.length).length := by rw [cl,cj]; exact j2
      have X : lastEnd c.rows c.rows.length≠1 := by rw [cl,ce]; exact (one_lt_of_eps eps).ne'
      obtain ⟨_,val⟩ := stopped_wide_root_row c G W stop X
      rw [val,cl,ce] at outside
      exact outside root
  have yEq : y=segmentMu x := bnd.antisymm (le_of_not_gt (fun Lt =>
    reject ((nu_sibling_iff c d G T Gd nz p pre u y C D).2 Lt)))
  have nν : indexOf c≠some (.nu y) := by
    intro h
    apply nonmax
    rw [ec,h]
    change some (append c.rows (.nu y))=some d.rows
    rw [cr,append_nu_form,dr]
  have pick : choose j a x≠some (.nu y) := fun e => nν (J.trans e)
  have nroot : ¬ (a<x ∧ x∈range upsilon) := fun e => xr e.2
  have j1 : j≠1 := by
    intro e
    apply pick
    unfold choose
    rw [if_neg nroot,if_pos e,if_neg aLt.ne,if_pos ⟨aLt,eps⟩,yEq]
  have exc : x=segmentMu a ∧ x<segmentLambda a := by
    by_contra h
    apply pick
    unfold choose
    rw [if_neg nroot,if_neg j1,if_neg (one_lt_of_eps eps).ne',if_pos ⟨aLt,eps⟩,if_neg h,yEq]
  have j2 : 1<j := jl.lt_of_ne (Ne.symm j1)
  have prepos : pre≠[] := by
    intro Z
    change 1<(pre++[u]).length at j2
    simp [Z] at j2
  let b := pre.getLast prepos
  let pr := pre.dropLast
  have preE : pre=pr++[b] := (List.dropLast_append_getLast prepos).symm
  have k : j-1=pr.length+1 := by simp [j,r,preE]
  have abase : a=tEnd b := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (cj.symm ▸ j2),cj,k]
    simp [endpoint,nth,entryAt,C,i,preE]
  have A := (edge_current G.1.1 il cl.ge (by omega : 1≤j-1) (by rw [cj]; omega)).1
  have MD := G.2.1 i (j-1) il cl.ge (by omega) (by rw [cj]; omega)
  have ae : a=endpoint c.rows i (j-1) := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (cj.symm ▸ j2),cj]
  have MDa : ¬IsLimitUpsilonRoot a := ae ▸ MD
  have la : globalLambda a=segmentLambda a := dif_neg MDa
  rw [← la,abase] at exc
  exact ⟨b,pr,preE,abase ▸ aLt,eps,exc.1,exc.2,yEq⟩

theorem rejected_nu_380_5a (c d : IndexChain)
    (G : GuardedRegular c) (T : Tracking c) (Gd : GuardedRegular d) (Td : Tracking d)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u y : O)
    (C : c.rows=p++[pre++[u]]) (D : d.rows=p++[pre++[u,y]])
    (outside : value fixedOps c.rows∉range upsilon) (nonmax : ec c≠some d.rows)
    (reject : ¬∃ e : IndexChain, e.rows=p++[pre++[u,y+1]] ∧ GuardedRegular e ∧ Tracking e) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd < value fixedOps (c.rows++[[tEnd u+1]]) ∧
        value fixedOps (c.rows++[[tEnd u+1]]) ≤ value fixedOps c.rows+dc := by
  obtain ⟨b,pr,preE,up,eps,Max,below,yEq⟩ :=
    nonmaximal_nu_rejection_forces_380_5a c d G T Gd nz p pre u y C D outside nonmax reject
  rw [preE] at C D
  exact nonmaximal_mu_nu_full_380_5a c d G T Gd Td nz p pr b u y
    (by simpa [List.append_assoc] using C) Max up eps below yEq (by simpa [List.append_assoc] using D)

#print axioms nonmaximal_nu_rejection_forces_380_5a
#print axioms rejected_nu_380_5a

#print axioms nu_sibling_iff
end
end LogicUnity.CrossRepo.Wilken2021W209RejectedNuSibling
