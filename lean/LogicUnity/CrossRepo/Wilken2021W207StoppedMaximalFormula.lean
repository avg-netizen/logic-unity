import LogicUnity.CrossRepo.Wilken2021W206NoCriticalIterateValue
import LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse
namespace LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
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
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier (segmentMu_le_inf)
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation (valueAt_append_rows)
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W193ChiZeroSeparator
open LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (CriticalAt)
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open LogicUnity.CrossRepo.Wilken2021W201FullSubmaximalKappa
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
open LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
noncomputable section
open LogicUnity.CrossRepo.Wilken2021W206NoCriticalIterateValue
open LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W172NontrivialTerminalSingleton

theorem wide_stopped_geometry (c : IndexChain) (G : GuardedRegular c)
    (W : 1 < (rowAt c.rows c.rows.length).length) (S : ec c=none) :
    let a := (maxBase c.rows c.rows.length).value
    let x := lastEnd c.rows c.rows.length
    (x=1 ∧ x<segmentMu a) ∨
      (c.rows.length=1 ∧ a∈range upsilon ∧ a<x ∧ x∈range upsilon ∧
        x=segmentMu a ∧ x=infOp a ∧ nth c.rows c.rows.length (rowAt c.rows c.rows.length).length=x) := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  let j := w-1
  let a := (maxBase g i).value
  let x := lastEnd g i
  change 1 < w at W
  change (x=1 ∧ x<segmentMu a) ∨ _ 
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have ih : i ≤ g.length := le_rfl
  have jl : 1 ≤ j := by dsimp [j]; omega
  have jh : j < w := by dsimp [j]; omega
  have J : j+1=w := by dsimp [j]; omega
  have R := row_lookup il ih
  have nz : c.rows≠[[0]] := by
    intro z
    have H : 1 < (rowAt c.rows c.rows.length).length := W
    simp [z,rowAt] at H
  have wl : (rowAt g i)≠[] := c.nonemptyRow _ (List.mem_of_getElem? R)
  have base : a=endpoint g i j := by
    change (baseAt g i w).value=_
    rw [base_previous_column _ _ _ W]
  have last : x=endpoint g i (j+1) := by
    change tEnd ((rowAt g i).getLastD 0)=endpoint g i (j+1)
    rw [endpoint,nth_current il ih (by omega) (show j+1≤(rowAt g i).length from J.le)]
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast wl]
    simp [List.getLast_eq_getElem,J,w]
  obtain ⟨ae,mu⟩ := edge_current G.1.1 il ih jl jh
  have E : IsEps a := base ▸ ae
  have MD : ¬ IsLimitUpsilonRoot a := base ▸ G.2.1 i j il ih jl jh
  have vn : nth g i (j+1)≠0 := by
    rw [nth_current il ih (by omega) (show j+1≤(rowAt g i).length from J.le)]
    exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
  have hi : x≤nth g i (j+1) := last.trans_le (tEnd_le vn)
  have up : nth g i (j+1)≤segmentMu a := base ▸ mu
  have C : choose w a x=none := by
    change (choose w a x).map (append g)=none at S
    cases K : choose w a x <;> simp [K] at S ⊢
  rcases (choose_none_iff w a x).1 C with ⟨ax,rx⟩ | ⟨q,_⟩ | ⟨_,q⟩
  · obtain ⟨k,kx⟩ := rx
    have L : infOp a≤x := kx ▸ infinity_below_root (.inr E) (ax.trans_eq kx.symm)
    have U := segmentMu_le_inf E MD
    have X := (hi.trans up).antisymm (U.trans L)
    have V := (X ▸ U).antisymm L
    have A : a∈range upsilon := by
      by_contra no
      exact (interior_mu_lambda_lt E no).1.not_ge (L.trans X.le)
    have one := nonfinal_root_in_first_row c G nz il ih jl jh (base ▸ A)
    refine Or.inr ⟨one,A,ax,⟨k,kx⟩,X,V,?_⟩
    change nth g i w=x
    rw [← J]
    exact (up.trans X.ge).antisymm hi
  · exact (W.ne' q).elim
  · refine Or.inl ⟨q,?_⟩
    rw [q]
    by_cases z : a∈range upsilon
    · obtain ⟨k,ak⟩ := eps_root_is_successor E MD z
      rw [ak,segmentMu_endpoint]
      exact one_lt_of_eps (upsilon_succ_eps _)
    · exact interior_mu_gt_one E z

theorem nonfinal_root_forces_root_head (c : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) {i j start : ℕ}
    (il : 1 ≤ i) (ih : i ≤ c.rows.length) (sl : 1 ≤ start) (jl : start ≤ j) (jh : j < (rowAt c.rows i).length)
    (root : endpoint c.rows i j ∈ range upsilon) :
    endpoint c.rows i start ∈ range upsilon := by
  let g := c.rows
  let a := endpoint g i start
  let roof := upsilon (roofIndex a)
  by_contra nr
  have good := good_regular c G.1 nz
  have H (k : ℕ) (kl : start≤k) (kh : k<(rowAt g i).length) :
      endpoint g i k < roof := by
    induction k,kl using Nat.le_induction with
    | base => exact (upsilonSeg_spec a).2.2
    | succ k K ind =>
      have Klen : k < (rowAt c.rows i).length := by change k+1 < (rowAt c.rows i).length at kh; omega
      have E := edge_current G.1.1 il ih (sl.trans K) Klen
      have B : a ≤ endpoint g i k := nonfinal_mono G.1 il ih sl K Klen
      have U := ind (by omega)
      have N := no_root_interior nr B U
      have L := (interior_mu_lambda_lt E.1 N).1.trans_le (infinity_below_root (.inr E.1) U)
      have n : nth g i (k+1) ≠ 0 := by
        rw [nth_current il ih (by omega) kh.le]
        exact good.pos _ (List.mem_of_getElem? (row_lookup il ih)) _ (List.getElem_mem _)
      exact ((tEnd_le n).trans E.2).trans_lt L
  exact no_root_interior nr (nonfinal_mono G.1 il ih sl jl jh) (H j jl jh) root

open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor (max_root)
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation (nth_head)
open LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse (principal_row_value)

theorem one_row_root_head (c : IndexChain) (G : GuardedRegular c)
    (one : c.rows.length=1) (wide : 1 < (rowAt c.rows 1).length)
    (root : endpoint c.rows 1 1 ∈ range upsilon) :
    nth c.rows 1 1=upsilon ((initialSegment c.rows).1+1) := by
  let g := c.rows
  let l := (initialSegment g).1
  let e := endpoint g 1 1
  let v := nth g 1 1
  have gl : 1≤g.length := by change 1≤c.rows.length; omega
  have eE := (edge_current G.1.1 le_rfl gl le_rfl wide).1
  have unitLT : (unit g 1).value < e := G.1.2.2.1 1 le_rfl gl wide
  have head : v=firstVal g := (nth_head g 1).trans (congrArg headVal (firstRow_at g).symm)
  obtain ⟨k,ke⟩ := root
  change upsilon k=e at ke
  change IsEps e at eE
  have kn : k≠0 := by intro z; exact (epsP₁₉ eE).2 (by rw [← ke,z,upsilon_zero])
  have eg : e≥upsilon l := by
    by_contra h
    have lt : e<upsilon l := lt_of_not_ge h
    have no : ¬ (candidates g 1).Nonempty := by
      rintro ⟨p,hp⟩
      obtain ⟨_,_,u,_,_⟩ := candidate_exact.1 (show toLex (ofLex p)∈candidates g 1 from hp)
      omega
    have sig : signature g=[(1,upsilonSeg e)] := by
      have H : (assoc g).map headVal=[e] := by
        cases gEq : c.rows with
        | nil => simp [gEq] at one
        | cons r rs =>
          have rr : rs=[] := by
            simp [gEq] at one
            exact one
          subst rs
          have rne : r≠[] := by
            intro z
            have ww := wide
            simp [gEq,z,rowAt] at ww
          cases r with
          | nil => exact (rne rfl).elim
          | cons a as =>
            change (assoc c.rows).map headVal=[endpoint c.rows 1 1]
            rw [gEq]
            rfl
      unfold signature
      change scan l 1 none ((assoc g).map headVal)=_
      rw [H]
      simp [scan,lt]
    have eqI := root_index k
    have result : (unit g 1).value=e := by
      rw [unit_virtual no,fallback,sig]
      change 1+upsilon ((upsilonSeg e).1+((upsilonSeg e).2:O))=e
      rw [← ke,eqI,← max_root,max_eq_left]
      exact ke ▸ (one_lt_of_eps eE).le
    exact unitLT.ne result
  have el : upsilon l<e := by
    refine eg.lt_of_ne ?_
    intro eq
    have L := (upsilonSeg_spec (firstVal g)).1
    rcases L with zero | lim
    · exact (epsP₁₉ eE).2 (by rw [← eq,show l=0 from zero,upsilon_zero])
    · exact G.2.1 1 1 le_rfl gl le_rfl wide ⟨l,lim,eq.symm⟩
  have hi : v≤upsilon (l+1) := head ▸ G.1.2.1.2.1
  have elo : upsilon (l+1)≤e := ke ▸ upsilon_strictMono.monotone
    (Order.add_one_le_iff.2 (upsilon_strictMono.lt_iff_lt.1 (el.trans_eq ke.symm)))
  have nz : g≠[[0]] := by
    intro eq
    change 1<(rowAt g 1).length at wide
    simp [eq,rowAt] at wide
  have vn : v≠0 := by
    change nth g 1 1≠0
    rw [nth_current le_rfl gl le_rfl wide.le]
    exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup le_rfl gl)) _ (List.getElem_mem _)
  have ev : e≤v := tEnd_le vn
  exact hi.antisymm (elo.trans ev)

theorem stopped_wide_root_row (c : IndexChain) (G : GuardedRegular c)
    (W : 1 < (rowAt c.rows c.rows.length).length) (S : ec c=none)
    (N : lastEnd c.rows c.rows.length≠1) :
    c.rows=[segPrefix (initialSegment c.rows).1 (rowAt c.rows 1).length] ∧
      value fixedOps c.rows=lastEnd c.rows c.rows.length := by
  obtain ⟨one,ar,ax,xr,_,_,raw⟩ := (wide_stopped_geometry c G W S).resolve_left (fun h => N h.1)
  let g := c.rows
  let w := (rowAt g 1).length
  let l := (initialSegment g).1
  let x := lastEnd g 1
  have gl : 1≤g.length := by change 1≤c.rows.length; omega
  rw [one] at W ar ax xr raw
  change nth g 1 w=x at raw
  change x∈range upsilon at xr
  change 1<w at W
  have R := row_lookup (g := g) le_rfl gl
  have nz : g≠[[0]] := by intro h; simp [w,h,rowAt] at W
  have jh : w-1 < w := by omega
  have jl : 1 ≤ w-1 := by omega
  change (baseAt g 1 w).value∈range upsilon at ar
  change (baseAt g 1 w).value<x at ax
  rw [base_previous_column _ _ _ W] at ar ax
  have xp : IsAddPrincipal x := by
    obtain ⟨v,vx⟩ := xr
    have vz : v≠0 := by
      intro z
      have zX : x=0 := by rw [← vx,z,upsilon_zero]
      exact (not_lt_bot (zX ▸ ax))
    exact vx ▸ epsP₁₉ (upsilon_eps _ vz)
  have root (k : ℕ) (kl : 1≤k) (kh : k<w) : endpoint g 1 k∈range upsilon :=
    nonfinal_root_forces_root_head c G nz le_rfl gl kl (by omega : k≤w-1) jh ar
  have head := one_row_root_head c G one W (root 1 le_rfl W)
  have nthRoot (k : ℕ) (kl : 1≤k) (kh : k≤w) :
      nth g 1 k = upsilon (l+(k:O)) := by
    induction k,kl using Nat.le_induction with
    | base => simpa using head
    | succ k kl ind =>
      have k1 : k<w := by omega
      have Kn := ind k1.le
      have en : endpoint g 1 k=upsilon (l+(k:O)) := by
        have I : l+(k:O)≠0 := by
          have v : (1:O) ≤ (k:O) := by exact_mod_cast kl
          exact (zero_lt_one.trans_le (v.trans le_add_self)).ne'
        have E := epsP₁₉ (upsilon_eps _ I)
        simp only [endpoint,Kn,tEnd_of_principal E.1 E.2]
      have bnd : nth g 1 (k+1)≤upsilon (l+(k:O)+1) := by
        have E := (edge_current G.1.1 le_rfl gl kl k1).2
        rw [en] at E
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
        rw [Nat.cast_succ,← add_assoc,segmentMu_endpoint] at E
        simpa only [Nat.cast_succ,← add_assoc] using E
      have nextRoot : endpoint g 1 (k+1)∈range upsilon := by
        by_cases Z : k+1=w
        · rw [endpoint,Z,raw]
          rw [tEnd_of_principal xp.1 xp.2]
          exact xr
        · exact root _ (by omega) (by omega)
      have gt : endpoint g 1 k < endpoint g 1 (k+1) := by
        by_cases Z : k+1=w
        · have K : k=w-1 := by omega
          rw [show endpoint g 1 (k+1)=x by rw [endpoint,Z,raw,tEnd_of_principal xp.1 xp.2],K]
          exact ax
        · exact nonfinal_strict G.1 le_rfl gl kl (by omega) (show k+1<w by omega)
      obtain ⟨v,vx⟩ := nextRoot
      have hlo : upsilon (l+(k:O)+1)≤endpoint g 1 (k+1) := vx ▸ upsilon_strictMono.monotone
        (Order.add_one_le_iff.2 (upsilon_strictMono.lt_iff_lt.1 (en.symm.trans_lt (gt.trans_eq vx.symm))))
      have n : nth g 1 (k+1)≠0 := by
        rw [nth_current le_rfl gl (by omega) kh]
        exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
      exact (bnd.antisymm (hlo.trans (tEnd_le n))).trans (by rw [Nat.cast_succ,add_assoc])
  have eq : rowAt g 1=segPrefix l w := by
    apply List.ext_get
    · exact (Wilken2021W48IndexSegmentation.segPrefix_length l w).symm
    · intro k A B
      change (rowAt g 1)[k]'A=(segPrefix l w)[k]'B
      rw [segprefix_get l w A]
      have eq := nthRoot (k+1) (by omega) (by change k<w at A; omega)
      rw [nth_current le_rfl gl (by omega) (by change k<w at A; omega)] at eq
      simpa only [Nat.add_sub_cancel,Nat.cast_succ,← add_assoc] using eq
  have shp : g=[segPrefix l w] := by
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.1 one
    change g=[r] at hr
    rw [hr] at eq ⊢
    exact congrArg (fun t => [t]) eq
  refine ⟨shp,?_⟩
  have E := nthRoot w (by omega) le_rfl
  have X : x=upsilon (l+(w:O)) := raw.symm.trans E
  obtain ⟨n,nw⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
  have y : x=upsilon (l+(n:O)+1) := by rw [X,nw,Nat.cast_succ,add_assoc]
  have L : l=0 ∨ IsSuccLimit l := (upsilonSeg_spec (firstVal g)).1
  have U := (thm_3_36_root L n).1
  have TS : IsExtTS (segPrefix l w) := by
    rw [nw,← U]
    exact tsExt_mem_ExtTS (epsP₁₉ (upsilon_succ_eps _))
  have CT : ∀ z∈segPrefix l w,z<ω₁ := fun z H => G.2.2 _ (by change segPrefix l w∈g; rw [shp]; simp) _ H
  have ne : segPrefix l w≠[] := by
    intro h
    have E := Wilken2021W48IndexSegmentation.segPrefix_length l w
    rw [h] at E
    simp at E
    omega
  rw [one]
  change value fixedOps g=x
  rw [shp]
  obtain ⟨b,T⟩ := TS
  refine (principal_row_value T CT ne).trans ?_
  change Wilken2021W25Evaluator.evalO (segPrefix l w)=x
  rw [nw,← U,Wilken2021W25Evaluator.repaired_thm336.2.2.1 _ (epsP₁₉ (upsilon_succ_eps _)),y]


private theorem tracking_zero (r : List O) : trackingPair r 0=(0,0) := by
  by_cases ne : r=[]
  · rw [ne,trackingPair,if_pos rfl,dif_pos (show (0:O)<ω₁ from (natCast_lt_omega0 0).trans omega0_lt_omega_one)]
    exact global_nat 0 _
  · rw [trackingPair,if_neg ne]
    split
    · exact scope_nat _ 0
    · rfl

theorem terminal_one_exact (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (W : 1 < (rowAt c.rows c.rows.length).length) (S : ec c=none)
    (X : lastEnd c.rows c.rows.length=1) :
    let i := c.rows.length
    let j := (rowAt c.rows i).length-1
    initialContribution c.rows=some 0 ∧ fixedDepth c.rows=some (eval (rs c.rows i j)) ∧
      0<eval (rs c.rows i j) := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  let j := w-1
  let a := (maxBase g i).value
  let r := rs g i j
  change 1<w at W
  change lastEnd g i=1 at X
  change initialContribution g=some 0 ∧ fixedDepth g=some (eval r) ∧ 0<eval r
  have N : (1:O)∉range upsilon := by
    rintro ⟨k,h⟩
    have nz : k≠0 := by
      intro eq
      rw [eq,upsilon_zero] at h
      exact zero_ne_one h
    exact (one_lt_of_eps (upsilon_eps _ nz)).ne' h
  obtain ⟨_,U⟩ := (wide_stopped_geometry c G W S).resolve_right
    (fun h => N (X ▸ h.2.2.2.1))
  change lastEnd g i<segmentMu a at U
  rw [X] at U
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have ih : i ≤ g.length := le_rfl
  have jl : 1≤j := by dsimp [j]; omega
  have jh : j<w := by dsimp [j]; omega
  have b : a=endpoint g i j := by
    change (baseAt g i w).value=_
    rw [base_previous_column _ _ _ W]
  have E : IsEps a := b ▸ (edge_current G.1.1 il ih jl jh).1
  have md : ¬IsLimitUpsilonRoot a := b ▸ G.2.1 i j il ih jl jh
  have ltI : (1:O) < infOp a := (one_lt_of_eps E).trans (lt_infOp (.inr E))
  have ch : chiExt (baseΩ a) 1=0 := by
    rw [chiExt_of_ne ltI.ne]
    exact chi_of_lt (by simpa [baseΩ_zero] using one_lt_of_eps E)
  have rho : rhoExt (baseΩ a) 1=0 := by
    rw [rhoExt_of_ne ltI.ne,rhoOp]
    have lg : logend (1:O)=0 := by
      rw [logend,if_neg one_ne_zero]
      change log ω (tEnd 1)=0
      rw [tEnd_one,log_one_right]
    have lp : limPart 0=0 := by unfold limPart; simp
    simp [lg,lp]
  have nz : g≠[[0]] := by
    intro eq
    have ww := W
    change 1<(rowAt g g.length).length at ww
    simp [eq,rowAt] at ww
  have tv := nonfinal_tail_is_eval c G T nz il ih jl jh
  refine ⟨?_,?_,(Wilken2021W25Evaluator.evalO_isAddPrincipal r).2.bot_lt⟩
  · unfold initialContribution
    change (if w≤1 then _ else if lastEnd g i<segmentMu a then _ else _) = _
    rw [if_neg W.not_ge,X,if_pos U,rho,tracking_zero]
    simp [Pair.total]
  · unfold fixedDepth chainDepth
    change (if w≤1 then _ else _) = _
    rw [if_neg W.not_ge,guardedMu,if_pos ⟨E,md⟩]
    dsimp only
    change (if lastEnd g i<segmentMu a then _ else _) = _
    rw [X,if_pos U,nuDepth,rho,tracking_zero,ch,tv]
    change some ((trackingPair r 0).1 + 0 + ((1-0:ℕ):O)*eval r) = some (eval r)
    rw [tracking_zero]
    simp

theorem no_critical_stopped_380_7b (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (outside : value fixedOps c.rows∉range upsilon) (S : stopZero c.rows=none) :
    initialContribution c.rows=some 0 ∧
      (fixedDepth c.rows=some 0 ∨
        (lastEnd c.rows c.rows.length=1 ∧
          ∃ d : O, fixedDepth c.rows=some d ∧ 0<d)) := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have R := row_lookup (g := g) il (show i≤g.length from le_rfl)
  have pos : 1≤w := List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? R))
  by_cases W : 1<w
  · have N0 : c.rows≠[[0]] := by
      intro eq
      change 1<(rowAt c.rows c.rows.length).length at W
      simp [eq,rowAt] at W
    have SE : ec c=none := by rwa [stopZero_agrees N0,nextRows_eq_ec] at S
    have X : lastEnd g i=1 := by
      by_contra N
      obtain ⟨_,v⟩ := stopped_wide_root_row c G W SE N
      apply outside
      rw [v]
      exact ((wide_stopped_geometry c G W SE).resolve_left (fun h => N h.1)).2.2.2.1
    obtain ⟨A,B,P⟩ := terminal_one_exact c G T W SE X
    exact ⟨A,.inr ⟨X,_,B,P⟩⟩
  · have singleton : w=1 := by omega
    have D := terminal_singleton_depth c G singleton S
    refine ⟨?_,.inl D⟩
    unfold initialContribution
    change (if w≤1 then _ else _) = _
    rw [if_pos singleton.le,D]


open LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair (no_critical_runs_agree)

theorem corrected_no_critical_380_7b (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (outside : value fixedOps c.rows∉range upsilon) (no : ∀ p, ¬CriticalAt c.rows p) :
    let out := maximalTracking c G T
    (∃ inc : O, initialContribution c.rows=some inc ∧
      value fixedOps out.2.rows=value fixedOps c.rows+inc) ∧
    (fixedDepth out.2.rows=some 0 ∨
      (out.1=0 ∧ 1<(rowAt c.rows c.rows.length).length ∧ lastEnd c.rows c.rows.length=1 ∧
        let r := rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)
        fixedDepth out.2.rows=some (eval r) ∧ 0<eval r)) := by
  let out := maximalTracking c G T
  change (∃ inc : O, initialContribution c.rows=some inc ∧
      value fixedOps out.2.rows=value fixedOps c.rows+inc) ∧ _
  by_cases pos : 0 < out.1
  · obtain ⟨D,V⟩ := no_critical_nontrivial_380_7b c G T no pos
    exact ⟨V,.inl D⟩
  · have z : out.1=0 := by omega
    have M : maxplus c G=(out.1,out.2.rows) := no_critical_runs_agree c G T no
    have A := (maxplus_spec c G).1
    rw [M,z] at A
    have E : out.2.rows=c.rows := (Option.some.inj A).symm
    have S := (maxplus_spec c G).2
    rw [M] at S
    change stopZero out.2.rows=none at S
    rw [E] at S
    rw [E]
    obtain ⟨C,D⟩ := no_critical_stopped_380_7b c G T outside S
    refine ⟨⟨0,C,(add_zero _).symm⟩,?_⟩
    rcases D with D | ⟨X,d,D,P⟩
    · exact .inl D
    · have ne : c.rows≠[[0]] := by
        intro eq
        have F := terminal_singleton_depth c G (by simp [eq,rowAt]) S
        exact P.ne' (Option.some.inj (D.symm.trans F))
      have stop : ec c=none := by rwa [stopZero_agrees ne,nextRows_eq_ec] at S
      have W : 1 < (rowAt c.rows c.rows.length).length := by
        by_contra n
        have R := row_lookup (g := c.rows) (List.length_pos_iff.2 c.nonempty) (le_rfl)
        have p := List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? R))
        have F := terminal_singleton_depth c G (by omega) S
        exact P.ne' (Option.some.inj (D.symm.trans F))
      obtain ⟨_,V,Q⟩ := terminal_one_exact c G T W stop X
      exact .inr ⟨z,W,X,V,Q⟩

#print axioms corrected_no_critical_380_7b

#print axioms terminal_one_exact
#print axioms no_critical_stopped_380_7b
#print axioms wide_stopped_geometry
#print axioms nonfinal_root_forces_root_head
#print axioms one_row_root_head
#print axioms stopped_wide_root_row
end
end LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
