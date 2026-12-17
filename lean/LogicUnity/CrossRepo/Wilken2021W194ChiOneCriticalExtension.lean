import LogicUnity.CrossRepo.Wilken2021W193ChiZeroSeparator
namespace LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)
noncomputable section

theorem submaximal_chi_one_critical_last (c : IndexChain) (G : GuardedRegular c)
    (p : Grid) (pre : List O) (u v : O) (shape : c.rows=p++[pre++[u,v]])
    (Sub : tEnd v < segmentMu (tEnd u)) (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=1) :
    CriticalAt c.rows (p.length,pre.length) := by
  let i := p.length+1
  let j := pre.length+1
  let g := c.rows
  have len : g.length=i := by simp [g,shape,i]
  have il : 1 ≤ i := by simp [i]
  have jl : 1 ≤ j := by simp [j]
  have ww : (rowAt g i).length=j+1 := by simp [g,shape,i,j,rowAt,Nat.add_assoc]
  have jh : j < (rowAt g i).length := by rw [ww]; omega
  have ih : i ≤ g.length := len.ge
  have U : nth g i j=u := by simp [g,shape,i,j,nth,entryAt]
  have V : nth g i (j+1)=v := by simp [g,shape,i,j,nth,entryAt]
  obtain ⟨ae,mu⟩ := edge_current G.1.1 il ih jl jh
  have A : endpoint g i j=tEnd u := congrArg tEnd U
  have B : endpoint g i (j+1)=tEnd v := congrArg tEnd V
  have md := G.2.1 i j il ih jl jh
  rw [A] at ae mu md
  rw [V] at mu
  have lt : v < segmentMu (tEnd u) := mu.lt_of_ne (fun eq => by
    have P := segment_mu_principal ae md
    rw [eq,tEnd_of_principal P.1 P.2] at Sub
    exact (lt_irrefl _) Sub)
  have one : entryAt g p.length pre.length=some u := by simp [g,shape,entryAt]
  have two : entryAt g p.length (pre.length+1)=some v := by simp [g,shape,entryAt]
  refine ⟨⟨⟨u,v,one,two,lt⟩,?_⟩,?_,?_⟩
  · intro q h
    obtain ⟨u',v',X,Y,_⟩ := h
    obtain ⟨r,R,J⟩ := dom_iff_row.1 (show (q.1,q.2+1)∈dom g from by
      change (entryAt _ _ _).isSome=true; rw [Y]; rfl)
    have L := (List.getElem?_eq_some_iff.1 R).choose
    have H : q.1 ≤ p.length := by rw [len] at L; dsimp [i] at L; omega
    rcases H.lt_or_eq with h | h
    · exact Prod.Lex.toLex_le_toLex.2 (.inl h)
    · have rr : r=pre++[u,v] := by
        have R' : g[p.length]?=some (pre++[u,v]) := by simp [g,shape]
        exact Option.some.inj (R.symm.trans (h.symm ▸ R'))
      have col : q.2≤pre.length := by rw [rr] at J; simp at J; omega
      exact Prod.Lex.toLex_le_toLex.2 (.inr ⟨h,col⟩)
  · change chiExt (baseΩ (endpoint g i j)) (endpoint g i (j+1))=1
    rwa [A,B]
  · refine ⟨0,?_⟩
    rw [run]
    change some (indexPrefix g p.length (pre.length+1))=some g
    congr 1
    rw [show g=p++[pre++[u,v]] from shape,last_prefix]
    rw [show pre.length+1+1=(pre++[u,v] : List O).length by simp [Nat.add_assoc],List.take_length]
 

theorem critical_at_last_and_rejected_maxplus (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {p : Pos} (P : CriticalAt c.rows p) :
    let out := maximalTracking c G T
    CriticalAt out.2.rows p ∧
      ∃ d : IndexChain, maxplus c G=(out.1+1,d.rows) ∧ Rejection d.rows p ∧ ¬ Tracking d := by
  let out := maximalTracking c G T
  have L : LastTracking c out := maximalTracking_spec c G T
  have Q := (critical_invariant_corrected_run c G L.1 p).2 P
  refine ⟨Q,?_⟩
  obtain ⟨o,E,Go⟩ := corrected_run_regular c G L.1
  have eq : o=out.2 := by
    have aux {a b : IndexChain} (R : a.rows=b.rows) : a=b := by cases a; cases b; cases R; rfl
    exact aux E
  rw [eq] at Go
  have M := corrected_last_has_no_tracking_child L
  obtain ⟨_,y,b,yn,Ec,Sh,Stops,Nt,Addr,Tail,Mult⟩ := last_tracking_exact_child out.2 Go L.2.1 M Q
  have nz : out.2.rows≠[[0]] := by
    intro Z
    obtain ⟨u,v,U,V,_⟩ := Q.1.1
    obtain ⟨r,R,j⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom out.2.rows from by
      change (entryAt _ _ _).isSome=true; rw [V]; rfl)
    have H := (List.getElem?_eq_some_iff.1 R).choose
    rw [Z] at H R
    have i : p.1=0 := by simp at H; omega
    rw [i] at R
    have E : r=[0] := by simpa using R.symm
    rw [E] at j
    simp at j
  rcases maximal_extension_difference c G T with eq | ⟨d,q,y',R,D,Shape,Rej,notG⟩
  · have bad := (maxplus_spec c G).2
    rw [eq,stopZero_agrees nz,nextRows_eq_ec,Ec] at bad
    cases bad
  · have notT : ¬ Tracking d := fun td => notG ((tracking_iff d).1 td).2.2
    change ec out.2=some d.rows at D
    have H : Rejection d.rows p := by
      cases E : indexOf out.2 with
      | none => simp [ec,E] at D
      | some h =>
        have eqD : d.rows=append out.2.rows h := by simpa [ec,E] using D.symm
        exact Wilken2021W145CriticalAddressPersistence.first_loss_same_critical out.2 d Go nz L.2.1 h E eqD notT Q
    exact ⟨d,R,H,notT⟩

theorem chi_one_full_380_4b (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows)
    (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=1) :
    let out := maximalTracking c G T
    CriticalAt out.2.rows (p.length,pre.length) ∧
      (∃ e : IndexChain, maxplus c G=(out.1+1,e.rows) ∧ Rejection e.rows (p.length,pre.length) ∧ ¬ Tracking e) ∧
      ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
        value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  obtain ⟨A,B⟩ := critical_at_last_and_rejected_maxplus c G T (submaximal_chi_one_critical_last c G p pre u v shape Sub χ)
  exact ⟨A,B,submaximal_nu_chi_one_conserves c d G T nz p pre u v y shape Sub N D χ⟩

#print axioms submaximal_chi_one_critical_last
#print axioms critical_at_last_and_rejected_maxplus
#print axioms chi_one_full_380_4b
end
end LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
