import LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
namespace LogicUnity.CrossRepo.Wilken2021W204CriticalRunValue
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking nextRows nextRows_eq_ec)
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (run run_length CriticalAt GreatestBelowMu BelowMu)
noncomputable section
private theorem flatten_positive (c : IndexChain) : 0 < c.rows.flatten.length := by
  obtain ⟨r,t,E⟩ := List.exists_cons_of_ne_nil c.nonempty
  have N := List.length_pos_iff.2 (c.nonemptyRow r (by simp [E]))
  simp [E,List.flatten_cons]
  omega

theorem ordinary_run_corrected (c : IndexChain) (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {n : ℕ} {r : Grid} (E : run n c.rows=some r) :
    correctedRun n c.rows=some r := by
  induction n generalizing c with
  | zero => exact E
  | succ n ih =>
    cases P : nextRows c.rows with
    | none => simp [run,P] at E
    | some r₁ =>
      have F := (stopZero_agrees nz).trans P
      obtain ⟨d,Dr,Gd⟩ := corrected_step c G F
      have L : run n d.rows=some r := by rwa [run,P,Option.bind_some,← Dr] at E
      have size := run_length (n:=1) (r:=c.rows) (s:=r₁) (by simp [run,P])
      have N : d.rows≠[[0]] := by
        intro e
        have fd : r₁.flatten.length=1 := by rw [← Dr,e]; rfl
        have T := flatten_positive c
        omega
      rw [correctedRun,F,Option.bind_some,← Dr]
      exact ih d Gd N L

theorem greatest_submaximal_last_address (c : IndexChain) (G : GuardedRegular c)
    (p : Grid) (pre : List O) (u v : O) (shape : c.rows=p++[pre++[u,v]])
    (Sub : tEnd v < segmentMu (tEnd u)) :
    GreatestBelowMu c.rows (p.length,pre.length) := by
  let i := p.length+1
  let j := pre.length+1
  let g := c.rows
  have len : g.length=i := by simp [g,shape,i]
  have il : 1 ≤ i := by simp [i]
  have jl : 1 ≤ j := by simp [j]
  have ww : (rowAt g i).length=j+1 := by simp [g,shape,i,j,rowAt,Nat.add_assoc]
  have jh : j < (rowAt g i).length := by rw [ww]; omega
  have U : nth g i j=u := by simp [g,shape,i,j,nth,entryAt]
  have V : nth g i (j+1)=v := by simp [g,shape,i,j,nth,entryAt]
  obtain ⟨ae,mu⟩ := edge_current G.1.1 il len.ge jl jh
  have A : endpoint g i j=tEnd u := congrArg tEnd U
  have md := G.2.1 i j il len.ge jl jh
  rw [A] at ae mu md
  rw [V] at mu
  have lt : v < segmentMu (tEnd u) := mu.lt_of_ne (fun eq => by
    have P := segment_mu_principal ae md
    rw [eq,tEnd_of_principal P.1 P.2] at Sub
    exact (lt_irrefl _) Sub)
  have one : entryAt g p.length pre.length=some u := by simp [g,shape,entryAt]
  have two : entryAt g p.length (pre.length+1)=some v := by simp [g,shape,entryAt]
  refine ⟨⟨u,v,one,two,lt⟩,?_⟩
  intro q h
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

theorem critical_has_no_step_gap (c : IndexChain) (G : GuardedRegular c)
    {p : Pos} (P : CriticalAt c.rows p) : stepGap c.rows=0 := by
  rcases last_row_shapes c with ⟨q,u,E⟩|⟨q,pre,u,v,E⟩
  · exact step_gap_zero_of_complete (.inl (by simp [E,rowAt]))
  · let i := q.length+1
    let j := pre.length+1
    have len : c.rows.length=i := by simp [i,E]
    have W : (rowAt c.rows i).length=j+1 := by simp [i,j,E,rowAt,Nat.add_assoc]
    have mb : (maxBase c.rows i).value=tEnd u := by
      change (baseAt c.rows i (rowAt c.rows i).length).value=_
      have w : 1 < (rowAt c.rows i).length := by rw [W]; simp [j]
      rw [base_previous_column _ _ _ w,W,Nat.add_sub_cancel]
      simp [E,i,j,endpoint,nth,entryAt]
    have last : lastEnd c.rows i=tEnd v := by simp [E,i,lastEnd,rowAt]
    unfold stepGap
    rw [len]
    dsimp only
    rw [mb,last]
    by_cases Sub : tEnd v < segmentMu (tEnd u)
    · have GQ := greatest_submaximal_last_address c G q pre u v E Sub
      have A : p=(q.length,pre.length) := toLex.injective (le_antisymm
        (GQ.2 _ P.1.1) (P.1.2 _ GQ.1))
      rw [A] at P
      have χ : chiExt (baseΩ (tEnd u)) (tEnd v)=1 := by
        simpa [E,endpoint,nth,entryAt] using P.2.1
      rw [W,if_neg (by dsimp [j]; omega : ¬j+1≤1),if_pos Sub,χ]
      simp
    · rw [if_neg Sub]
      split <;> rfl

theorem critical_run_value_380_7c (c : IndexChain) (G : GuardedRegular c) (T : Tracking c) {a : Pos}
    (P : CriticalAt c.rows a) :
    let out := maximalTracking c G T
    let criticalPrefix := indexPrefix c.rows a.1 (a.2+1)
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth out.2.rows=some dd ∧
      value fixedOps out.2.rows+dd=value fixedOps c.rows+dc ∧
      value fixedOps c.rows+dc=value fixedOps (setLast criticalPrefix (nth c.rows (a.1+1) (a.2+2)+1)) := by
  obtain ⟨b,B,Gb,Tb,nz,Pb,I,J,_⟩ := prefix_at_critical c G T P
  obtain ⟨n,R⟩ := P.2.2
  rw [← B] at R
  obtain ⟨db,dc,Db,Dc,Eq⟩ := maximal_tracking_run_balance b c Gb T (ordinary_run_corrected b Gb nz R)
  have EQ : value fixedOps c.rows+dc=value fixedOps b.rows+db := by
    simpa [critical_has_no_step_gap b Gb Pb] using Eq
  obtain ⟨dc',dd,C,D,Z⟩ := maximal_tracking_total_when_no_gap c G T (critical_has_no_step_gap c G P)
  have dcEq : dc'=dc := Option.some.inj (C.symm.trans Dc)
  have Z' := Z.trans (congrArg (fun d : O => value fixedOps c.rows+d) dcEq)
  refine ⟨dc,dd,Dc,D,Z',?_⟩
  rcases last_row_shapes b with ⟨p,u,S⟩|⟨p,pre,u,v,S⟩
  · simp [S,rowAt] at J
  · have ib : a.1=p.length := by rw [S] at I; simp at I; omega
    have jb : a.2=pre.length := by rw [S] at J; simp [rowAt] at J; omega
    obtain ⟨u',v',U,V,lt⟩ := Pb.1.1
    rw [ib,jb,S] at U V
    simp [entryAt] at U V
    have vn : v≠0 := (good_regular b Gb.1 nz).pos (pre++[u,v]) (by simp [S]) v (by simp)
    rw [← U,← V] at lt
    have sub : tEnd v < segmentMu (tEnd u) := (tEnd_le vn).trans_lt lt
    obtain ⟨d0,F,H⟩ := grid_depth_successor b Gb Tb nz p pre u v S sub
    have Jd : d0=db := Option.some.inj (F.symm.trans Db)
    have raw : nth c.rows (a.1+1) (a.2+2)=v := by
      obtain ⟨u₀,v₀,U₀,V₀,_⟩ := P.1.1
      obtain ⟨r,R,_⟩ := dom_iff_row.1 (show (a.1,a.2+1)∈dom c.rows from by
        change (entryAt _ _ _).isSome=true; rw [V₀]; rfl)
      have Vb : entryAt b.rows a.1 (a.2+1)=some v := by rw [ib,jb,S]; simp [entryAt]
      have W := prefix_entry R (B ▸ Vb)
      have eq := Option.some.inj (V₀.symm.trans W)
      simp [nth,V₀,eq]
    rw [raw,← B,EQ]
    exact Jd ▸ H.symm

#print axioms ordinary_run_corrected
#print axioms critical_has_no_step_gap
#print axioms critical_run_value_380_7c
end
end LogicUnity.CrossRepo.Wilken2021W204CriticalRunValue
