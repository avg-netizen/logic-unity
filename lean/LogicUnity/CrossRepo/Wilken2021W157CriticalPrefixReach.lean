import LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
namespace LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
noncomputable section

theorem prefix_row {g : Grid} {i j k : ℕ} {r w : List O}
    (R : g[i]?=some r) (W : (indexPrefix g i j)[k]?=some w) :
    ∃ v n, g[k]?=some v ∧ w=v.take n := by
  have I := (List.getElem?_eq_some_iff.1 R).choose
  unfold indexPrefix at W
  rw [R,Option.getD_some] at W
  have K : (g.take i).length=i := by simp [min_eq_left I.le]
  by_cases lo : k < i
  · rw [List.getElem?_append_left (by rwa [K]),List.getElem?_take,if_pos lo] at W
    exact ⟨w,w.length,W,(List.take_length).symm⟩
  · have ki : k=i := by
      have l := (List.getElem?_eq_some_iff.1 W).choose
      simp only [List.length_append,List.length_singleton,K] at l
      omega
    subst k
    rw [List.getElem?_append_right (by simp [K]),K,Nat.sub_self] at W
    exact ⟨r,j+1,R,(Option.some.inj W).symm⟩

theorem prefix_entry {g : Grid} {i j k l : ℕ} {r : List O} {v : O}
    (R : g[i]?=some r) (E : entryAt (indexPrefix g i j) k l=some v) :
    entryAt g k l=some v := by
  unfold entryAt at E ⊢
  cases W : (indexPrefix g i j)[k]? with
  | none => simp [W] at E
  | some w =>
    obtain ⟨s,n,S,rfl⟩ := prefix_row R W
    rw [W,Option.bind_some,List.getElem?_take] at E
    split at E
    · simpa [S] using E
    · simp at E

theorem prefix_last {g : Grid} {i j : ℕ} {r : List O}
    (R : g[i]?=some r) (_ : j<r.length) :
    (indexPrefix g i j).length=i+1 ∧ rowAt (indexPrefix g i j) (i+1)=r.take (j+1) ∧
    indexPrefix (indexPrefix g i j) i j=indexPrefix g i j := by
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have K : (g.take i).length=i := by simp [min_eq_left I.le]
  have A : indexPrefix g i j=g.take i++[r.take (j+1)] := by simp [indexPrefix,R]
  refine ⟨by simp [A,K],?_,?_⟩
  · rw [A,rowAt,Nat.add_sub_cancel,List.getElem?_append_right (by omega),K,Nat.sub_self]
    rfl
  · rw [A]
    conv_lhs => arg 2; rw [← K]
    rw [last_prefix,List.take_take,min_self]

theorem prefix_at_critical (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {a : Pos} (P : CriticalAt c.rows a) :
    ∃ c₀ : IndexChain, c₀.rows=indexPrefix c.rows a.1 (a.2+1) ∧
      GuardedRegular c₀ ∧ Tracking c₀ ∧ c₀.rows ≠ [[0]] ∧ CriticalAt c₀.rows a ∧
      a.1+1=c₀.rows.length ∧ a.2+2=(rowAt c₀.rows c₀.rows.length).length ∧
      endpoint c₀.rows (a.1+1) (a.2+1)=endpoint c.rows (a.1+1) (a.2+1) := by
  obtain ⟨u,v,U,V,sub⟩ := P.1.1
  obtain ⟨r,R,J⟩ := dom_iff_row.1 (show (a.1,a.2+1)∈dom c.rows from by
    change (entryAt _ _ _).isSome=true; rw [V]; rfl)
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have shr : indexPrefix c.rows a.1 (a.2+1)=c.rows.take a.1++[r.take (a.2+2)] := by
    simp [indexPrefix,R]
  have rl : (r.take (a.2+2)).length=a.2+2 := by simp [min_eq_left (by omega : a.2+2≤r.length)]
  let c₀ : IndexChain := ⟨indexPrefix c.rows a.1 (a.2+1),by simp [shr],by
    intro w wm
    rw [shr,List.mem_append] at wm
    rcases wm with wm | wm
    · exact c.nonemptyRow w ((List.take_sublist _ _).subset wm)
    · rw [List.mem_singleton] at wm
      intro h
      rw [← wm,h] at rl
      simp at rl⟩
  have A : c₀.rows.length=a.1+1 := (prefix_last R J).1
  have B : rowAt c₀.rows (a.1+1)=r.take (a.2+2) := (prefix_last R J).2.1
  have Tc : Tracking c₀ := by
    by_cases h : c₀.rows=c.rows
    · have e : c₀=c := by
        obtain ⟨a,ha,qa⟩ := c₀
        obtain ⟨b,hb,qb⟩ := c
        change a=b at h
        subst b
        rfl
      exact e.symm ▸ T
    · exact tracking_prefix T ⟨(a.1,a.2+1),dom_iff_row.2 ⟨r,R,J⟩,rfl,h⟩
  have md : MuDefinedOnRows c₀.rows := by
    intro k l kl kh ll lh
    let w := rowAt c₀.rows k
    have W : c₀.rows[k-1]?=some w := by
      let z := c₀.rows[k-1]'(by omega)
      change c₀.rows[k-1]?=some ((c₀.rows[k-1]?).getD [])
      simp [List.getElem?_eq_getElem (by omega : k-1<c₀.rows.length)]
    obtain ⟨s,n,S,Q⟩ := prefix_row R W
    change l < w.length at lh
    have ln : l < s.length := lh.trans_le (Q ▸ (List.length_take_le' n s))
    have Lh : l < (rowAt c.rows k).length := by unfold rowAt; rw [S]; exact ln
    have ki : k ≤ c.rows.length := by have e := (List.getElem?_eq_some_iff.1 S).choose; omega
    have E : endpoint c₀.rows k l=endpoint c.rows k l := by
      unfold endpoint nth entryAt
      rw [W,S,Option.bind_some,Option.bind_some,Q,List.getElem?_take,if_pos]
      rw [Q,List.length_take] at lh
      omega
    rw [E]
    exact G.2.1 k l kl ki ll Lh
  have all : ∀ w∈c₀.rows, ∀ z∈w,z<ω₁ := by
    intro w wm z zm
    obtain ⟨k,W⟩ := List.mem_iff_getElem?.1 wm
    obtain ⟨s,n,S,rfl⟩ := prefix_row R W
    exact G.2.2 s (List.mem_of_getElem? S) z ((List.take_sublist _ _).subset zm)
  have R₀ : c₀.rows[a.1]?=some (r.take (a.2+2)) := by
    change (indexPrefix c.rows a.1 (a.2+1))[a.1]?=_
    rw [shr,List.getElem?_append_right (by simp),List.length_take,min_eq_left I.le,Nat.sub_self]
    rfl
  have U₀ : entryAt c₀.rows a.1 a.2=some u := by
    unfold entryAt at U ⊢
    rw [R,Option.bind_some] at U
    rw [R₀,Option.bind_some,List.getElem?_take,if_pos (by omega)]
    exact U
  have V₀ : entryAt c₀.rows a.1 (a.2+1)=some v := by
    unfold entryAt at V ⊢
    rw [R,Option.bind_some] at V
    rw [R₀,Option.bind_some,List.getElem?_take,if_pos (by omega)]
    exact V
  have nz : c₀.rows ≠ [[0]] := by
    intro h
    have hR := A
    rw [h] at hR B
    simp at hR
    rw [hR] at B
    simp [rowAt] at B
    have C := congrArg List.length B
    rw [rl] at C
    simp at C
  have ends : endpoint c₀.rows (a.1+1) (a.2+1)=endpoint c.rows (a.1+1) (a.2+1) := by
    simp [endpoint,nth,U,U₀]
  have ends' : endpoint c₀.rows (a.1+1) (a.2+2)=endpoint c.rows (a.1+1) (a.2+2) := by
    simp [endpoint,nth,show a.2+2-1=a.2+1 by omega,V,V₀]
  have Pc : CriticalAt c₀.rows a := by
    refine ⟨⟨⟨u,v,U₀,V₀,sub⟩,?_⟩,?_,⟨0,?_⟩⟩
    · intro q Q
      obtain ⟨x,y,X,Y,S⟩ := Q
      exact P.1.2 q ⟨x,y,prefix_entry R X,prefix_entry R Y,S⟩
    · rw [ends,ends']; exact P.2.1
    · simp only [run]
      exact congrArg some (prefix_last R J).2.2
  exact ⟨c₀,rfl,⟨(tracking_iff _).1 Tc |>.1,md,all⟩,Tc,nz,Pc,A.symm,by rw [A,B,rl],ends⟩

theorem critical_chain_frame_or_start (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {a : Pos} (P : CriticalAt c.rows a) :
    let mark : Event := (a,endpoint c.rows (a.1+1) (a.2+1))
    (∃ f : Frame, f.grid=c.rows ∧ CriticalFrame mark f) ∨
      (∃ f : Frame, nextRows c.rows=some f.grid ∧ CriticalFrame mark f ∧
        a.1+1=c.rows.length ∧ a.2+2=(rowAt c.rows c.rows.length).length) := by
  obtain ⟨c₀,R₀,G₀,_,nz,P₀,I,J,E⟩ := prefix_at_critical c G T P
  obtain ⟨f,S,F⟩ := initialize_last_critical c₀ G₀ nz P₀ I J
  rw [E] at F
  obtain ⟨n,R⟩ := P.2.2
  rw [← R₀] at R
  cases n with
  | zero =>
    have C : c₀.rows=c.rows := Option.some.inj R
    rw [C] at S I J
    exact .inr ⟨f,S,F,I,J⟩
  | succ n =>
    have D : run n f.grid=some c.rows := by simpa [run,S] using R
    exact .inl (every_run_frame F D)

theorem critical_chain_terminal_exact (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {a : Pos} (P : CriticalAt c.rows a) :
    ∃ n g, run n c.rows=some g ∧ nextRows g=none ∧
      ExactTerminal (a,endpoint c.rows (a.1+1) (a.2+1)) g := by
  rcases critical_chain_frame_or_start c G T P with ⟨f,E,H⟩ | ⟨f,S,H,_,_⟩
  · obtain ⟨n,g,R,D,U⟩ := critical_frame_terminates_exact H
    exact ⟨n,g,by simpa [E] using R,D,U⟩
  · obtain ⟨n,g,R,D,U⟩ := critical_frame_terminates_exact H
    exact ⟨n+1,g,by simpa [run,S] using R,D,U⟩

#print axioms prefix_at_critical
#print axioms critical_chain_frame_or_start
#print axioms critical_chain_terminal_exact
end
end LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
