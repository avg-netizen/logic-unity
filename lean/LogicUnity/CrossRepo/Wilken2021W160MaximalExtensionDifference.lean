import LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
namespace LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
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
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
noncomputable section

theorem prefix_length_le {g : Grid} {i j : ℕ} (J : (i,j)∈dom g) :
    (indexPrefix g i j).flatten.length ≤ g.flatten.length := by
  obtain ⟨r,R,L⟩ := dom_iff_row.1 J
  obtain ⟨hi,er⟩ := List.getElem?_eq_some_iff.1 R
  have E : g=(g.take i)++r::g.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop (i+1) g,List.take_succ_eq_append_getElem hi,er]
    simp
  have C : indexPrefix g i j=g.take i++[r.take (j+1)] := by simp [indexPrefix,R]
  rw [C]
  conv_rhs => rw [E]
  simp [List.flatten_append,List.length_take,min_eq_left (by omega : j+1≤r.length)]
  omega

theorem proper_prefix_length {g q : Grid} (GN : ∀ r∈g,r ≠ []) (Q : ProperPrefix q g) :
    q.flatten.length < g.flatten.length := by
  obtain ⟨⟨i,j⟩,J,rfl,ne⟩ := Q
  obtain ⟨r,R,L⟩ := dom_iff_row.1 J
  obtain ⟨hi,er⟩ := List.getElem?_eq_some_iff.1 R
  have E : g=(g.take i)++r::g.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop (i+1) g,List.take_succ_eq_append_getElem hi,er]
    simp
  have C : indexPrefix g i j=g.take i++[r.take (j+1)] := by simp [indexPrefix,R]
  rw [C]
  conv_rhs => rw [E]
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,
    List.length_take,min_eq_left (by omega : j+1≤r.length)]
  by_contra! A
  have eq : j+1=r.length := by omega
  have tail : (g.drop (i+1)).flatten.length=0 := by omega
  have tl : g.drop (i+1)=[] := by
    cases B : g.drop (i+1) with
    | nil => rfl
    | cons s rest =>
      have hm0 : s∈g.drop (i+1) := by rw [B]; simp
      have hm : s∈g := (List.drop_sublist _ _).subset hm0
      have z : s.length=0 := by rw [B,List.flatten_cons,List.length_append] at tail; omega
      exact (GN s hm (List.length_eq_zero_iff.1 z)).elim
  exact ne (by rw [C,eq,List.take_length]; exact (by simpa [tl] using E.symm))

theorem critical_backwards (c : IndexChain) (h : Next) (S : indexOf c=some h)
    (d : IndexChain) (E : d.rows=append c.rows h) {a : Pos} (P : CriticalAt d.rows a) :
    CriticalAt c.rows a := by
  have B := (below_exact c h S a).1 (E ▸ P.1.1)
  obtain ⟨u,v,U,V,sub⟩ := B
  have DU : (a.1,a.2)∈dom c.rows := by change (entryAt _ _ _).isSome=true; rw [U]; rfl
  have DV : (a.1,a.2+1)∈dom c.rows := by change (entryAt _ _ _).isSome=true; rw [V]; rfl
  have χ := P.2.1
  rw [E] at χ
  change chiExt (baseΩ (tEnd ((entryAt (append c.rows h) a.1 a.2).getD 0)))
    (tEnd ((entryAt (append c.rows h) a.1 (a.2+1)).getD 0))=1 at χ
  rw [(old_cell c h DU).1,(old_cell c h DV).1] at χ
  refine ⟨⟨⟨u,v,U,V,sub⟩,fun p Q => P.1.2 p (E.symm ▸ below_preserved c h p Q)⟩,χ,?_⟩
  obtain ⟨n,A⟩ := P.2.2
  rw [E,(old_cell c h DV).2,← E] at A
  let g := indexPrefix c.rows a.1 (a.2+1)
  obtain ⟨r,R,L⟩ := dom_iff_row.1 DV
  let start : IndexChain := ⟨g,by simp [g,indexPrefix],by
    intro w wm
    change w∈indexPrefix c.rows a.1 (a.2+1) at wm
    rw [indexPrefix,R,Option.getD_some,List.mem_append] at wm
    rcases wm with wm | wm
    · exact c.nonemptyRow w ((List.take_sublist _ _).subset wm)
    · rw [List.mem_singleton] at wm
      rw [wm]
      intro N
      have Y : (r.take (a.2+2)).length=a.2+2 := by simp [min_eq_left (by omega : a.2+2≤r.length)]
      rw [N] at Y
      simp at Y⟩
  have Q : ProperPrefix c.rows d.rows := E.symm ▸ parent_prefix c h
  rcases run_hits_prefix start d A c (.inr Q) with before | ⟨k,_,F⟩
  · exact ((prefix_length_le DV).not_gt (proper_prefix_length start.nonemptyRow before)).elim
  · exact ⟨k,F⟩

theorem maximal_extension_difference (c : IndexChain) (G : GuardedRegular c) (T : Tracking c) :
    let out := maximalTracking c G T
    maxplus c G=(out.1,out.2.rows) ∨
      ∃ (d : IndexChain) (p : Pos) (y : O),
        maxplus c G=(out.1+1,d.rows) ∧ ec out.2=some d.rows ∧
        d.rows=out.2.rows++[[y]] ∧ Rejection d.rows p ∧ ¬ TerminalGuard d.rows :=
  by
  let out := maximalTracking c G T
  have L : LastTracking c out := maximalTracking_spec c G T
  have M := corrected_last_has_no_tracking_child L
  cases S : stopZero out.2.rows with
  | none =>
    exact .inl (terminal_unique (maxplus_spec c G) ⟨L.1,S⟩)
  | some g =>
    have nz : out.2.rows ≠ [[0]] := by intro z; simp [stopZero,z] at S
    obtain ⟨r,E,Gr⟩ := corrected_run_regular c G L.1
    have ext {a b : IndexChain} (e : a.rows=b.rows) : a=b := by cases a; cases b; cases e; rfl
    have eq : r=out.2 := ext E
    rw [eq] at Gr
    obtain ⟨d,D,Gd⟩ := corrected_step out.2 Gr S
    have Sd : ec out.2=some d.rows := by
      rw [stopZero_agrees nz,nextRows_eq_ec,← D] at S
      exact S
    have Nt := M d Sd
    obtain ⟨p,Q,_⟩ := first_rejection_unique out.2 d Gr nz L.2.1 Sd Nt
    have P : CriticalAt out.2.rows p := by
      cases K : indexOf out.2 with
      | none => simp [ec,K] at Sd
      | some h =>
        have Dz : d.rows=append out.2.rows h := by simpa [ec,K] using Sd.symm
        exact critical_backwards out.2 h K d Dz Q.2.1
    obtain ⟨_,y,d',yz,S',D',stop,_,_,_,_⟩ := last_tracking_exact_child out.2 Gr L.2.1 M P
    have same : d'.rows=d.rows := Option.some.inj (S'.symm.trans Sd)
    have step : correctedRun (out.1+1) c.rows=some d.rows := by
      rw [corrected_add,L.1,Option.bind_some,correctedRun,S]
      exact congrArg some D.symm
    have final : stopZero d.rows=none := by
      unfold stopZero
      split
      · rfl
      · exact same ▸ stop
    exact .inr ⟨d,p,y,terminal_unique (maxplus_spec c G) ⟨step,final⟩,Sd,
      same ▸ D',Q,fun h => h Q.1 p Q.2.1 Q.2.2⟩

#print axioms critical_backwards
#print axioms maximal_extension_difference
end
end LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
