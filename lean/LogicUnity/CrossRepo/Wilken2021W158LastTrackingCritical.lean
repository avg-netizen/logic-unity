import LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
namespace LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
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
noncomputable section

def NoTrackingChild (c : IndexChain) : Prop :=
  ∀ d : IndexChain, ec c=some d.rows → ¬ Tracking d

theorem terminal_shape {a : Event} {g : Grid} (H : ExactTerminal a g) :
    (rowAt g g.length).length=1 ∧ endpoint g g.length 1=a.2 := by
  obtain ⟨p,u,rfl,_,E,_,_,_⟩ := H
  simp [rowAt,endpoint,nth,entryAt,E]

theorem exact_not_tracking {c : IndexChain} {p : Pos} (P : CriticalAt c.rows p)
    (H : ExactTerminal (p,endpoint c.rows (p.1+1) (p.2+1)) c.rows) :
    ¬ Tracking c := by
  intro T
  obtain ⟨A,B⟩ := terminal_shape H
  exact ((tracking_iff c).1 T).2.2 A p P B

private theorem endpoint_step (c : IndexChain) (s : Next) {p : Pos} (P : CriticalAt c.rows p) :
    endpoint (append c.rows s) (p.1+1) (p.2+1)=endpoint c.rows (p.1+1) (p.2+1) := by
  obtain ⟨u,v,U,V,_⟩ := P.1.1
  have A : (p.1,p.2)∈dom c.rows := by change (entryAt _ _ _).isSome=true; rw [U]; rfl
  simp only [endpoint,nth,Nat.add_sub_cancel]
  rw [(old_cell c s A).1]

theorem last_tracking_exact_child (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (M : NoTrackingChild c) {p : Pos} (P : CriticalAt c.rows p) :
    (toLex (p.1,p.2+1) < toLex (c.rows.length-1,(rowAt c.rows c.rows.length).length-1)) ∧
      ∃ (y : O) (d : IndexChain), y ≠ 0 ∧ ec c=some d.rows ∧ d.rows=c.rows++[[y]] ∧
        nextRows d.rows=none ∧ ¬ Tracking d ∧
        (unit d.rows d.rows.length).address=(p.1+1,p.2+1) ∧
        tEnd y=endpoint c.rows (p.1+1) (p.2+1) ∧
        ∃ k, y=endpoint c.rows (p.1+1) (p.2+1)*(k+1) := by
  obtain ⟨u,v,U,V,sub⟩ := P.1.1
  obtain ⟨r,R,J⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom c.rows from by
    change (entryAt _ _ _).isSome=true; rw [V]; rfl)
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have nz : c.rows ≠ [[0]] := by
    intro z
    rw [z] at R
    have k := (List.getElem?_eq_some_iff.1 R).choose
    have e : p.1=0 := by simp at k; omega
    rw [e] at R
    have rr : r=[0] := (Option.some.inj R).symm
    simp [rr] at J
  rcases critical_chain_frame_or_start c G T P with ⟨f,E,H⟩ | ⟨f,S,H,lr,lc⟩
  · have lt : toLex (p.1,p.2+1) < toLex (c.rows.length-1,(rowAt c.rows c.rows.length).length-1) := by
      by_cases lr : p.1+1=c.rows.length
      · have eq : rowAt c.rows c.rows.length=r := by rw [← lr,rowAt,Nat.add_sub_cancel,R]; rfl
        have le : p.2+2≤r.length := by omega
        have nc : p.2+2≠r.length := by
          intro k
          obtain ⟨n,d,_,D,Td,_⟩ := critical_last_entry c G nz T P lr (eq.symm ▸ k)
          exact M d D Td
        apply Prod.Lex.toLex_lt_toLex.2
        exact .inr ⟨by omega,by rw [eq]; omega⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (.inl (by omega))
    refine ⟨lt,?_⟩
    rcases critical_frame_step H with ⟨_,A⟩ | ⟨f',S,B⟩
    · rw [E] at A
      exact (exact_not_tracking P A T).elim
    rw [E,nextRows_eq_ec] at S
    cases L : indexOf c with
    | none => simp [ec,L] at S
    | some n =>
      let d := extendChain c n
      have D : d.rows=append c.rows n := extend_rows c n
      have SD : ec c=some d.rows := by rw [D,ec,L]; rfl
      have ed : d.rows=f'.grid := Option.some.inj (SD.symm.trans S)
      have Pd : CriticalAt d.rows p := D.symm ▸ critical_step c n L P
      have ep : endpoint d.rows (p.1+1) (p.2+1)=endpoint c.rows (p.1+1) (p.2+1) := by rw [D]; exact endpoint_step c n P
      have NT := M d SD
      obtain ⟨q,Q,_⟩ := first_rejection_unique c d G nz T SD NT
      have rej : Rejection d.rows p := (critical_unique Q.2.1 Pd) ▸ Q
      have stop : nextRows d.rows=none := by
        have E₁ : endpoint d.rows d.rows.length 1=endpoint c.rows (p.1+1) (p.2+1) := rej.2.2.trans ep
        rcases critical_frame_step B with ⟨stop,_⟩ | step
        · exact ed.symm ▸ stop
        · cases f' with
          | maximalMu C g pre u s eu e up G align =>
            exfalso
            rw [ed,Frame.grid] at rej
            have W := rej.1
            simp [rowAt] at W
          | singleton C g u s eu uz G bu below align =>
            have F : CleanAfter (g++[[u]]) (p,endpoint c.rows (p.1+1) (p.2+1)) := B.1
            have F₀ : CleanAfter g (p,endpoint c.rows (p.1+1) (p.2+1)) := by
              simpa only [CleanAfter,history_kappa] using F
            rw [ed,Frame.grid] at E₁
            have z : tEnd u=endpoint c.rows (p.1+1) (p.2+1) := by
              simpa [endpoint,nth,entryAt] using E₁
            obtain ⟨U,V,_⟩ := terminal_unit F₀ uz z
            rw [ed,Frame.grid,choose_singleton,V,z,(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,rfl⟩))]
            rfl
      have A : ExactTerminal (p,endpoint c.rows (p.1+1) (p.2+1)) d.rows :=
        terminal_run_exact B (n := 0) (congrArg some ed.symm) stop
      obtain ⟨g,y,dy,yz,ye,ad,_,mul⟩ := A
      have sep : d.rows=c.rows++[[y]] := by
        cases hn : n with
        | nu v =>
          exfalso
          let q := c.rows.dropLast
          let r := c.rows.getLast c.nonempty
          have C : c.rows=q++[r] := (List.dropLast_append_getLast c.nonempty).symm
          have rn := c.nonemptyRow r (List.getLast_mem c.nonempty)
          have h := rej.1
          rw [D,hn,C,append_nu_form] at h
          simp [rowAt] at h
          exact rn h
        | kappa x =>
          have dX : d.rows=c.rows++[[x]] := by rw [D,hn]; rfl
          have Q := congrArg List.getLast? (dX.symm.trans dy)
          simp at Q
          simpa [Q] using dX
      exact ⟨y,d,yz,SD,sep,stop,NT,by simpa [dy] using ad,ye,mul⟩
  · have Q := critical_last_entry c G nz T P lr lc
    obtain ⟨s,d,_,D,U,_⟩ := Q
    exact (M d D U).elim

theorem corrected_last_has_no_tracking_child {c : IndexChain} {out : ℕ×IndexChain}
    (L : LastTracking c out) : NoTrackingChild out.2 := by
  intro d E T
  have nz : out.2.rows ≠ [[0]] := by
    intro q
    have A : nextRows out.2.rows=some [[0],[0]] := q.symm ▸ zero_literal_step
    rw [nextRows_eq_ec] at A
    rw [E] at A
    have R : d.rows=[[0],[0]] := Option.some.inj A
    exact (zero_literal_successor_not_segmented R) ((tracking_iff d).1 T).1.2.1
  have h : correctedRun (out.1+1) c.rows=some d.rows := by
    rw [corrected_add,L.1,Option.bind_some,correctedRun,stopZero_agrees nz,nextRows_eq_ec,E]
    rfl
  exact Nat.not_succ_le_self out.1 (L.2.2 (out.1+1) d h T)

#print axioms last_tracking_exact_child
#print axioms corrected_last_has_no_tracking_child
end
end LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
