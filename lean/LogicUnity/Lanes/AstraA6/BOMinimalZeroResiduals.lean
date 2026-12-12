import LogicUnity.Lanes.AstraA6.OlderActualZeroArchive

/-! The remaining rank tests after the entire final stem phase are
at explicitly returned older anchor terminals. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem MixedBareReach.final_zero_base {d n : ℕ} {s z : EscapeSite d n} {w : List ℕ}
    (H : MixedBareReach s w z) (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (ne : w≠[]) :
    ∃ (C : WidthAnchorRun d n) (w : List ℕ), C.HasZeroArchive ∧ w≠[] ∧ (∀ r∈w,0<r) ∧
      z=(C.appendStemArchive w).anchorSite := by
  induction H with
  | stop empty=>exact False.elim (ne empty)
  | @step s w x next z h rest ih=>
    obtain ⟨p,r,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left ne
    have S := (s.mixedNext_snoc x p next r).mp h
    by_cases nz : next=[]
    · subst next
      obtain ⟨hp,hr⟩ := EscapeSite.mixedCoreStep_empty_next S
      rw [hp,hr] at S
      have zx : z=x := by
        cases rest with
        | stop _=>rfl
        | step hd _=>exact False.elim hd
      rw [zx]
      exact EscapeSite.mixedCoreStep_final_zero_base B A S
    · exact ih (EscapeSite.mixedCoreStep_bounded S)
        (EscapeSite.mixedCoreStep_controlled_copy B finalWidthAnchor_controlledCopyInvariant A S) nz

def StemArchiveState.TerminalRanks {d n : ℕ} (Y : StemArchiveState d n) : Prop :=
  ∀ m, ∃ D : WidthAnchorRun d n,
    (E Y.pattern (m+1)).bind (moves (2^(m+1)+(n+1)))=some D.anchorSite.anchorTerminal ∧
    ∃ a, HasRankRaw D.anchorSite.anchorTerminal a

theorem StemArchiveState.ranked_iff_terminal_ranks {d n : ℕ} (X : StemArchiveState d n)
    (pos : X.Positive) (arch : X.base.HasZeroArchive) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty → Y.TerminalRanks := by
  rw [X.ranked_iff_reachable_empty pos]
  constructor
  · intro H Y reach empty m
    obtain ⟨D,e⟩ := StemArchiveState.reachable_empty_zero_child reach empty arch m
    obtain ⟨b,r⟩ := H Y reach empty
    obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨a,_,step⟩ := below_E m Y.pattern_case cp r
    exact ⟨D,e,a,(moves_rank_iff mv).mp step⟩
  · intro H Y reach empty
    classical
    have K (m : ℕ) : ∃ p a, E Y.pattern (m+1)=some p ∧ HasRankRaw p a := by
      obtain ⟨D,e,a,r⟩ := H Y reach empty m
      obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp e
      exact ⟨p,a,cp,(moves_rank_iff mv).mpr r⟩
    choose p a L using K
    exact ⟨_,HasRankRaw.lim a p Y.pattern_case (fun m=>(L m).1) (fun m=>(L m).2)⟩

def EscapeSite.EarlierBareZeroResiduals {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Prop :=
  ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
    ∀ y∈(s.walkPairWord w).olderStemLeaves k,
      ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
        ∀ z, MixedBareReach v w z →
          ∃ X : StemArchiveState d n, X.index.stored≠[] ∧ X.Positive ∧
            z.olderStemCut 0=X.pattern ∧ ((∃ a, HasRankRaw (z.olderStemCut 0) a) ↔
              ∀ Y, X.Reach Y → Y.Empty → Y.TerminalRanks)

theorem EscapeSite.earlierBare_zero_residuals {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (r : ℕ) :
    s.EarlierBareZeroResiduals r := by
  intro w k mem y hy v bv eq z reach
  have ne := s.pairLinkReturns_word_nonempty mem
  obtain ⟨u,_,au,ue⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) finalWidthAnchor_controlledCopyInvariant ⟨s,B,A,rfl⟩ hy
  have vu := EscapeSite.walkPairWord_injective w (eq.symm.trans ue)
  obtain ⟨C,ws,arch,wne,pos,form⟩ := reach.final_zero_base bv (vu.symm ▸ au) ne
  let X : StemArchiveState d n := ⟨C,⟨ws,0⟩⟩
  have pat : z.olderStemCut 0=X.pattern := by rw [form]; rfl
  refine ⟨X,wne,pos,pat,?_⟩
  rw [pat]
  exact X.ranked_iff_terminal_ranks pos arch

theorem firstLimitNormalizedEscapeChild_minimal_zero_residuals
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧ ∀ r, Y.1.EarlierBareZeroResiduals r := by
  obtain ⟨d,X,e,b,H⟩ := firstLimitNormalizedEscapeChild_minimal_width_anchor n m c j
  refine ⟨d,X,e,b,fun Y path empty=>?_⟩
  obtain ⟨same,A⟩ := H Y path empty
  have B := path.endBound b
  have initial : Y.1.FinalWidthAnchor := A [] 0 Y.1 (by simp [EscapeSite.olderStemLeaves])
    Y.1 B (by simp) Y.1 (MixedBareReach.stop rfl)
  exact ⟨same,fun r=>Y.1.earlierBare_zero_residuals B initial r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_zero_residuals
