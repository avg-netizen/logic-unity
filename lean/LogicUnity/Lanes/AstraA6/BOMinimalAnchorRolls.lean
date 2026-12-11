import LogicUnity.Lanes.AstraA6.BOMinimalAnchorLeaves
import LogicUnity.Lanes.AstraA6.OlderWidthAnchorRoll

/-! The actual minimal BO anchor leaves retain the earlier five-row
width block, so their next positive copy always admits the literal
older-anchor M roll. No rank is assigned by this normalization. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

private theorem exit_widths_pos (w : ℕ) (c : WindowChoices w) :
    0<(activeExitWidths w c).length := by
  cases w with
  | zero=>
    have H : 2≤(2:ℕ)^(c+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^c := by positivity
      omega
    simp only [activeExitWidths,List.length_replicate]
    omega
  | succ w=>
    have H : 2≤(2:ℕ)^(c.1+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^c.1 := by positivity
      omega
    simp only [activeExitWidths,List.length_append,List.length_replicate]
    omega

private theorem WidthStep.empty_finalWidthAnchor {d n : ℕ} {X Y : WidthState d n}
    (p : WidthStep X Y) (zero : Y.2=[]) : Y.1.FinalWidthAnchor := by
  cases p with
  | zero s u m=>
    change u=[] at zero
    subst u
    have H : 2≤(2:ℕ)^(m+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^m := by positivity
      omega
    obtain ⟨z,e⟩ := s.after_succ_final_five [] (2^(m+1)-2)
    rw [show 2^(m+1)-2+1=2^(m+1)-1 by omega] at e
    change (s.after [] (2^(m+1)-1)).FinalWidthAnchor
    exact e.symm ▸ z.advance_empty_one_finalWidthAnchor
  | six s u w m c=>
    have L := congrArg List.length zero
    change (u++activeExitWidths w c).length=0 at L
    rw [List.length_append] at L
    have H := exit_widths_pos w c
    omega

private theorem WidthPath.empty_finalWidthAnchor {d n : ℕ} {X Y : WidthState d n}
    (p : WidthPath X Y) (zero : Y.2=[]) (base : X.2=[]→X.1.FinalWidthAnchor) :
    Y.1.FinalWidthAnchor := by
  cases p with
  | refl=>exact base zero
  | tail _ h=>exact h.empty_finalWidthAnchor zero

theorem firstLimitNormalizedEscapeChild_minimal_width_anchor
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧
        ∀ w k y, y∈(Y.1.walkPairWord w).olderStemLeaves k →
          ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
            ∀ z, MixedBareReach v w z → z.FinalWidthAnchor := by
  obtain ⟨d,X,e,H⟩ := firstLimitNormalizedEscapeChild_width_site_with_provenance n m c (j+1)
  obtain ⟨B,u,shape⟩ := H (by omega)
  refine ⟨d,X,e,B,fun Y path empty=>⟨rfl,?_⟩⟩
  have BX (zero : X.2=[]) : X.1.FinalWidthAnchor := by
    rw [zero] at shape
    exact shape.symm ▸ u.advance_empty_one_finalWidthAnchor
  have A := path.empty_finalWidthAnchor empty BX
  let C : ControlledCopyInvariant (fun t : EscapeSite d n=>t.FinalWidthAnchor) :=
    finalWidthAnchor_controlledCopyInvariant
  intro w k y mem v bv eq z reach
  let s := Y.1
  have b := path.endBound B
  obtain ⟨u,_,A',eq'⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound b w) C ⟨s,b,A,rfl⟩ mem
  have vu : v=u := EscapeSite.walkPairWord_injective w (eq.symm.trans eq')
  exact reach.controlled_copy C bv (vu.symm ▸ A')

theorem EscapeSite.finalWidthAnchor_positive_roll {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (m : ℕ) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.FinalWidthAnchor ∧
      E (s.olderStemCut 0) (m+1)=some t.pre ∧
      ∃ q, Raw.case t.pre=.M ∧ M t.pre=some q := by
  have st : Stable (s.pre++[]) := by simpa only [List.append_nil] using s.stable
  have bt : EntriesBounded (s.pre++[]) := by simpa only [List.append_nil] using B
  obtain ⟨t,bt,At,_,_,e⟩ := finalWidthAnchor_controlledCopyInvariant s A B []
    (by simp [TerminalTail]) st bt m
  refine ⟨t,bt,At,?_,?_⟩
  · simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,List.map_nil] using e
  · obtain ⟨u,T,hh,p,caseM,move⟩ := t.finalWidthAnchor_roll At
    exact ⟨_,caseM,move⟩

theorem EscapeSite.finalWidthAnchor_rank_iff_after_roll {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) :
    (∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
      ∀ m, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.FinalWidthAnchor ∧
        E (s.olderStemCut 0) (m+1)=some t.pre ∧
        ∃ q, Raw.case t.pre=.M ∧ M t.pre=some q ∧ ∃ α, HasRankRaw q α := by
  classical
  have L := s.olderStemCut_case 0
  constructor
  · rintro ⟨a,rank⟩ m
    obtain ⟨t,bt,At,e,q,c,mv⟩ := s.finalWidthAnchor_positive_roll B A m
    obtain ⟨b,_,r⟩ := below_E m L e rank
    have one : moves 1 t.pre=some q := by simp only [moves,c,if_true,mv,Option.bind_some]
    exact ⟨t,bt,At,e,q,c,mv,b,(moves_rank_iff one).mp r⟩
  · intro all
    have H (m : ℕ) : ∃ p a, E (s.olderStemCut 0) (m+1)=some p ∧ HasRankRaw p a := by
      obtain ⟨t,_,_,e,q,c,mv,a,rank⟩ := all m
      have one : moves 1 t.pre=some q := by simp only [moves,c,if_true,mv,Option.bind_some]
      exact ⟨t.pre,a,e,(moves_rank_iff one).mpr rank⟩
    choose p a H using H
    exact ⟨_,HasRankRaw.lim a p L (fun m=>(H m).1) (fun m=>(H m).2)⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_width_anchor
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.finalWidthAnchor_rank_iff_after_roll
