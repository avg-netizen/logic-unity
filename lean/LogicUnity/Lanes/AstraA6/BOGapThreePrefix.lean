import LogicUnity.Lanes.AstraA6.BOAnchorSpines
import LogicUnity.Lanes.AstraA6.BOGapThreeMinimalChild

/-! The minimal gap-three child can be reduced using its
whole saved shifted-five ancestry, not unrelated same-owner sites. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.GapThreePrefix {d n : ℕ} (s : EscapeSite d n) (a : ℕ) (old : Pat) : Prop :=
  s.GapThreeCappedAt a ∧ old.length<s.h ∧ old<+:s.pre

theorem gapThreePrefix_controlledCopyInvariant {d n : ℕ} (a : ℕ) (old : Pat) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.GapThreePrefix a old) := by
  intro s A _ T _ st bd m
  obtain ⟨t,bt,cap,ho,vo,cp⟩ := s.replicate_gap_three_tail A.1 T st bd m
  have eq := s.older_copy_preserves_prefix T bd A.2.1 cp
  have aT : old.length<t.h := by rw [ho]; have := A.2.1; omega
  have fit : old.length≤t.pre.length := by have := t.hv; have := t.size; omega
  rw [List.take_append_of_le_length fit,←List.prefix_iff_eq_take.mp A.2.2] at eq
  exact ⟨t,bt,⟨cap,aT,List.prefix_iff_eq_take.mpr eq.symm⟩,ho,vo,cp⟩

theorem EscapeSite.gap_three_bare_child_keeps_prefix {d n : ℕ} (s : EscapeSite d n)
    {a : ℕ} {old : Pat} (A : s.GapThreePrefix a old) (m : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ old<+:u.pre ∧
      (E (s.olderStemCut 0) (m+1)).bind (moves (n+1))=some (u.pattern []) := by
  have B : EntriesBounded s.pre := by
    obtain ⟨u,bu,_,rfl⟩ := A.1
    exact (WidthAnchorRun.emptyChart u).advanced_site_bound bu 0
  have st : Stable (s.pre++[]) := by simpa using s.stable
  have bd : EntriesBounded (s.pre++[]) := by simpa using B
  obtain ⟨t,bt,⟨tc,oldLt,oldSub⟩,_,_,cp⟩ := gapThreePrefix_controlledCopyInvariant a old s A B [] (by simp [TerminalTail]) st bd m
  obtain ⟨u,bu,hu,te⟩ := tc
  have th : t.h=u.v := by rw [te]; rfl
  have L : old.length≤u.pre.length := by rw [th] at oldLt; have := u.size; omega
  have tp : t.pre=u.pre++u.widthAnchorBody [] := by
    rw [te]
    simp only [WidthAnchorRun.advancedSite,WidthAnchorRun.input,WidthAnchorRun.body,
      WidthAnchorRun.emptyChart,WidthAnchorRun.anchors,templateBlocks,List.append_nil]
  have oldU : old<+:u.pre := by
    apply List.prefix_iff_eq_take.mpr
    have E := List.prefix_iff_eq_take.mp oldSub
    rwa [tp,List.take_append_of_le_length L] at E
  have E : E (s.olderStemCut 0) (m+1)=some t.pre := by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,List.map_nil] using cp
  refine ⟨u,bu,hu,oldU,?_⟩
  rw [E,Option.bind_some,te]
  exact (WidthAnchorRun.emptyChart u).empty_archive_normalizes rfl

theorem EscapeSite.gap_three_minimal_child_rank_of_previous_prefix {d n : ℕ}
    (s : EscapeSite d n) (B : EntriesBounded s.pre) {a : ℕ} {old : Pat}
    (cap : s.GapThreePrefix a old)
    (older : ∀ u : EscapeSite d n, EntriesBounded u.pre → u.h=a →
      old<+:u.pre → ∃ b, HasRankRaw (u.pattern []) b) :
    ∃ p b, E (s.pattern []) 1=some p ∧ HasRankRaw p b := by
  classical
  have J (j : ℕ) : s.EarlierBareRanks (2^(j+1)-1) := by
    intro w k mem y ymem v bv eq z reach
    let Inv := gapThreePrefix_controlledCopyInvariant (d:=d) (n:=n) a old
    obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
      (s.walkPairWord_bound B w) Inv ⟨s,B,cap,rfl⟩ ymem
    have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
    have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
    apply (z.gap_three_bare_rank_iff cz.1).mpr
    intro m
    obtain ⟨u,bu,hu,pu,step⟩ := z.gap_three_bare_child_keeps_prefix cz m
    exact ⟨u,bu,hu,step,older u bu hu pu⟩
  have L (j : ℕ) : ∃ b, HasRankRaw ((s.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [s.advanceAnchor_one_linkReturn]
    exact (s.pairLinkCut_rank_iff_earlier_bare B _).mpr (J j)
  choose f r using L
  have R := (s.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor 1
  change (E (s.pattern []) 1).bind (moves (2+n))=some (s.advanceAnchor 1).anchorTerminal at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

theorem WidthAnchorRun.actual_minimal_restart_rank_of_shifted_spine {d n : ℕ}
    (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre) (empty : C.tail=[]) (m : ℕ) :
    let s := (C.after (2^(m+1))).site
    ∃ W : WidthAnchorRun d n, EntriesBounded W.site.pre ∧ W.tail=[] ∧
      s.h=W.site.v+4 ∧
      ((∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=W.site.v →
          W.site.pre++W.site.shiftedFiveSpine<+:t.pre → ∃ b, HasRankRaw (t.pattern []) b) →
        ∃ p b, E (s.pattern []) 1=some p ∧ HasRankRaw p b) := by
  let k := 2^(m+1)-2
  have power : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have K : k+2=2^(m+1) := by dsimp [k]; omega
  obtain ⟨W,bw,ew,eq,cap,gap,spine⟩ := C.empty_restart_shifted_spine B empty k
  rw [K] at eq cap gap
  dsimp only
  refine ⟨W,bw,ew,gap,?_⟩
  intro older
  let u := (W.advance 1).site
  let s := (C.after (2^(m+1))).site
  have bound : EntriesBounded s.pre := by
    obtain ⟨v,bv,_,e⟩ := cap
    change EntriesBounded ((C.after (2^(m+1))).site.pre)
    rw [e]
    exact (WidthAnchorRun.emptyChart v).advanced_site_bound bv 0
  have len : u.pre.length<s.h := by
    dsimp only [s]
    rw [eq]
    change u.pre.length<u.v
    have := u.size
    omega
  have sub : u.pre<+:s.pre := by
    dsimp only [s]
    rw [eq]
    change u.pre<+:u.pre++(W.advance 1).body 0
    exact List.prefix_append ..
  exact s.gap_three_minimal_child_rank_of_previous_prefix bound ⟨cap,len,sub⟩
    (fun t bt ht p=>older t bt ht (by rwa [←spine]))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.gap_three_minimal_child_rank_of_previous_prefix

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.actual_minimal_restart_rank_of_shifted_spine
