import LogicUnity.Lanes.AstraA6.OlderMixedArchiveRank
import LogicUnity.Lanes.AstraA6.BOMinimalAnchorRolls

/-! On the minimal BO route the initial underlying width chart is
literally empty. Tracking the whole mixed archive reduces each
actual older return to new empty-template patterns over rebases of
that original chart. No smaller ordinal is assigned to these
restarted templates here. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace WidthAnchorRun
variable {d n : ℕ}

def emptyChart (s : EscapeSite d n) : WidthAnchorRun d n where
  site:=s
  tail:=[]
  even:=by simp [WidthAnchorEven]
  legal:=by
    change EscapeAdmissible s.h s.v (s.v+3) (s.widthAnchorBody [])
    have dh := s.dh
    have hv := s.hv
    simp only [EscapeSite.widthAnchorBody,List.append_nil]
    intro z hz x hx
    rcases List.mem_append.mp hz with old|block
    · obtain rfl := List.mem_singleton.mp old
      simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · exact templateBlock_bound s.hv (by omega : s.v≤s.v+1)
        (show TemplateFits 1 [none] from trivial) z block x hx

theorem emptyChart_anchorSite (s : EscapeSite d n) :
    (emptyChart s).anchorSite=s.advance [] 1 := by
  apply EscapeSite.ext_pre_h (s:=(emptyChart s).anchorSite) (t:=s.advance [] 1)
  · change (emptyChart s).input (0+1)=(s.advance [] 1).pre
    rw [(emptyChart s).input_succ]
    simp only [input,body,anchors,templateBlocks,emptyChart,cut,List.length_nil,Nat.add_zero,
      EscapeSite.advance,escapePrefix,EscapeSite.widthAnchorBody,List.append_nil,List.append_assoc,
      Nat.one_mul,templateBlock,templateRows,escapeAnchor]
    rfl
  · simp [emptyChart,anchorSite,cut,EscapeSite.advance]

theorem StemBaseOrbit.tail_length {C D : WidthAnchorRun d n} (o : C.StemBaseOrbit D) :
    D.tail.length=C.tail.length := by
  induction o with
  | refl=>rfl
  | tail _ step ih=>
    obtain ⟨_,_,_,_,eq⟩ := step
    rw [eq,List.length_map,ih]

theorem empty_chart_child (C : WidthAnchorRun d n) (empty : C.tail=[]) (m : ℕ) :
    (E (C.anchorSite.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+(n+1)))=
      some ((C.after (2^(m+1))).site.pattern []) := by
  let l := (2:ℕ)^(m+1)
  have len := (C.after_stemBaseOrbit l).tail_length
  rw [empty,List.length_nil] at len
  have en : (C.after l).tail=[] := List.length_eq_zero_iff.mp len
  change (E (C.anchorSite.olderStemCut 0) (m+1)).bind (moves (l+(n+1)))=_
  rw [C.copy_factor C.anchorSite rfl rfl,Option.bind_some]
  exact moves_append_checked (C.moves_after l) ((C.after l).empty_archive_normalizes en)

theorem empty_chart_rank_iff (C : WidthAnchorRun d n) (empty : C.tail=[]) :
    (∃ a, HasRankRaw (C.anchorSite.olderStemCut 0) a) ↔
      ∀ m : ℕ, ∃ a, HasRankRaw ((C.after (2^(m+1))).site.pattern []) a := by
  classical
  have lim := C.anchorSite.olderStemCut_case 0
  have H (m : ℕ) := Option.bind_eq_some_iff.mp (C.empty_chart_child empty m)
  constructor
  · rintro ⟨a,rank⟩ m
    obtain ⟨p,cp,mv⟩ := H m
    obtain ⟨b,_,step⟩ := below_E m lim cp rank
    exact ⟨b,(moves_rank_iff mv).mp step⟩
  · intro r
    have T (m : ℕ) : ∃ p a, E (C.anchorSite.olderStemCut 0) (m+1)=some p ∧ HasRankRaw p a := by
      obtain ⟨p,cp,mv⟩ := H m
      obtain ⟨a,rank⟩ := r m
      exact ⟨p,a,cp,(moves_rank_iff mv).mpr rank⟩
    choose p a K using T
    exact ⟨_,HasRankRaw.lim a p lim (fun m=>(K m).1) (fun m=>(K m).2)⟩

end WidthAnchorRun

namespace MixedArchiveState
variable {d n : ℕ}
theorem empty_pattern (X : MixedArchiveState d n) (h : X.Empty) :
    X.pattern=X.base.anchorSite.olderStemCut 0 := by
  obtain ⟨a,b,c⟩ := h
  simp only [pattern,a,b,c,WidthAnchorRun.appendMixedTape,List.foldl_nil,EscapeSite.walkPairWord_nil]

theorem ranked_iff_restarted_templates (X : MixedArchiveState d n) (p : X.Proper)
    (base : X.base.tail=[]) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty →
      ∀ m : ℕ, ∃ a, HasRankRaw ((Y.base.after (2^(m+1))).site.pattern []) a := by
  rw [X.ranked_iff_reachable_empty p]
  have K (Y : MixedArchiveState d n) (reach : X.Reach Y) (empty : Y.Empty) :
      Y.Ranked ↔ ∀ m : ℕ, ∃ a, HasRankRaw ((Y.base.after (2^(m+1))).site.pattern []) a := by
    have len := reach.base_orbit.tail_length
    rw [base,List.length_nil] at len
    rw [Ranked,Y.empty_pattern empty,Y.base.empty_chart_rank_iff (List.length_eq_zero_iff.mp len)]
  exact ⟨fun H Y reach empty=>(K Y reach empty).mp (H Y reach empty),
    fun H Y reach empty=>(K Y reach empty).mpr (H Y reach empty)⟩

end MixedArchiveState

theorem WidthAnchorRun.emptyChart_pairLink_rank_iff {d n : ℕ} (C : WidthAnchorRun d n)
    (empty : C.tail=[]) (r : ℕ) :
    (∃ a, HasRankRaw (C.anchorSite.pairLinkCut r) a) ↔
      ∀ w k, (C.anchorSite.walkPairWord w).olderStemCut k∈C.anchorSite.pairLinkReturns r →
        ∀ Y, (MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩).Reach Y → Y.Empty →
          ∀ m : ℕ, ∃ a, HasRankRaw ((Y.base.after (2^(m+1))).site.pattern []) a := by
  rw [C.anchorSite.pairLink_rank_iff_older_returns]
  have K (w : List ℕ) (k : ℕ) :=
    (MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩).ranked_iff_restarted_templates (by simp [MixedArchiveState.Proper]) empty
  constructor
  · intro H w k mem
    exact (K w k).mp (H _ mem)
  · intro H p mem
    obtain ⟨w,k,_,rfl⟩ := C.anchorSite.pairLinkReturns_word r mem
    exact (K w k).mpr (H w k mem)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.emptyChart_pairLink_rank_iff
