import LogicUnity.Lanes.AstraA6.BOGapThreeCappedCopy
import LogicUnity.Lanes.AstraA6.BOEarlierBareRank

/-! In a gap-three-provenance chart, the earlier owner is fixed
through all mixed/stem copying. A bare return restarts an empty
template over that strictly earlier owner. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem EscapeSite.GapThreeCappedAt.older {d n : ℕ} {s : EscapeSite d n} {a : ℕ}
    (h : s.GapThreeCappedAt a) : a<s.h := by
  obtain ⟨u,_,hu,rfl⟩ := h
  change a<u.v
  rw [←hu]
  exact u.hv

theorem WidthAnchorRun.after_succ_previous_bounded {d n : ℕ} (C : WidthAnchorRun d n)
    (B : EntriesBounded C.site.pre) (j : ℕ) :
    ∃ D : WidthAnchorRun d n, C.StemBaseOrbit D ∧ EntriesBounded D.site.pre ∧
      C.after (j+1)=D.advance 0 := by
  induction j generalizing C with
  | zero=>exact ⟨C,.refl,B,rfl⟩
  | succ j ih=>
    obtain ⟨D,orb,bd,e⟩ := ih (C.advance (j+1)) (C.advanced_site_bound B (j+1))
    have step : C.StemBaseShift (C.advance (j+1)) := ⟨rfl,C.cut+(j+1),le_self_add,rfl,rfl⟩
    exact ⟨D,(Relation.ReflTransGen.single step).trans orb,bd,e⟩

theorem WidthAnchorRun.empty_chart_has_gapThree_provenance {d n : ℕ}
    (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre) (empty : C.tail=[]) (j : ℕ) :
    ∃ a, (C.after (j+1)).site.GapThreeCappedAt a := by
  obtain ⟨D,o,bd,e⟩ := C.after_succ_previous_bounded B j
  have len := o.tail_length
  rw [empty,List.length_nil] at len
  have en := List.length_eq_zero_iff.mp len
  have eq : D=WidthAnchorRun.emptyChart D.site :=
    WidthAnchorRun.same_site_tail (A:=D) (B:=WidthAnchorRun.emptyChart D.site) rfl en
  refine ⟨D.site.h,D.site,bd,rfl,?_⟩
  rw [e]
  change D.advancedSite 0=(WidthAnchorRun.emptyChart D.site).advancedSite 0
  exact congrArg (fun X : WidthAnchorRun d n=>X.advancedSite 0) eq

theorem EscapeSite.gap_three_bare_child {d n : ℕ} (s : EscapeSite d n) {a : ℕ}
    (cap : s.GapThreeCappedAt a) (m : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧
      (E (s.olderStemCut 0) (m+1)).bind (moves (n+1))=some (u.pattern []) := by
  have st : Stable (s.pre++[]) := by simpa using s.stable
  have B : EntriesBounded s.pre := by
    obtain ⟨u,bu,_,rfl⟩ := cap
    exact (WidthAnchorRun.emptyChart u).advanced_site_bound bu 0
  have bd : EntriesBounded (s.pre++[]) := by simpa using B
  obtain ⟨t,_,ct,_,_,copy⟩ := s.replicate_gap_three_tail cap [] st bd m
  obtain ⟨u,bu,hu,tu⟩ := ct
  have E : E (s.olderStemCut 0) (m+1)=some t.pre := by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,List.map_nil] using copy
  refine ⟨u,bu,hu,?_⟩
  rw [E,Option.bind_some,tu]
  exact (WidthAnchorRun.emptyChart u).empty_archive_normalizes rfl

theorem EscapeSite.gap_three_bare_rank_iff {d n : ℕ} (s : EscapeSite d n) {a : ℕ}
    (cap : s.GapThreeCappedAt a) :
    (∃ b, HasRankRaw (s.olderStemCut 0) b) ↔
      ∀ m, ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧
        (E (s.olderStemCut 0) (m+1)).bind (moves (n+1))=some (u.pattern []) ∧
        ∃ b, HasRankRaw (u.pattern []) b := by
  classical
  have L := s.olderStemCut_case 0
  constructor
  · rintro ⟨b,r⟩ m
    obtain ⟨u,bu,hu,step⟩ := s.gap_three_bare_child cap m
    obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨b',_,rp⟩ := below_E m L cp r
    exact ⟨u,bu,hu,step,b',(moves_rank_iff mv).mp rp⟩
  · intro H
    have J (m : ℕ) : ∃ p b, E (s.olderStemCut 0) (m+1)=some p ∧ HasRankRaw p b := by
      obtain ⟨u,_,_,step,b,r⟩ := H m
      obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp step
      exact ⟨p,b,cp,(moves_rank_iff mv).mpr r⟩
    choose p b K using J
    exact ⟨_,HasRankRaw.lim b p L (fun m=>(K m).1) (fun m=>(K m).2)⟩

theorem EscapeSite.gap_three_pair_return_older_ranks {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {a : ℕ} (cap : s.GapThreeCappedAt a) (r : ℕ) :
    s.EarlierBareRanks r ↔
      ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
        ∀ y∈(s.walkPairWord w).olderStemLeaves k,
          ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
            ∀ z, MixedBareReach v w z → ∀ m,
              ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ u.h<s.h ∧
                (E (z.olderStemCut 0) (m+1)).bind (moves (n+1))=some (u.pattern []) ∧
                ∃ b, HasRankRaw (u.pattern []) b := by
  have base (w k : _) (y : EscapeSite d n) (hy : y∈(s.walkPairWord w).olderStemLeaves k)
      (v : EscapeSite d n) (bv : EntriesBounded v.pre) (eq : y=v.walkPairWord w)
      (z : EscapeSite d n) (reach : MixedBareReach v w z) : z.GapThreeCappedAt a := by
    let Inv := gapThreeCapped_controlledCopyInvariant (d:=d) (n:=n) a
    obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
      (s.walkPairWord_bound B w) Inv ⟨s,B,cap,rfl⟩ hy
    have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
    exact reach.controlled_copy Inv bv (vt.symm ▸ ct)
  constructor
  · intro H w k mem y hy v bv e z reach m
    obtain ⟨u,bu,hu,step,rank⟩ :=
      (z.gap_three_bare_rank_iff (base w k y hy v bv e z reach)).mp (H w k mem y hy v bv e z reach) m
    exact ⟨u,bu,hu,hu ▸ cap.older,step,rank⟩
  · intro H w k mem y hy v bv e z reach
    apply (z.gap_three_bare_rank_iff (base w k y hy v bv e z reach)).mpr
    intro m
    obtain ⟨u,bu,hu,_,step,rk⟩ := H w k mem y hy v bv e z reach m
    exact ⟨u,bu,hu,step,rk⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.gap_three_pair_return_older_ranks
