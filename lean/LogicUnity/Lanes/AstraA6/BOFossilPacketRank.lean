import LogicUnity.Lanes.AstraA6.BOFossilPackets

/-! The original rank obligations can be posed on literal packet
tapes, not arbitrary extensions with merely admissible rows. Both
older-owner routes use the same copy theorem; their normalization
targets differ. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def FossilPacketMode.continuation (g : FossilPacketMode) {d n : ℕ} (u : EscapeSite d n) : Pat :=
  match g with
  | .anchors=>(u.advanceAnchor 1).anchorTerminal
  | .gapThree=>u.pattern []

def FossilPacketMode.fuel (g : FossilPacketMode) (n : ℕ) : ℕ :=
  match g with
  | .anchors=>1+n+1
  | .gapThree=>n+1

theorem FossilPacketMode.normalizes (g : FossilPacketMode) {d n : ℕ} (u : EscapeSite d n) :
    moves (g.fuel n) (g.cap u).pre=some (g.continuation u) := by
  cases g
  · exact u.moves_anchor_normalized 1
  · exact (WidthAnchorRun.emptyChart u).empty_archive_normalizes rfl

theorem EscapeSite.packet_bare_child {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {g : FossilPacketMode} {a : ℕ} {old : Pat}
    (A : s.PacketScope g a old) (m : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ FossilTape g d a old u.pre ∧
      (E (s.olderStemCut 0) (m+1)).bind (moves (g.fuel n))=some (g.continuation u) := by
  obtain ⟨t,_,⟨u,bu,uh,pack,e⟩,_,_,cp⟩ :=
    packetScope_controlledCopyInvariant g a old s A B [] (by simp [TerminalTail])
      (by simpa using s.stable) (by simpa using B) m
  have E : E (s.olderStemCut 0) (m+1)=some (g.cap u).pre := by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,List.map_nil,e]
      using cp
  refine ⟨u,bu,uh,pack,?_⟩
  rw [E,Option.bind_some]
  exact g.normalizes u

theorem EscapeSite.packet_bare_rank_iff {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {g : FossilPacketMode} {a : ℕ} {old : Pat}
    (A : s.PacketScope g a old) :
    (∃ α, HasRankRaw (s.olderStemCut 0) α) ↔
      ∀ m, ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ FossilTape g d a old u.pre ∧
        (E (s.olderStemCut 0) (m+1)).bind (moves (g.fuel n))=some (g.continuation u) ∧
        ∃ α, HasRankRaw (g.continuation u) α := by
  classical
  have L := s.olderStemCut_case 0
  constructor
  · rintro ⟨b,R⟩ m
    obtain ⟨u,bu,hu,pack,step⟩ := s.packet_bare_child B A m
    obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨c,_,rp⟩ := below_E m L cp R
    exact ⟨u,bu,hu,pack,step,c,(moves_rank_iff mv).mp rp⟩
  · intro H
    have J (m : ℕ) : ∃ p b, E (s.olderStemCut 0) (m+1)=some p ∧ HasRankRaw p b := by
      obtain ⟨u,_,_,_,step,b,r⟩ := H m
      obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp step
      exact ⟨p,b,cp,(moves_rank_iff mv).mpr r⟩
    choose p b K using J
    exact ⟨_,HasRankRaw.lim b p L (fun m=>(K m).1) (fun m=>(K m).2)⟩

theorem EscapeSite.earlier_bare_of_packet_continuations {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {g : FossilPacketMode} {a : ℕ} {old : Pat}
    (A : s.PacketScope g a old) (r : ℕ)
    (older : ∀ u : EscapeSite d n, EntriesBounded u.pre → u.h=a → FossilTape g d a old u.pre →
      ∃ α, HasRankRaw (g.continuation u) α) :
    s.EarlierBareRanks r := by
  intro w k mem y hy v bv eq z reach
  let Inv := packetScope_controlledCopyInvariant (d:=d) (n:=n) g a old
  obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) Inv ⟨s,B,A,rfl⟩ hy
  have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
  have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
  have bz : EntriesBounded z.pre := by
    obtain ⟨u,bu,_,_,rfl⟩ := cz
    cases g
    · exact u.advanceAnchor_endBound 2 bu
    · exact (WidthAnchorRun.emptyChart u).advanced_site_bound bu 0
  apply (z.packet_bare_rank_iff bz cz).mpr
  intro m
  obtain ⟨u,bu,hu,pack,step⟩ := z.packet_bare_child bz cz m
  exact ⟨u,bu,hu,pack,step,older u bu hu pack⟩

theorem EscapeSite.child_rank_of_packet_continuations {d n : ℕ} (s t : EscapeSite d n)
    (B : EntriesBounded t.pre) {g : FossilPacketMode} {a : ℕ} {old : Pat}
    (A : t.PacketScope g a old) (m : ℕ) (norm : s.afterAnchor (2^(m+1)-1)=t.advanceAnchor 1)
    (older : ∀ u : EscapeSite d n, EntriesBounded u.pre → u.h=a → FossilTape g d a old u.pre →
      ∃ α, HasRankRaw (g.continuation u) α) :
    ∃ p b, E (s.pattern []) (m+1)=some p ∧ HasRankRaw p b := by
  classical
  have K (j : ℕ) : ∃ b, HasRankRaw ((t.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [t.advanceAnchor_one_linkReturn]
    exact (t.pairLinkCut_rank_iff_earlier_bare B _).mpr
      (t.earlier_bare_of_packet_continuations B A _ older)
  choose f r using K
  have R := (t.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor (m+1)
  rw [norm] at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

theorem EscapeSite.nonminimal_child_rank_of_packet_archive {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    let j := 2^(k+2)-4
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s.h<u.h ∧
      u.pre=(s.beforeLastThree j).pre++(s.beforeLastThree j).pureAnchorSpine ∧
      ((∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=u.h →
        FossilTape .anchors d u.h u.pre t.pre →
        ∃ α, HasRankRaw ((t.advanceAnchor 1).anchorTerminal) α) →
        ∃ p b, E (s.pattern []) (k+2)=some p ∧ HasRankRaw p b) := by
  have four : 4≤(2:ℕ)^(k+2) := by
    rw [pow_add]
    have w : 0<(2:ℕ)^k := by positivity
    norm_num
    omega
  dsimp only
  obtain ⟨u,bu,eq,_,older,spine⟩ := s.nonminimal_older_owner_above_incoming B (2^(k+2)-4)
  rw [show 2^(k+2)-4+3=2^(k+2)-1 by omega] at eq
  refine ⟨u,bu,older,spine,?_⟩
  intro rank
  exact s.child_rank_of_packet_continuations (u.advanceAnchor 2) (u.advanceAnchor_endBound 2 bu)
    ⟨u,bu,rfl,FossilTape.refl _ _ _ _,rfl⟩ (k+1) eq rank

theorem WidthAnchorRun.actual_minimal_restart_rank_of_packet_archive {d n : ℕ}
    (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre) (empty : C.tail=[]) (m : ℕ) :
    let s := (C.after (2^(m+1))).site
    ∃ W : WidthAnchorRun d n, EntriesBounded W.site.pre ∧ W.tail=[] ∧ s.h=W.site.v+4 ∧
      ((∀ t : EscapeSite d n, EntriesBounded t.pre → t.h=W.site.v →
          FossilTape .gapThree d W.site.v (W.site.pre++W.site.shiftedFiveSpine) t.pre →
          ∃ b, HasRankRaw (t.pattern []) b) →
        ∃ p b, E (s.pattern []) 1=some p ∧ HasRankRaw p b) := by
  have power : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  obtain ⟨W,bw,ew,eq,cap,gap,spine⟩ := C.empty_restart_shifted_spine B empty (2^(m+1)-2)
  rw [show 2^(m+1)-2+2=2^(m+1) by omega] at eq cap gap
  dsimp only
  refine ⟨W,bw,ew,gap,?_⟩
  intro older
  let u := (W.advance 1).site
  let s := (C.after (2^(m+1))).site
  have zero : (W.advance 1).tail=[] := by
    change W.tail.map _=[]
    simp [ew]
  have eu : W.advance 1=WidthAnchorRun.emptyChart u :=
    WidthAnchorRun.same_site_tail rfl zero
  have eq' : s=FossilPacketMode.gapThree.cap u := by
    dsimp only [s]
    rw [eq]
    exact congrArg (fun U : WidthAnchorRun d n=>U.advancedSite 0) eu
  have bu : EntriesBounded u.pre := W.advanced_site_bound bw 1
  have bs : EntriesBounded s.pre := eq'.symm ▸ (WidthAnchorRun.emptyChart u).advanced_site_bound bu 0
  have A : s.PacketScope .gapThree W.site.v u.pre := ⟨u,bu,rfl,FossilTape.refl _ _ _ _,eq'⟩
  exact s.child_rank_of_packet_continuations s bs A 0 rfl (fun t bt ht cl=>by
    change FossilTape .gapThree d W.site.v (W.advance 1).site.pre t.pre at cl
    rw [spine] at cl
    exact older t bt ht cl)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.nonminimal_child_rank_of_packet_archive
#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.actual_minimal_restart_rank_of_packet_archive
