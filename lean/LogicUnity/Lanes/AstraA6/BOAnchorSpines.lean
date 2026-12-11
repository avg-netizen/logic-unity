import LogicUnity.Lanes.AstraA6.BOAnchorCapPrefix

/-! Two literal four-row spines arise at different points of the
actual BO chart. Their earlier-owner comparisons have different origins. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.shiftedFiveSpine {d n : ℕ} (s : EscapeSite d n) : Pat :=
  [escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1),
   escapeRollFive s.h s.v (s.v+1) (s.v+2),escapeAnchor s.h s.v (s.v+3)]

def EscapeSite.pureAnchorSpine {d n : ℕ} (s : EscapeSite d n) : Pat :=
  [escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1),
   escapeAnchor s.h s.v (s.v+2),escapeAnchor s.h s.v (s.v+3)]

theorem EscapeSite.spine_kinds_differ {d n : ℕ} (s t : EscapeSite d n) :
    s.shiftedFiveSpine≠t.pureAnchorSpine := by
  intro E
  have F := congrArg (fun L : Pat=>(L.getD 2 ([],0)).2) E
  change (2:ℕ)=1 at F
  omega

private theorem WidthAnchorRun.after_last_two_width_rolls {d n : ℕ} (C : WidthAnchorRun d n)
    (B : EntriesBounded C.site.pre) (et : C.tail=[]) (k : ℕ) :
    ∃ W : WidthAnchorRun d n, EntriesBounded W.site.pre ∧ W.tail=[] ∧
      C.after (k+2)=(W.advance 1).advance 0 := by
  induction k generalizing C with
  | zero=>exact ⟨C,B,et,rfl⟩
  | succ k ih=>
    have E : (C.advance (k+2)).tail=[] := by
      change (C.tail.map _ )=[]
      simp [et]
    exact ih (C.advance (k+2)) (C.advanced_site_bound B (k+2)) E

/-- The exact older site behind a genuine gap-three restart after
at least two empty-width rolls has a shifted-five in its prefix. -/
theorem WidthAnchorRun.empty_restart_shifted_spine {d n : ℕ} (C : WidthAnchorRun d n)
    (B : EntriesBounded C.site.pre) (et : C.tail=[]) (k : ℕ) :
    ∃ W : WidthAnchorRun d n, EntriesBounded W.site.pre ∧ W.tail=[] ∧
      C.after (k+2)=(W.advance 1).advance 0 ∧
      (C.after (k+2)).site.GapThreeCappedAt W.site.v ∧
      (C.after (k+2)).site.h=W.site.v+4 ∧
      (W.advance 1).site.pre=W.site.pre++W.site.shiftedFiveSpine := by
  obtain ⟨W,bw,ew,R⟩ := C.after_last_two_width_rolls B et k
  have z : (W.advance 1).tail=[] := by
    change (W.tail.map _)=[]
    simp [ew]
  have S : W.advance 1=WidthAnchorRun.emptyChart (W.advance 1).site :=
    WidthAnchorRun.same_site_tail rfl z
  have P : (W.advance 1).site.pre=W.site.pre++W.site.shiftedFiveSpine := by
    simp only [WidthAnchorRun.advance,WidthAnchorRun.advancedSite,WidthAnchorRun.input,
      WidthAnchorRun.body,WidthAnchorRun.anchors,WidthAnchorRun.cut,EscapeSite.widthAnchorBody,
      EscapeSite.shiftedFiveSpine,ew,List.length_nil,List.append_nil,templateBlocks,templateBlock,
      templateRows,templateRow,escapeAnchor,List.append_assoc,List.nil_append,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    rfl
  refine ⟨W,bw,ew,R,?_,?_,P⟩
  · rw [R]
    refine ⟨(W.advance 1).site,W.advanced_site_bound bw 1,rfl,?_⟩
    change (W.advance 1).advancedSite 0=
      (WidthAnchorRun.emptyChart (W.advance 1).site).advancedSite 0
    exact congrArg (fun U : WidthAnchorRun d n=>U.advancedSite 0) S
  · rw [R]
    change W.cut+1=W.site.v+4
    simp [WidthAnchorRun.cut,ew,Nat.add_assoc]

def EscapeSite.beforeLastThree {d n : ℕ} (s : EscapeSite d n) : ℕ→EscapeSite d n
  | 0=>s
  | k+1=>(s.advanceAnchor (k+4)).beforeLastThree k

private def highAnchorOffset : ℕ→ℕ
  | 0=>0
  | k+1=>k+5+highAnchorOffset k

private theorem highAnchorOffset_twice (k : ℕ) : 2*highAnchorOffset k=k*(k+9) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [highAnchorOffset,Nat.mul_add,ih]
    ring

theorem EscapeSite.beforeLastThree_v {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    (s.beforeLastThree k).v=s.v+k*(k+9)/2 := by
  have H (s : EscapeSite d n) (k : ℕ) : (s.beforeLastThree k).v=s.v+highAnchorOffset k := by
    induction k generalizing s with
    | zero=>rfl
    | succ k ih =>
      rw [EscapeSite.beforeLastThree,ih,highAnchorOffset]
      change s.v+(k+4)+1+highAnchorOffset k=s.v+(k+5+highAnchorOffset k)
      omega
  rw [H,←highAnchorOffset_twice]
  omega

theorem EscapeSite.beforeLastThree_bounded {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) : EntriesBounded (s.beforeLastThree k).pre := by
  induction k generalizing s with
  | zero=>exact B
  | succ k ih=>exact ih _ (s.advanceAnchor_endBound (k+4) B)

theorem EscapeSite.afterAnchor_last_three {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    s.afterAnchor (k+3)=(((s.beforeLastThree k).advanceAnchor 3).advanceAnchor 2).advanceAnchor 1 := by
  induction k generalizing s with
  | zero=>rfl
  | succ k ih=>exact ih (s.advanceAnchor (k+4))

/-- For a nonminimal anchor choice the earlier cap owner is above
the incoming owner, even though it is below the later active cap. -/
theorem EscapeSite.nonminimal_older_owner_above_incoming {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧
      s.afterAnchor (k+3)=(u.advanceAnchor 2).advanceAnchor 1 ∧
      u.h=s.v+k*(k+9)/2 ∧ s.h<u.h ∧
      u.pre=(s.beforeLastThree k).pre++(s.beforeLastThree k).pureAnchorSpine := by
  let W := s.beforeLastThree k
  let u := W.advanceAnchor 3
  have bw := s.beforeLastThree_bounded B k
  have U : u.h=s.v+k*(k+9)/2 := s.beforeLastThree_v k
  refine ⟨u,W.advanceAnchor_endBound 3 bw,s.afterAnchor_last_three k,U,?_,?_⟩
  · rw [U]
    exact s.hv.trans_le le_self_add
  · simp [u,W,EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,EscapeSite.pureAnchorSpine,
      escapeAnchor,templateBlocks,templateBlock,templateRows,List.append_assoc,Nat.add_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.empty_restart_shifted_spine
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.nonminimal_older_owner_above_incoming
