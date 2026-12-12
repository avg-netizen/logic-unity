import LogicUnity.Lanes.AstraA6.ArchiveDescent

/-! Nonminimal choices at an exposed gap-three packet. The owner-relative
suffix has a literal translation law through a complete run. Count suitable
rows in this suffix first, then its length. This controls arbitrary positive
choices until the first unexposed archive. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

variable {d n : ℕ}

namespace EscapeSite

def activeRows (s : EscapeSite d n) : Pat := s.pre.drop (s.h-1)

def ActiveShift (s t : EscapeSite d n) : Prop :=
  ∃ k, t.h = s.h+k ∧ t.activeRows = s.activeRows.map (mapRow (sh s.h k))

theorem ActiveShift.refl (s : EscapeSite d n) : s.ActiveShift s := by
  refine ⟨0,rfl,?_⟩
  have E : mapRow (sh s.h 0) = id := by
    have H : sh s.h 0 = id := by funext x; simp [sh]
    funext z
    simp [mapRow,H]
  simp [E]

theorem activeShift_copy (s : EscapeSite d n) : CopyInvariant s.ActiveShift := by
  rintro x ⟨k,hk,ak⟩ bx T st bt m
  obtain ⟨y,by',hy,vy,eq⟩ := x.replicate_older_tail bx T st bt m
  refine ⟨y,by',?_,hy,vy,eq⟩
  let P := x.pre ++ T
  let U := P.take (x.h-1)
  let S := P.drop (x.h-1)
  let r := (2:ℕ)^(m+1)-1
  let off := S.length*r
  have Woff : off = (P.length-(x.h-1))*(2^(m+1)-1) := by simp [off,S,r]
  have dh := x.dh
  have hv := x.hv
  have len := x.size
  have hp : x.h-1 ≤ x.pre.length := by omega
  have Pn : x.h ≤ P.length := by simp [P]; omega
  have Ulen : U.length+1=x.h := by simp [U,min_eq_left (by omega : x.h-1≤P.length)]; omega
  have uS : U++S=P := List.take_append_drop _ _
  have sC : S=x.activeRows++T := List.drop_append_of_le_length hp
  have bn : 0<S.length := by simp [S]; omega
  have bd : ∀ z∈S, ∀ a∈z.1, a≤x.h+S.length := by
    intro z hz a ha
    have H := bt z (List.mem_of_mem_drop hz) a ha
    change a≤P.length+1 at H
    have L := congrArg List.length uS
    simp only [List.length_append] at L
    omega
  let L := suffixLayout x.h S bn bd
  let D := L.blocks x.h r
  have dLen : D.length=off := L.blocks_len le_rfl _
  have re : r+1=2^(m+1) := by
    have : 0<(2:ℕ)^(m+1) := by positivity
    dsimp [r]; omega
  have E := E_suffix Ulen (by omega : 3≤x.h) bn bd (P.length+1) (m+1)
  rw [uS,←re,Layout.blocks,←List.append_assoc] at E
  change _ = some ((U++D)++S.map (mapRow (sh x.h (x.h+S.length*r-x.h)))) at E
  rw [Nat.add_sub_cancel_left] at E
  change _ = some ((U++D)++S.map (mapRow (sh x.h off))) at E
  rw [show S.map (mapRow (sh x.h off)) = x.activeRows.map (mapRow (sh x.h off)) ++
      T.map (mapRow (sh x.h off)) by rw [sC,List.map_append],←List.append_assoc] at E
  have hy' : y.h=x.h+off := by rw [Woff]; exact hy
  have ey : Raw.E (P++[nodeRow x.h (P.length+1)]) (m+1) = some (y.pre++T.map (mapRow (sh x.h off))) := by
    rw [Woff]; exact eq
  have py := List.append_cancel_right (Option.some.inj (ey.symm.trans E))
  have ay : y.activeRows=x.activeRows.map (mapRow (sh x.h off)) := by
    rw [activeRows,py,show y.h-1=(U++D).length by rw [List.length_append]; omega,
      List.drop_left]
  refine ⟨k+off,by omega,?_⟩
  have C : sh x.h off ∘ sh s.h k = sh s.h (k+off) := by
    funext a
    simp only [Function.comp_apply,sh]
    split_ifs <;> omega
  rw [ay,ak,List.map_map]
  apply List.map_congr_left
  intro z _
  simp [mapRow,List.map_map,C]

end EscapeSite

namespace FossilPacketMode

/-- Every invariant of the underlying site survives the whole pure run. -/
theorem Peel.lift_base {g : FossilPacketMode} {k : ℕ} {u t : EscapeSite d n}
    (path : g.Peel k (g.pushRun u k) t) (B : EntriesBounded u.pre)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I) (A : I u) :
    EntriesBounded t.pre ∧ I t := by
  induction k generalizing I t u with
  | zero =>
    change u = t at path
    exact path ▸ ⟨B,A⟩
  | succ k ih =>
    have cut {s t : EscapeSite d n} (q : g.Peel (k+1) s t) :
        ∃ z, g.Peel k s z ∧ z.PacketPop g t := by
      clear path ih
      induction k generalizing s with
      | zero => obtain ⟨x,p,e⟩ := q; change x=t at e; exact ⟨s,rfl,e ▸ p⟩
      | succ k ih =>
        obtain ⟨x,p,q⟩ := q
        obtain ⟨z,r,b⟩ := ih q
        exact ⟨z,⟨x,p,r⟩,b⟩
    obtain ⟨z,q,p⟩ := cut path
    have hpush (i : ℕ) : g.pushRun u (i+1) = g.pushRun (g.push u) i := by
      induction i with
      | zero => rfl
      | succ i h => exact congrArg g.push h
    rw [hpush] at q
    obtain ⟨_,⟨x,bx,ix,rfl⟩⟩ := ih q (g.push_bound u B) (g.framed_copy C) ⟨u,B,A,rfl⟩
    exact p.base bx C ix

theorem Peel.activeShift {g : FossilPacketMode} {k : ℕ} {u t : EscapeSite d n}
    (path : g.Peel k (g.pushRun u k) t) (B : EntriesBounded u.pre) :
    u.ActiveShift t :=
  (path.lift_base B u.activeShift_copy (.refl u)).2

end FossilPacketMode

namespace EscapeSite

def activeSuitable (s : EscapeSite d n) : ℕ :=
  s.activeRows.countP (fun z => suitable z.1)

theorem ActiveShift.count {s t : EscapeSite d n} (h : s.ActiveShift t) :
    t.activeSuitable = s.activeSuitable := by
  obtain ⟨k,_,e⟩ := h
  simp [activeSuitable,e,List.countP_map,Function.comp_def,mapRow,suitable]

theorem activeRows_push (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.push u).activeRows = u.activeRows ++ g.front d u.h u.v := by
  change (g.cap u).pre.drop (u.h-1) = _
  rw [g.cap_pre,List.drop_append_of_le_length (by have := u.hv; have := u.size; omega)]
  rfl

theorem activeSuitable_push (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.push u).activeSuitable = u.activeSuitable + (match g with | .anchors => 0 | .gapThree => 1) := by
  rw [activeSuitable,activeRows_push,List.countP_append]
  cases g <;> simp [activeSuitable,FossilPacketMode.front,anchorOnlyBlock,templateBlocks,
    templateBlock,templateRows,escapeLink,escapeRollFive,escapeAnchor,suitable]

end EscapeSite

open FossilPacketMode

theorem FossilPackets.anchor_no_suitable {a b : ℕ} {S : Pat}
    (P : FossilPackets .anchors d a b S) : S.countP (fun z => suitable z.1) = 0 := by
  induction P with
  | nil => rfl
  | @add U T _ tail ih =>
    have zero : T.countP (fun z => suitable z.1) = 0 :=
      List.countP_eq_zero.mpr (fun z h => by simp [(tail z h).1])
    rw [List.countP_append,List.countP_append,ih,zero]
    simp [front,anchorOnlyBlock,templateBlocks,templateBlock,templateRows,
      escapeLink,suitable]

namespace EscapeSite

/-- A full nonminimal branch. The bare choice and the subsequent
pure removals are quantified at their actual sites. -/
def SideExit (s : EscapeSite d n) (j : ℕ) (t : EscapeSite d n) : Prop :=
  let W := s.beforeLastThree (2^(j+2)-4)
  let u := W.advanceAnchor 3
  ∃ (v : EscapeSite d n) (S : Pat) (m : ℕ),
    EntriesBounded v.pre ∧ (anchors.cap u).BareExit (anchors.cap v) ∧
    v.h = u.h ∧ v.pre = u.pre ++ S ∧ FossilPackets .anchors d u.h u.v S ∧
    anchors.Peel (2^(m+1)-1) (anchors.pushRun v (2^(m+1)-1)) t

theorem SideExit.shape {s t : EscapeSite d n} {j : ℕ} (H : s.SideExit j t) :
    let W := s.beforeLastThree (2^(j+2)-4)
    EntriesBounded t.pre ∧ t.activeSuitable = 0 ∧
    ∃ (S : Pat) (off : ℕ), FossilPackets .anchors d W.v (W.v+4) S ∧
      t.h = W.v+off ∧ t.activeRows =
        (anchorOnlyBlock d W.h W.v 3 ++ S).map (mapRow (sh W.v off)) ∧
      t.v-t.h = 4+S.length := by
  let W := s.beforeLastThree (2^(j+2)-4)
  let u := W.advanceAnchor 3
  obtain ⟨v,S,m,bv,_,hv,pv,ps,path⟩ := H
  obtain ⟨bt,span⟩ := pushRun_endpoint path bv
  have act : v.activeRows = anchorOnlyBlock d W.h W.v 3 ++ S := by
    have pre : v.pre = W.pre ++ (anchorOnlyBlock d W.h W.v 3 ++ S) := by
      rw [pv]
      simp only [W,advanceAnchor,anchorPrefix,anchorOnlyBlock,List.append_assoc]
    change v.h = W.v at hv
    rw [activeRows,pre,hv,←W.size,Nat.add_sub_cancel,List.drop_left,W.size]
  have zero : v.activeSuitable = 0 := by
    rw [activeSuitable,act,List.countP_append,ps.anchor_no_suitable]
    simp [anchorOnlyBlock,templateBlocks,templateBlock,templateRows,escapeLink,suitable]
  have shift := path.activeShift bv
  obtain ⟨off,h,a⟩ := shift
  have z := (path.activeShift bv).count.trans zero
  change v.h = W.v at hv
  rw [act,hv] at a
  refine ⟨bt,z,S,off,ps,h.trans (by rw [hv]),a,?_⟩
  have L := v.size
  rw [pv,List.length_append] at L
  change u.pre.length + S.length + 1 = v.v at L
  have U : u.pre.length + 1 = W.v + 4 := u.size
  omega

theorem nonminimal_rank_iff_cap (s : EscapeSite d n) (j : ℕ) :
    (∃ p b, E (s.pattern []) (j+2) = some p ∧ HasRankRaw p b) ↔
      anchors.Ranked (anchors.cap ((s.beforeLastThree (2^(j+2)-4)).advanceAnchor 3)) := by
  have four : 4 ≤ (2:ℕ)^(j+2) := by
    rw [pow_add]
    have w : 0<(2:ℕ)^j := by positivity
    norm_num
    omega
  have eq := s.afterAnchor_last_three (2^(j+2)-4)
  rw [show 2^(j+2)-4+3 = 2^(j+2)-1 by omega] at eq
  have step := s.return_anchor (j+2)
  rw [eq] at step
  obtain ⟨p,ep,mv⟩ := Option.bind_eq_some_iff.mp step
  constructor
  · rintro ⟨q,b,e,r⟩
    obtain rfl := Option.some.inj (ep.symm.trans e)
    exact ⟨b,(moves_rank_iff mv).mp r⟩
  · rintro ⟨b,r⟩
    exact ⟨p,b,ep,(moves_rank_iff mv).mpr r⟩

/-- The prefix below a three-anchor spine and its predecessor survive
every older-owner copy, even when the copy includes an arbitrary tail. -/
theorem anchorPrefix_copy (k a : ℕ) (old : Pat) :
    CopyInvariant (fun s : EscapeSite d n => s.AnchorCapPrefix k a old) := by
  intro s A _ T st bd m
  obtain ⟨t,bt,cap,ho,vo,cp⟩ := s.replicate_anchor_cap_owner_tail A.1 T st bd m
  have e := s.older_copy_preserves_prefix T bd A.2.1 cp
  have aT : old.length < t.h := by rw [ho]; have := A.2.1; omega
  have fit : old.length ≤ t.pre.length := by have := t.hv; have := t.size; omega
  rw [List.take_append_of_le_length fit,←List.prefix_iff_eq_take.mp A.2.2] at e
  exact ⟨t,bt,⟨cap,aT,List.prefix_iff_eq_take.mpr e.symm⟩,ho,vo,cp⟩

/-- After eliminating the entire anchor archive, each nonminimal
choice reduces to a single four-row spine. Its predecessor
and the literal prefix preceding the original spine are fixed. -/
theorem sideRanks_of_spines (s : EscapeSite d n) (B : EntriesBounded s.pre)
    (spines : ∀ j : ℕ, let W := s.beforeLastThree (2^(j+2)-4)
                       ∀ v : EscapeSite d n, EntriesBounded v.pre → v.h = W.h →
                         W.pre <+: v.pre → anchors.Ranked (v.advanceAnchor 3)) :
    gapThree.SideRanks s := by
  intro j
  rw [s.nonminimal_rank_iff_cap]
  let W := s.beforeLastThree (2^(j+2)-4)
  have bw : EntriesBounded W.pre := s.beforeLastThree_bounded B _
  have pre : W.pre <+: (W.advanceAnchor 3).pre := by
    simp only [advanceAnchor,anchorPrefix,List.append_assoc]
    exact List.prefix_append ..
  refine anchors_cap_rank_of_archive (anchorPrefix_copy 3 W.h W.pre) ?_ _ (W.advanceAnchor_endBound 3 bw)
    ⟨⟨W,bw,rfl,rfl⟩,show W.pre.length < W.v by have := W.size; omega,pre⟩
  rintro _ _ ⟨⟨v,bv,hv,rfl⟩,fit,sub⟩
  change W.pre.length < v.v at fit
  have size : W.pre.length ≤ v.pre.length := by have := v.size; omega
  rw [List.prefix_iff_eq_take,show (v.advanceAnchor 3).pre =
       v.pre ++ anchorOnlyBlock d v.h v.v 3 by
         simp only [advanceAnchor,anchorPrefix,anchorOnlyBlock,List.append_assoc],
       List.take_append_of_le_length size] at sub
  exact spines j v bv hv (List.prefix_iff_eq_take.mpr sub)

/-- Both the marked archive and the side choices are eliminated.
It suffices to rank the caller's copy orbit and the four-row anchor
spines over extensions of that orbit. -/
theorem gap_cap_rank_of_spines (u : EscapeSite d n) (B : EntriesBounded u.pre)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I) (A : I u)
    (base : ∀ v, EntriesBounded v.pre → I v → anchors.Ranked v)
    (spines : ∀ v, EntriesBounded v.pre → I v → ∀ a : EscapeSite d n,
      EntriesBounded a.pre → v.pre <+: a.pre → anchors.Ranked (a.advanceAnchor 3)) :
    gapThree.Ranked (gapThree.cap u) := by
  have high (s : EscapeSite d n) (k : ℕ) : s.pre <+: (s.beforeLastThree k).pre := by
    induction k generalizing s with
    | zero => exact List.prefix_refl _
    | succ k ih =>
      apply List.IsPrefix.trans _ (ih (s.advanceAnchor (k+4)))
      simp only [advanceAnchor,anchorPrefix,List.append_assoc]
      exact List.prefix_append ..
  have frame (v : EscapeSite d n) : v.pre <+: (gapThree.cap v).pre := by
    rw [cap_pre]
    exact List.prefix_append ..
  have tape (v : EscapeSite d n) (ys : List ArchiveMark) :
      v.pre <+: (gapThree.archiveTape v ys).pre := by
    induction ys using List.reverseRecOn with
    | nil => exact List.prefix_refl _
    | append_singleton ys m ih =>
      rw [archiveTape_snoc]
      apply ih.trans
      let a := gapThree.archiveTape v ys
      change a.pre <+: ((gapThree.cap a).walkPairWord m.word).olderStems m.stems
      apply (frame a).trans
      rw [olderStems,walkPairWord_rows,List.append_assoc]
      exact List.prefix_append ..
  have sides (v : EscapeSite d n) (bv : EntriesBounded v.pre) (iv : I v)
      (s : EscapeSite d n) (bs : EntriesBounded s.pre) (sub : v.pre <+: s.pre) :
      gapThree.SideRanks s := by
    apply s.sideRanks_of_spines bs
    intro j W a ba _ ha
    exact spines v bv iv a ba (sub.trans ((high s (2^(j+2)-4)).trans ha))
  refine (ranked_split .gapThree _).mpr
    ⟨sides u B A _ (gapThree.push_bound u B) (frame u),
     gapThree.anchor_cap_rank_of_archive C base ?_ u B A⟩
  intro v bv iv ys
  exact sides v bv iv _ (gapThree.archiveTape_bound v ys bv) (tape v ys)

theorem nonminimal_rank_iff (s : EscapeSite d n) (B : EntriesBounded s.pre) (j : ℕ) :
    (∃ p b, E (s.pattern []) (j+2) = some p ∧ HasRankRaw p b) ↔
      ∀ t, s.SideExit j t → anchors.Ranked t := by
  let W := s.beforeLastThree (2^(j+2)-4)
  let u := W.advanceAnchor 3
  have bw : EntriesBounded W.pre := s.beforeLastThree_bounded B _
  have bu : EntriesBounded u.pre := W.advanceAnchor_endBound 3 bw
  rw [s.nonminimal_rank_iff_cap]
  constructor
  · rintro h t ⟨v,_,m,bv,exit,_,_,_,path⟩
    have b : EntriesBounded (anchors.cap u).pre := anchors.push_bound u bu
    have rz := ((anchors.cap u).anchor_continuation_rank_iff_bareExit b).mp h _ exit
    exact ((anchors.cap_rank_iff_remainders v bv).mp rz m).1 t path
  · intro all
    apply (anchors.anchor_cap_rank_iff u bu).mpr
    intro z exit
    let I := packetScope_controlledCopyInvariant (d:=d) (n:=n) anchors u.h u.pre
    have b : EntriesBounded (anchors.cap u).pre := anchors.push_bound u bu
    obtain ⟨v,bv,hv,⟨S,pre,ps⟩,rfl⟩ :=
      exit.preserves_controlled b I ⟨u,bu,rfl,FossilTape.refl _ _ _ _,rfl⟩
    rw [u.size] at ps
    refine ⟨v,S,bv,rfl,hv,pre,ps,?_,?_⟩
    · intro k t path
      rw [(pushRun_endpoint path bv).2,hv]
      have L := v.size
      rw [pre,List.length_append] at L
      have := u.size
      have := u.hv
      omega
    · intro m
      exact ⟨fun t path => all t ⟨v,S,m,bv,exit,hv,pre,ps,path⟩,fun _ _ _ _ => trivial⟩

end EscapeSite

namespace FossilPacketMode

/-- An anchor continuation can expose a packet of either mode. A
gap-three continuation can always take its minimal child or a full
nonminimal branch, even at a site without an exposed packet. -/
inductive ChoiceStep : FossilPacketMode × EscapeSite d n → FossilPacketMode × EscapeSite d n → Prop
  | pop {g : FossilPacketMode} {u t : EscapeSite d n} (b : EntriesBounded u.pre)
      (p : (g.push u).PacketPop g t) : ChoiceStep (g,t) (.anchors,g.push u)
  | first {s : EscapeSite d n} (b : EntriesBounded s.pre) :
      ChoiceStep (.anchors,s) (.gapThree,s)
  | side {s t : EscapeSite d n} {j : ℕ} (b : EntriesBounded s.pre) (p : s.SideExit j t) :
      ChoiceStep (.anchors,t) (.gapThree,s)

def budget : FossilPacketMode → ℕ
  | .anchors => 0
  | .gapThree => 1

def choiceMeasure (x : FossilPacketMode × EscapeSite d n) : ℕ × ℕ :=
  (x.2.activeSuitable + x.1.budget, x.2.v-x.2.h)

theorem ChoiceStep.decreases {x y : FossilPacketMode × EscapeSite d n} (p : ChoiceStep y x) :
    Prod.Lex (· < ·) (· < ·) (choiceMeasure y) (choiceMeasure x) := by
  cases p with
  | @pop g u t b p =>
    have h := (p.base b u.activeShift_copy (.refl u)).2.count
    have span := p.span (g.push_bound u b)
    simp only [choiceMeasure,h,EscapeSite.activeSuitable_push,budget,Nat.add_zero]
    cases g <;> exact Prod.Lex.right _ (by omega)
  | first _ => exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  | side _ p => exact Prod.Lex.left _ _ (by simp [budget,p.shape.2.1])

theorem choiceStep_wf : WellFounded (@ChoiceStep d n) := by
  exact Subrelation.wf (fun p => ChoiceStep.decreases p)
    (InvImage.wf choiceMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

/-- A nonminimal choice can occur at most once in a run of these
steps. Every later state has anchor mode and no active suitable rows. -/
theorem after_side {s t : EscapeSite d n} {j : ℕ} (exit : s.SideExit j t)
    {g : FossilPacketMode} {u : EscapeSite d n}
    (path : Relation.ReflTransGen ChoiceStep (g,u) (.anchors,t)) :
    g = .anchors ∧ u.activeSuitable = 0 := by
  have mono {x y : FossilPacketMode × EscapeSite d n}
      (q : Relation.ReflTransGen ChoiceStep y x) :
      (choiceMeasure y).1 ≤ (choiceMeasure x).1 := by
    induction q with
    | refl => exact le_rfl
    | tail _ e ih =>
      apply ih.trans
      have h := e.decreases
      rcases Prod.lex_def.mp h with lt | ⟨eq,_⟩
      · exact lt.le
      · exact eq.le
  have H := mono path
  cases g <;> simp [choiceMeasure,budget,exit.shape.2.1] at H ⊢
  exact H

theorem ChoiceStep.bounded {x y : FossilPacketMode × EscapeSite d n} (p : ChoiceStep y x) :
    EntriesBounded y.2.pre := by
  cases p with
  | @pop g u t b p => exact (p.base b u.activeShift_copy (.refl u)).1
  | first b => exact b
  | side _ p => exact p.shape.1

theorem ChoiceStep.ranked {x y : FossilPacketMode × EscapeSite d n} (p : ChoiceStep y x)
    (r : x.1.Ranked x.2) : y.1.Ranked y.2 := by
  cases p with
  | @pop g u t b p => exact (g.push_rank_iff u b).mp r t p
  | first _ => exact ((ranked_split .gapThree _).mp r).2
  | @side s t j b p =>
    have side : gapThree.SideRanks s := ((ranked_split .gapThree _).mp r).1
    exact (s.nonminimal_rank_iff b j).mp (side j) t p

def Exposed (s : EscapeSite d n) : Prop :=
  ∃ (g : FossilPacketMode) (u : EscapeSite d n), EntriesBounded u.pre ∧ s = g.push u

/-- Stop only at anchor obligations without a certified pure packet.
The path is written with the smaller state on the left. There is no
hypothesis on the ranks of any nonminimal children. -/
theorem ranked_iff_boundary (g : FossilPacketMode) (s : EscapeSite d n)
    (b : EntriesBounded s.pre) :
    g.Ranked s ↔ ∀ t, Relation.ReflTransGen ChoiceStep (.anchors,t) (g,s) →
      ¬ Exposed t → anchors.Ranked t := by
  constructor
  · intro r t path _
    have desc {x y : FossilPacketMode × EscapeSite d n} (q : Relation.ReflTransGen ChoiceStep y x)
        (rx : x.1.Ranked x.2) : y.1.Ranked y.2 := by
      induction q with
      | refl => exact rx
      | tail _ e ih => exact ih (e.ranked rx)
    exact desc path r
  · have suff (x : FossilPacketMode × EscapeSite d n) :
        EntriesBounded x.2.pre →
        (∀ t, Relation.ReflTransGen ChoiceStep (.anchors,t) x →
          ¬ Exposed t → anchors.Ranked t) → x.1.Ranked x.2 := by
      induction x using choiceStep_wf.induction with
      | h x ih =>
        intro bx endpt
        have next {y} (e : ChoiceStep y x) : y.1.Ranked y.2 :=
          ih y e e.bounded (fun t q => endpt t (q.tail e))
        obtain ⟨g,a⟩ := x
        cases g with
        | anchors =>
          by_cases h : Exposed a
          · obtain ⟨f,u,bu,rfl⟩ := h
            exact (f.push_rank_iff u bu).mpr (fun t p => next (.pop bu p))
          · exact endpt a .refl h
        | gapThree =>
          apply (ranked_split .gapThree a).mpr
          refine ⟨?_,next (.first bx)⟩
          intro j
          exact (a.nonminimal_rank_iff bx j).mpr (fun t p => next (.side bx p))
    exact suff (g,s) b

end FossilPacketMode
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.sideRanks_of_spines
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.after_side
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.SideExit.shape
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.nonminimal_rank_iff
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.choiceStep_wf
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.ranked_iff_boundary
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.gap_cap_rank_of_spines
