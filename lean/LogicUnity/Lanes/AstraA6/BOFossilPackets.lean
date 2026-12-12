import LogicUnity.Lanes.AstraA6.BOGapThreeCleanTail

/-! A stronger description than mere permitted row shapes: the
actual older archive is a concatenation of complete three-row
packets and their local even tails. A copy never cuts a packet. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

inductive FossilPacketMode
  | anchors
  | gapThree

def FossilPacketMode.front (g : FossilPacketMode) (d a v : ℕ) : Pat :=
  match g with
  | .anchors => anchorOnlyBlock d a v 2
  | .gapThree => [escapeLink d a v,escapeAnchor a v (v+1),escapeRollFive a v (v+1) (v+2)]

@[simp] theorem FossilPacketMode.front_length (g : FossilPacketMode) (d a v : ℕ) :
    (g.front d a v).length=3 := by
  cases g <;> simp [FossilPacketMode.front]

theorem FossilPacketMode.front_shift (g : FossilPacketMode) {d a v : ℕ}
    (da : d+2<a) (av : a<v) (off : ℕ) :
    (g.front d a v).map (mapRow (sh v off))=g.front d a (v+off) := by
  cases g with
  | anchors=>exact anchorOnlyBlock_shift da av off 2
  | gapThree=>
    have L (x : ℕ) (xv : x<v) : sh v off x=x := if_pos xv
    have H (x : ℕ) (xv : v≤x) : sh v off x=x+off := if_neg (not_lt_of_ge xv)
    simp only [FossilPacketMode.front,List.map_cons,List.map_nil,mapRow,escapeLink,escapeAnchor,escapeRollFive,
      L d (by omega),L (d+1) (by omega),L (d+2) (by omega),L a av,
      H v le_rfl,H (v+1) (by omega),H (v+2) (by omega),H (v+2+1) (by omega),
      show v+1+off=v+off+1 by omega,show v+2+off=v+off+2 by omega,
      show v+2+1+off=v+off+2+1 by omega,show v+1+1+off=v+off+1+1 by omega]

theorem TerminalTail.shift_owner {d v k : ℕ} {S : Pat}
    (H : TerminalTail d v S) (dv : d+2<v) : TerminalTail d (v+k) (S.map (mapRow (sh v k))) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨ev,rs⟩ := H r hr
  refine ⟨by simpa only [mapRow,suitable,List.length_map] using ev,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rcases rs b hb with lb|ub
  · exact Or.inl (by rwa [sh,if_pos (lb.trans_lt dv)])
  · exact Or.inr (by rw [sh,if_neg (not_lt_of_ge ub)]; omega)

inductive FossilPackets (g : FossilPacketMode) (d a start : ℕ) : Pat → Prop
  | nil : FossilPackets g d a start []
  | add {S T : Pat} (left : FossilPackets g d a start S)
      (good : TerminalTail d (start+S.length) T) :
      FossilPackets g d a start (S++(g.front d a (start+S.length)++T))

theorem FossilPackets.append {g : FossilPacketMode} {d a start : ℕ} {S T : Pat}
    (left : FossilPackets g d a start S) (right : FossilPackets g d a (start+S.length) T) :
    FossilPackets g d a start (S++T) := by
  induction right with
  | nil=>simpa only [List.append_nil] using left
  | @add U V _ good ih=>
    rw [←List.append_assoc]
    simpa only [List.length_append,Nat.add_assoc] using
      (FossilPackets.add ih (by simpa only [List.length_append,Nat.add_assoc] using good))

private theorem FossilPackets.addCopies {g : FossilPacketMode} {d a start cut : ℕ} {U T : Pat}
    (old : FossilPackets g d a start U) (whereNow : cut=start+U.length)
    (da : d+2<a) (ac : a<cut) (tail : TerminalTail d cut T)
    (pos : 0<(g.front d a cut++T).length) (bd : ∀ r∈g.front d a cut++T,∀ x∈r.1,x≤cut+(g.front d a cut++T).length)
    (m : ℕ) :
    FossilPackets g d a start (U++(suffixLayout cut (g.front d a cut++T) pos bd).blocks cut m) := by
  let Saw := suffixLayout cut (g.front d a cut++T) pos bd
  have h := Saw.blocks_len (show Saw.floor≤cut from le_rfl)
  induction m with
  | zero=>simpa only [Layout.blocks,List.append_nil] using old
  | succ m ih=>
    rw [Layout.blocks,←List.append_assoc]
    change FossilPackets g d a start
      ((U++Saw.blocks cut m)++(g.front d a cut++T).map (mapRow (sh cut (cut+Saw.width*m-cut))))
    rw [Nat.add_sub_cancel_left,List.map_append,g.front_shift da ac]
    have G : start+(U++Saw.blocks cut m).length=cut+Saw.width*m := by
      rw [List.length_append,h m,←Nat.add_assoc,←whereNow]
    exact G ▸ (FossilPackets.add ih (G.symm ▸ tail.shift_owner (da.trans ac)))

def FossilPacketMode.cap (g : FossilPacketMode) {d n : ℕ} (u : EscapeSite d n) : EscapeSite d n :=
  match g with
  | .anchors=>u.advanceAnchor 2
  | .gapThree=>(WidthAnchorRun.emptyChart u).advancedSite 0

@[simp] theorem FossilPacketMode.cap_h (g : FossilPacketMode) {d n : ℕ} (u : EscapeSite d n) :
    (g.cap u).h=u.v := by cases g <;> rfl

theorem FossilPacketMode.cap_pre (g : FossilPacketMode) {d n : ℕ} (u : EscapeSite d n) :
    (g.cap u).pre=u.pre++g.front d u.h u.v := by
  cases g
  · simp only [FossilPacketMode.cap,FossilPacketMode.front,EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,
      anchorOnlyBlock,List.append_assoc]
  · simp only [FossilPacketMode.cap,FossilPacketMode.front,WidthAnchorRun.advancedSite,WidthAnchorRun.input,
      WidthAnchorRun.body,WidthAnchorRun.anchors,WidthAnchorRun.emptyChart,templateBlocks,List.append_nil,
      EscapeSite.widthAnchorBody,templateBlock,templateRows,templateRow,escapeAnchor,List.singleton_append]

def FossilTape (g : FossilPacketMode) (d a : ℕ) (old P : Pat) : Prop :=
  ∃ B, P=old++B ∧ FossilPackets g d a (old.length+1) B

theorem FossilTape.refl (g : FossilPacketMode) (d a : ℕ) (old : Pat) :
    FossilTape g d a old old := ⟨[],by simp,.nil⟩

def fossilOffset (P : Pat) (a m : ℕ) : ℕ := (P.length-(a-1))*(2^(m+1)-1)

theorem FossilPacketMode.exact_archived_copies (g : FossilPacketMode) {d n : ℕ} (u v : EscapeSite d n)
    (T : Pat) (bt : EntriesBounded ((g.cap u).pre++T)) (m : ℕ)
    (owner : (g.cap v).h=(g.cap u).h+fossilOffset ((g.cap u).pre++T) (g.cap u).h m)
    (step : E (((g.cap u).pre++T)++[nodeRow (g.cap u).h (((g.cap u).pre++T).length+1)]) (m+1)=
      some ((g.cap v).pre++T.map (mapRow (sh (g.cap u).h (fossilOffset ((g.cap u).pre++T) (g.cap u).h m))))) :
    ∃ pos bd, v.pre=u.pre++(suffixLayout u.v (g.front d u.h u.v++T) pos bd).blocks u.v (2^(m+1)-1) := by
  let B := g.front d u.h u.v++T
  let r := (2:ℕ)^(m+1)-1
  have Bpos : 0<B.length := by simp [B]
  have e : (g.cap u).pre++T=u.pre++B := by rw [g.cap_pre]; simp only [B,List.append_assoc]
  have W := u.size
  have hB : ∀ z∈B,∀ x∈z.1,x≤u.v+B.length := by
    intro z hz x hx
    have V := bt z (e.symm ▸ List.mem_append_right u.pre hz) x hx
    rw [e,List.length_append] at V
    omega
  let S := suffixLayout u.v B Bpos hB
  have rE : 2^(m+1)=r+1 := by
    have P : 0<(2:ℕ)^(m+1) := by positivity
    omega
  have capEq : ((g.cap u).pre++T).length-((g.cap u).h-1)=B.length := by
    rw [g.cap_h,e,List.length_append]
    omega
  have raw := E_suffix W (by have := u.dh; have := u.hv; omega) Bpos hB ((u.pre++B).length+1) (m+1)
  rw [g.cap_h,e] at step
  have eq := Option.some.inj (step.symm.trans raw)
  change (g.cap v).pre++_ = u.pre++S.blocks u.v (2^(m+1)) at eq
  have common : v.pre<+:u.pre++S.blocks u.v (2^(m+1)) := by
    rw [←eq,g.cap_pre,List.append_assoc]
    exact List.prefix_append ..
  have len : v.pre.length=(u.pre++S.blocks u.v r).length := by
    have vo : v.v=u.v+B.length*r := by
      rw [←g.cap_h v,owner,fossilOffset,capEq,g.cap_h]
    rw [List.length_append,S.blocks_len (show S.floor≤u.v from le_rfl)]
    have V := v.size
    change _=u.pre.length+B.length*r
    omega
  refine ⟨Bpos,hB,?_⟩
  have E := List.prefix_iff_eq_take.mp common
  rw [len,rE,Layout.blocks,←List.append_assoc,List.take_append_of_le_length le_rfl,
    List.take_of_length_le le_rfl] at E
  exact E

theorem FossilPacketMode.replication_preserves_tape (g : FossilPacketMode) {d n : ℕ} (u v : EscapeSite d n)
    (T : Pat) (tail : TerminalTail d (g.cap u).h T)
    (bt : EntriesBounded ((g.cap u).pre++T)) (m : ℕ)
    (owner : (g.cap v).h=(g.cap u).h+fossilOffset ((g.cap u).pre++T) (g.cap u).h m)
    (step : E (((g.cap u).pre++T)++[nodeRow (g.cap u).h (((g.cap u).pre++T).length+1)]) (m+1)=
      some ((g.cap v).pre++T.map (mapRow (sh (g.cap u).h (fossilOffset ((g.cap u).pre++T) (g.cap u).h m))))) {old : Pat}
    (H : FossilTape g d u.h old u.pre) : FossilTape g d u.h old v.pre := by
  obtain ⟨pos,bd,e⟩ := g.exact_archived_copies u v T bt m owner step
  obtain ⟨B,bE,bT⟩ := H
  have V : u.v=old.length+1+B.length := by
    have U := u.size
    rw [bE,List.length_append] at U
    omega
  have K := bT.addCopies V u.dh u.hv (by simpa only [g.cap_h] using tail) pos bd (2^(m+1)-1)
  exact ⟨_,by rw [e,bE,List.append_assoc],K⟩

def EscapeSite.PacketScope {d n : ℕ} (s : EscapeSite d n) (g : FossilPacketMode) (a : ℕ) (old : Pat) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ FossilTape g d a old u.pre ∧ s=g.cap u

theorem packetScope_controlledCopyInvariant {d n : ℕ} (g : FossilPacketMode) (a : ℕ) (old : Pat) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.PacketScope g a old) := by
  intro s cs _ T tail st bd m
  obtain ⟨u,bu,uh,tape,rfl⟩ := cs
  cases g with
  | anchors=>
    obtain ⟨t,bt,⟨v,bv,vh,rfl⟩,ho,vo,cp⟩ :=
      (u.advanceAnchor 2).replicate_anchor_cap_owner_tail ⟨u,bu,uh,rfl⟩ T st bd m
    have H := FossilPacketMode.anchors.replication_preserves_tape u v T tail bd m
      ho cp (uh.symm ▸ tape)
    exact ⟨v.advanceAnchor 2,bt,⟨v,bv,vh,uh ▸ H,rfl⟩,ho,vo,cp⟩
  | gapThree=>
    let c (x : EscapeSite d n) := (WidthAnchorRun.emptyChart x).advancedSite 0
    obtain ⟨t,bt,⟨v,bv,vh,rfl⟩,ho,vo,cp⟩ :=
      (c u).replicate_gap_three_tail ⟨u,bu,uh,rfl⟩ T st bd m
    have H := FossilPacketMode.gapThree.replication_preserves_tape u v T tail bd m
      ho cp (uh.symm ▸ tape)
    exact ⟨c v,bt,⟨v,bv,vh,uh ▸ H,rfl⟩,ho,vo,cp⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.exact_archived_copies
#print axioms LogicUnity.Lanes.AstraA6.packetScope_controlledCopyInvariant
