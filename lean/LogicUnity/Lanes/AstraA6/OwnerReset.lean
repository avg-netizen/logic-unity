import LogicUnity.Lanes.AstraA6.MarkedDescent

/-! The part of a site strictly below the owner can never be lost
during a release and the ensuing packet descent. A return freezes at
least the whole previous caller there, including across a gap switch. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite
variable {s u v t : EscapeSite d n} {five side : Bool} {k : ℕ}
    {x y : Bool × EscapeSite d n}

def frozen (u : EscapeSite d n) := u.pre.take (u.h-1)

theorem frozen_length (u : EscapeSite d n) : u.frozen.length + 1 = u.h := by
  rw [frozen,List.length_take]
  have := u.hv
  have := u.dh
  have := u.size
  omega

private theorem packet_prefix (five : Bool) (u : EscapeSite d n) (m : ArchiveMark) :
    u.pre <+: ((fourFrame five).archivePacket u m).pre := by
  change _ <+: ((u.fourCap five).walkPairWord m.word).olderStems m.stems
  rw [olderStems,walkPairWord_rows,fourCap_pre,List.append_assoc,List.append_assoc]
  exact List.prefix_append ..

private theorem tape_prefix (five : Bool) (u : EscapeSite d n) (xs : List ArchiveMark) :
    u.pre <+: ((fourFrame five).archiveTape u xs).pre := by
  induction xs using List.reverseRecOn with
  | nil => exact List.prefix_refl _
  | append_singleton xs m ih =>
    rw [ArchiveFrame.archiveTape_snoc]
    exact ih.trans (packet_prefix ..)

private theorem cap_frozen (e : AfterCap five s false t) (b : EntriesBounded s.pre) :
    s.pre <+: t.frozen ∧ s.v+3 ≤ t.h := by
  cases e with
  | returned h =>
    obtain ⟨v,_,keep,_,p,_,_,lt⟩ := h.last b (.refl _)
    have := keep.2.1.length_le
    have := s.size
    have := v.size
    exact ⟨keep.2.1.trans p,by omega⟩

private theorem blank_frozen (p : BlankTail five u k s side t)
    (b : EntriesBounded s.pre) (a : u.Kept s) (last : side = false) :
    u.pre <+: t.frozen ∧ u.v+3 ≤ t.h := by
  induction p with
  | gap => contradiction
  | @done v w e =>
    obtain ⟨sub,lt⟩ := cap_frozen e b
    have := a.2.1.length_le
    have := u.size
    exact ⟨a.2.1.trans sub,by have := v.size; omega⟩
  | pop _ _ _ _ bv av _ ih => exact ih bv av last

private theorem drain_frozen {z : MixedArchiveIndex}
    (p : FourDrain five u.Kept s z side t) (b : EntriesBounded s.pre) (a : u.Kept s) :
    if side then u.pre <+: t.pre else u.pre <+: t.frozen ∧ u.v+3 ≤ t.h := by
  induction p with
  | push _ _ bv av _ ih | pop _ _ _ _ bv av _ ih => exact ih bv av
  | @finish v w path =>
    obtain ⟨_,h⟩ := path
    obtain ⟨sub,lt⟩ := blank_frozen h b (.refl _) rfl
    have := a.2.1.length_le
    have := u.size
    exact ⟨a.2.1.trans sub,by have := v.size; omega⟩
  | gap path =>
    exact a.2.1.trans ((tape_prefix ..).trans (path.carries
      ((fourFrame five).archiveTape_bound _ _ b)))

theorem PacketEnd.caller (e : PacketEnd five s side t) :
    ∃ (u : EscapeSite d n) (m : ArchiveMark), s = (fourFrame five).archivePacket u m ∧
      (if side then u.pre <+: t.pre else u.pre <+: t.frozen ∧ u.v+3 ≤ t.h ∧ u.Kept t) := by
  cases e with
  | @blank v t side p out =>
    obtain ⟨u,_,_,_,eq,_,bv,kv,_⟩ := p
    refine ⟨u,⟨[],0⟩,eq,?_⟩
    cases side
    · obtain ⟨sub,lt⟩ := cap_frozen out bv
      have := kv.2.1.length_le
      have := u.size
      have := v.size
      cases out with
      | returned h =>
        exact ⟨kv.2.1.trans sub,by omega,kv.trans (h.leaf bv v.kept_copy (.refl _)).2⟩
    · cases out with
      | gap =>
        rw [if_pos rfl,cap_pre]
        exact kv.2.1.trans (List.prefix_append ..)
      | returned h =>
        obtain ⟨_,_,_,_,path⟩ := h
        exact path.carries bv (Kept.refl _) (fun _ p => kv.2.1.trans p.2.1)
  | marked _ _ eq h =>
    refine ⟨_,_,eq,?_⟩
    have leaf := h.leaf.2
    obtain ⟨_,_,_,_,b,k,_,_,endpt⟩ := h
    have H := drain_frozen endpt b k
    split at H <;> simp_all only [↓reduceIte,Bool.false_eq_true,and_self]

private theorem before_prefix (u : EscapeSite d n) (k : ℕ) :
    u.pre <+: (u.beforeLastThree k).pre := by
  induction k generalizing u with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    apply List.IsPrefix.trans _ (ih (u.advanceAnchor (k+4)))
    simp only [advanceAnchor,anchorPrefix,List.append_assoc]
    exact List.prefix_append ..

/-- In either mode the new frozen prefix includes the entire caller
below the removed packet. At a switch the margin grows to fourteen. -/
theorem PacketStep.frozen_caller (h : PacketStep y x) :
    ∃ (u : EscapeSite d n) (m : ArchiveMark), x.2 = (fourFrame x.1).archivePacket u m ∧
      u.pre <+: y.2.frozen ∧ u.v + (if x.1 = y.1 then 3 else 14) ≤ y.2.h ∧
      (x.1 = y.1 → u.Kept y.2) := by
  cases h with
  | direct e =>
    obtain ⟨u,m,eq,sub,le,keep⟩ := e.caller
    exact ⟨u,m,eq,sub,by simpa using le,fun _ => keep⟩
  | @switch s a t e j tail =>
    obtain ⟨u,m,eq,p⟩ := e.caller
    change u.pre <+: a.pre at p
    let w := a.beforeLastThree (2^(j+2)-4)
    have sub : u.pre <+: w.pre := p.trans (before_prefix ..)
    have b := fourBound_of_bound (a.beforeLastThree_bounded e.gap.2 (2^(j+2)-4))
    obtain ⟨_,_,_,q,le,_⟩ := (Released.direct tail).boundary b
    have := sub.length_le
    have := u.size
    have := w.size
    change w.v+14 ≤ t.h at le
    exact ⟨u,m,eq,sub.trans q,by simp; omega,by simp⟩

theorem PacketStep.frozen (h : PacketStep y x) :
    x.2.frozen <+: y.2.frozen ∧ x.2.h + 4 ≤ y.2.h ∧
      (x.1 = y.1 → x.2.h + (y.2.v-y.2.h) + 3 ≤ y.2.h) := by
  obtain ⟨u,m,eq,p,le,keep⟩ := h.frozen_caller
  have own : x.2.h = u.h := by rw [eq,ArchiveFrame.archivePacket_h]
  have := u.hv
  have := u.size
  refine ⟨List.IsPrefix.trans ?_ p,by split at le <;> omega,?_⟩
  · have q := packet_prefix x.1 u m
    rw [← eq] at q
    exact List.prefix_of_prefix_length_le (List.take_prefix ..) q
      (by have := x.2.frozen_length; omega)
  · intro mode
    rw [(keep mode).span]
    rw [if_pos mode] at le
    omega

theorem frozen_path (p : Relation.ReflTransGen PacketStep y x) :
    x.2.frozen <+: y.2.frozen := by
  induction p with
  | refl => exact List.prefix_refl _
  | tail _ e ih => exact e.frozen.1.trans ih

/-- A complete reset starts with a seven-row request and ends at
an anchor with no remaining packet in its final mode. A gap may
occur at release or later during the packet descent. -/
def Reset (t s : EscapeSite d n) : Prop :=
  ∃ (u : EscapeSite d n) (five : Bool) (x y : Bool × EscapeSite d n),
    s = u.seven five ∧ t = y.2 ∧ u.FourBound ∧ u.Released five x.2 ∧
    Backing x.1 x.2 ∧ Relation.ReflTransGen PacketStep y x ∧ ¬ HasPacket y.1 y.2

/-- The rows before the last seven. This cut makes sense at every
site, even when the next seven-row request has not been established. -/
def core (s : EscapeSite d n) : Pat := s.pre.take (s.v-8)

theorem core_seven (u : EscapeSite d n) (five : Bool) :
    (u.seven five).core = u.pre := by
  obtain ⟨pre,_,size,_⟩ := u.seven_shape five
  rw [core,pre,size,List.append_assoc,show u.v+7-8 = u.pre.length by have := u.size; omega,
    List.take_left]

private theorem terminal_margin (p : Relation.ReflTransGen PacketStep y x)
    (start : Backing x.1 x.2) (stop : ¬ HasPacket y.1 y.2) :
    x.2.h + 4 ≤ y.2.h := by
  obtain ⟨z,e,q⟩ := (Relation.ReflTransGen.cases_head p).resolve_left (by
    intro eq
    subst x
    obtain ⟨a,b,eq⟩ := start
    exact stop ⟨a,⟨[],0⟩,b,eq⟩)
  have := (frozen_path q).length_le
  have := x.2.frozen_length
  have := z.2.frozen_length
  have := e.frozen.2.1
  omega

/-- The actual release, including the entire bare exit and all
blank copies, lies before the last seven rows of the terminal site.
The source may be the shifted request before a gap switch. -/
theorem Reset.archive (h : Reset t s) :
    ∃ (a v : EscapeSite d n) (mode : Bool),
      a.Release mode v ∧ EntriesBounded a.pre ∧ s.core <+: a.pre ∧ s.v ≤ a.v ∧
      v.pre <+: t.frozen ∧ v.pre <+: t.core ∧ a.v+4 ≤ v.v ∧ v.v+7 ≤ t.h := by
  obtain ⟨u,five,x,y,rfl,rfl,b,r,start,path,stop⟩ := h
  obtain ⟨w,mode,pre,bw,_,st⟩ := r.source b
  have data : ∃ (a v : EscapeSite d n), a.Release mode v ∧ EntriesBounded a.pre ∧ w.pre <+: a.pre ∧
      w.v+7 ≤ a.v ∧ v.pre <+: x.2.frozen ∧ v.v+3 ≤ x.2.h := by
    cases st with
    | @through a v _ _ outlet release out =>
      obtain ⟨a',ba,_,wa,size,eq⟩ := outlet.four bw
      obtain rfl := fourCap_injective mode eq
      obtain ⟨pv,lt⟩ := cap_frozen (AfterCap.returned out) release.bound
      exact ⟨_,_,release,ba,wa,size,pv,lt⟩
  obtain ⟨a,v,release,ba,wa,len,vx,margin⟩ := data
  have p : v.pre <+: y.2.frozen := vx.trans (frozen_path path)
  have dist := terminal_margin path start stop
  have sub : (a.fourCap mode).pre <+: v.pre := by
    obtain ⟨_,_,_,_,_,p,_⟩ := release
    exact p
  have av : (a.fourCap mode).v = a.v+4 := by cases mode <;> rfl
  have := (a.fourCap mode).size
  have := sub.length_le
  have := v.size
  have := y.2.hv
  refine ⟨a,v,mode,release,ba,by rw [core_seven]; exact pre.trans wa,?_,p,?_,by omega,by omega⟩
  · have := pre.length_le
    have := u.size
    have := w.size
    rw [(u.seven_shape five).2.2.1]
    omega
  · apply List.prefix_of_prefix_length_le (p.trans (List.take_prefix ..)) (List.take_prefix ..)
    rw [List.length_take]
    have := y.2.size
    omega

theorem Reset.growth (h : Reset t s) :
    s.core <+: t.core ∧ s.v+11 ≤ t.h ∧ s.v+12 ≤ t.v := by
  obtain ⟨a,v,mode,r,_,q,lt,_,p,le,dist⟩ := h.archive
  have sub : a.pre <+: v.pre := by
    obtain ⟨_,_,_,_,_,sub,_⟩ := r
    rw [fourCap_pre] at sub
    exact (List.prefix_append ..).trans sub
  have := t.hv
  exact ⟨q.trans (sub.trans p),by omega,by omega⟩

theorem reset_path_growth (path : Relation.TransGen Reset t s) :
    s.core <+: t.core ∧ s.v+11 ≤ t.h := by
  induction path with
  | single h => exact ⟨h.growth.1,h.growth.2.1⟩
  | tail _ e ih => exact ⟨e.growth.1.trans ih.1,by have := e.growth.2.2; omega⟩

/-- The first release remains literally visible after every later
complete reset, however many marks, copies and switches intervened. -/
theorem reset_chain (path : Relation.TransGen Reset t s) :
    ∃ (a v : EscapeSite d n) (mode : Bool),
      a.Release mode v ∧ EntriesBounded a.pre ∧ s.core <+: a.pre ∧ s.v ≤ a.v ∧
      v.pre <+: t.core ∧ a.v+4 ≤ v.v ∧ v.v+7 ≤ t.h := by
  cases path with
  | single h =>
    obtain ⟨a,v,m,r,ba,p,lt,_,q,le,dist⟩ := h.archive
    exact ⟨a,v,m,r,ba,p,lt,q,le,dist⟩
  | @tail b c q h =>
    obtain ⟨a,v,m,r,ba,p,lt,_,sub,le,dist⟩ := h.archive
    obtain ⟨keep,grow⟩ := reset_path_growth q
    exact ⟨a,v,m,r,ba,p,lt,sub.trans keep,le,by have := b.hv; omega⟩

/-- An ancestor can be read with its actual copy multiplicities.
The complete mixed tape followed by the chosen blank run is still
present without translation, even after its active copy was drained. -/
theorem reset_chain_history (path : Relation.TransGen Reset t s) :
    ∃ (a : EscapeSite d n) (mode : Bool) (w : List ℕ) (k j : ℕ)
      (ss ts : List ArchiveMark), let F := fourFrame mode
      let b := F.archiveTape a (ss ++ ts)
      let v := F.archiveTape b (List.replicate (2^(j+1)-1) ⟨[],0⟩)
      s.core <+: a.pre ∧ s.v ≤ a.v ∧ w ≠ [] ∧ 0 < k ∧
      ArchiveStemRun w k ss ∧ ArchiveOuterRun w ts ∧
      (a.fourCap mode).BareExit (b.fourCap mode) ∧
      E ((b.fourCap mode).olderStemCut 0) (j+1) = some (v.fourCap mode).pre ∧
      v.pre <+: t.core ∧ v.v+7 ≤ t.h := by
  obtain ⟨a,v,mode,r,ba,p,lt,q,_,dist⟩ := reset_chain path
  obtain ⟨z,j,ex,_,_,_,_,_,cp,_⟩ := r
  let F := fourFrame mode
  obtain ⟨w,k,ss,ts,ne,pos,stem,outer,rfl⟩ := F.bareExit_history a ba ex
  let b := F.archiveTape a (ss ++ ts)
  let c := F.archiveTape b (List.replicate (2^(j+1)-1) ⟨[],0⟩)
  have copy := F.archiveTape_exact_copy b (F.archiveTape_bound _ _ ba) [] 0 j
  simp only [walkPairWord_nil,olderStems,fixedStemRows,List.append_nil] at copy
  have e : (v.fourCap mode).pre = (c.fourCap mode).pre := Option.some.inj (cp.symm.trans copy)
  obtain rfl : v = c := (fourCap_pre_inj e).2
  exact ⟨a,mode,w,k,j,ss,ts,p,lt,ne,pos,stem,outer,ex,cp,q,dist⟩

theorem BackStep.packet {x y : Bool × EscapeSite d n} (h : BackStep y x) :
    PacketStep y x := by
  cases h with
  | direct p e => exact .direct (.blank p e)
  | switch p e j tail => exact .switch (.blank p e) j tail

theorem PacketLeaf.reset (h : PacketLeaf y) :
    ∃ (u : EscapeSite d n) (five : Bool), SevenRequest five u ∧ Reset y.2 (u.seven five) := by
  obtain ⟨stop,z,⟨_,x,⟨u,five,q,r⟩,start,backs⟩,path⟩ := h
  have tail : Relation.ReflTransGen PacketStep z x := by
    clear r start
    induction backs with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail e.packet
  exact ⟨u,five,q,u,five,x,y,rfl,rfl,q.bound.1,r,start,path.trans tail,stop⟩

theorem Reset.forward (h : Reset t s) (r : anchors.Ranked s) : anchors.Ranked t := by
  obtain ⟨u,five,x,y,rfl,rfl,b,e,_,p,stop⟩ := h
  exact (rank_iff_packet_leaves x).mp ((seven_iff_released b five).mp r _ e) y p stop

/-- At every bounded seven-row source the full reset relation
accounts for all rank obligations, independently of BO reachability. -/
theorem rank_iff_resets (b : u.FourBound) (five : Bool) :
    anchors.Ranked (u.seven five) ↔ ∀ t, Reset t (u.seven five) → anchors.Ranked t := by
  refine ⟨fun r _ e => e.forward r,fun all => ?_⟩
  apply (seven_iff_released b five).mpr
  intro t r
  obtain ⟨_,mode,_,bw,_,st⟩ := r.source b
  apply (rank_iff_packet_leaves (mode,t)).mpr
  exact fun y p stop => all y.2 ⟨u,five,(mode,t),y,rfl,rfl,b,r,st.backing bw,p,stop⟩

end EscapeSite

open EscapeSite in
theorem bo_rank_iff_resets :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} {five : Bool} (u t : EscapeSite d n), SevenRequest five u →
        Reset t (u.seven five) → anchors.Ranked t := by
  rw [bo_rank_iff_seven]
  constructor
  · exact fun all _ _ _ u _ q h => h.forward (all _ q)
  · exact fun all _ _ _ u q => (rank_iff_resets q.bound.1 _).mpr (fun t => all u t q)

end LogicUnity.Lanes.AstraA6
