import LogicUnity.Lanes.AstraA6.ResetSeparation

/-! Through a run of direct marked-packet returns, the remaining active
rows are exactly a translated prefix of the active rows at entry.
A switch starts a new episode. A three-row terminal cap therefore has
its exact front, with the same previous owner, at that earlier entry. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

namespace EscapeSite
variable {d n : ℕ} {s t u : EscapeSite d n}

/-- Translation of just an initial part of an active suffix. -/
def ActivePrefixShift (s t : EscapeSite d n) : Prop :=
  ∃ (k : ℕ) (P : Pat), t.h = s.h+k ∧ P <+: s.activeRows ∧
    t.activeRows = P.map (mapRow (sh s.h k))

theorem ActiveShift.prefixShift (h : s.ActiveShift t) : s.ActivePrefixShift t := by
  obtain ⟨k,e,h⟩ := h
  exact ⟨k,_,e,List.prefix_refl _,h⟩

theorem ActivePrefixShift.refl (s : EscapeSite d n) : s.ActivePrefixShift s :=
  (ActiveShift.refl s).prefixShift

theorem ActivePrefixShift.trans (h₁ : s.ActivePrefixShift t) (h₂ : t.ActivePrefixShift u) :
    s.ActivePrefixShift u := by
  obtain ⟨k,P,th,sub,eq⟩ := h₁
  obtain ⟨l,Q,uh,part,z⟩ := h₂
  have q : Q = (P.map (mapRow (sh s.h k))).take Q.length := by
    rw [←eq]
    exact List.prefix_iff_eq_take.mp part
  let T := P.take Q.length
  refine ⟨k+l,T,by omega,(List.take_prefix ..).trans sub,?_⟩
  rw [z,q,←List.map_take,List.map_map]
  apply List.map_congr_left
  intro r _
  have comp : sh t.h l ∘ sh s.h k = sh s.h (k+l) := by
    funext a
    simp only [Function.comp_apply,sh]
    split_ifs <;> omega
  simp [mapRow,List.map_map,comp]

theorem active_length (s : EscapeSite d n) : s.activeRows.length = s.v-s.h := by
  have := s.size
  have := s.dh
  simp [activeRows]
  omega

theorem ActivePrefixShift.prefix_eq (h : s.ActivePrefixShift t) :
    ∃ k, t.h = s.h+k ∧ t.activeRows =
      (s.activeRows.take (t.v-t.h)).map (mapRow (sh s.h k)) := by
  obtain ⟨k,P,own,pre,eq⟩ := h
  have len : P.length = t.v-t.h := by
    rw [←active_length,eq,List.length_map]
  exact ⟨k,own,by rw [←len,← List.prefix_iff_eq_take.mp pre]; exact eq⟩

private theorem packet_contains_caller (five : Bool) (m : ArchiveMark) (u : EscapeSite d n) :
    u.pre <+: ((fourFrame five).archivePacket u m).pre := by
  change _ <+: ((u.fourCap five).walkPairWord m.word).olderStems m.stems
  rw [olderStems,walkPairWord_rows,fourCap_pre,List.append_assoc,List.append_assoc]
  exact List.prefix_append ..

theorem PacketEnd.prefixShift {five : Bool} (e : PacketEnd five s false t) :
    s.ActivePrefixShift t := by
  obtain ⟨a,m,eq,_,_,keep⟩ := e.caller
  obtain ⟨k,ht,rows⟩ := keep.1
  have sh : s.h = a.h := by rw [eq,ArchiveFrame.archivePacket_h]
  have p : a.pre <+: s.pre := eq ▸ packet_contains_caller five m a
  obtain ⟨L,p⟩ := p
  refine ⟨k,a.activeRows,by omega,?_,by rw [sh]; exact rows⟩
  have b : a.h-1 ≤ a.pre.length := by have := a.hv; have := a.size; omega
  rw [activeRows,activeRows,sh,← p,List.drop_append_of_le_length b]
  exact List.prefix_append ..

/-- The within-episode relation allows direct returns only. -/
def DirectStep (t s : Bool × EscapeSite d n) : Prop :=
  ∃ (five : Bool) (a b : EscapeSite d n), s = (five,a) ∧ t = (five,b) ∧
    PacketEnd five a false b

theorem DirectStep.prefixShift {x y : Bool × EscapeSite d n} (step : DirectStep y x) :
    x.2.ActivePrefixShift y.2 := by
  obtain ⟨f,a,b,rfl,rfl,e⟩ := step
  exact e.prefixShift

theorem direct_path_prefixShift {x y : Bool × EscapeSite d n}
    (path : Relation.ReflTransGen DirectStep y x) :
    x.2.ActivePrefixShift y.2 := by
  induction path with
  | refl => exact .refl _
  | tail _ e ih => exact e.prefixShift.trans ih

/-- The start of the last direct episode is either the original entry
or the target of a switch elsewhere on the actual path. -/
theorem packet_episode {x y : Bool × EscapeSite d n}
    (path : Relation.ReflTransGen PacketStep y x) :
    ∃ z, Relation.ReflTransGen DirectStep y z ∧
      (z = x ∨ ∃ b, PacketStep z b ∧ b.1 = true ∧ z.1 = false ∧
        Relation.ReflTransGen PacketStep b x) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,.refl,.inl rfl⟩
  | head p e ih =>
    obtain ⟨w,route,kind⟩ := ih
    cases p with
    | direct ret =>
      exact ⟨w,.head ⟨_,_,_,rfl,rfl,ret⟩ route,kind⟩
    | switch ep j tail =>
      exact ⟨_,.refl,.inr ⟨_,.switch ep j tail,rfl,rfl,e⟩⟩

private theorem shifted_address_inj (h k : ℕ) : Function.Injective (sh h k) := by
  intro a b eq
  simp only [sh] at eq
  split_ifs at eq <;> omega

private theorem shifted_row_inj (h k : ℕ) : Function.Injective (mapRow (sh h k)) := by
  intro a b eq
  apply Prod.ext
  · exact (List.map_injective_iff.2 (shifted_address_inj h k)) (congrArg Prod.fst eq)
  · simpa only [mapRow] using congrArg Prod.snd eq

theorem cap_active_rows (g : FossilPacketMode) (v : EscapeSite d n) :
    (g.cap v).activeRows = g.front d v.h v.v := by
  rw [activeRows,cap_pre,cap_h,←v.size,Nat.add_sub_cancel,List.drop_left,v.size]

/-- A terminal cap can occur only if its exact prior-owner front already
appeared at the start of the final direct episode. Not just its three
row lengths, but the link and each active address are recovered. -/
theorem ActivePrefixShift.cap_front {g : FossilPacketMode} {v : EscapeSite d n}
    (h : s.ActivePrefixShift (g.cap v)) :
    v.h < s.h ∧ s.activeRows.take 3 = g.front d v.h s.h := by
  have dh := v.dh
  have hv := v.hv
  obtain ⟨k,ht,eq⟩ := h.prefix_eq
  have hh : v.v = s.h+k := by simpa only [cap_h] using ht
  have span : (g.cap v).v-(g.cap v).h = 3 := by simp
  rw [span,cap_active_rows] at eq
  have before : v.h < s.h := by
    by_contra! le
    obtain ⟨r,mem,has⟩ := cap_previous_owner g v
    rw [cap_active_rows,eq] at mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    change v.h ∈ p.1.map (sh s.h k) at has
    obtain ⟨a,_,e⟩ := List.mem_map.mp has
    simp only [sh] at e
    split_ifs at e <;> omega
  refine ⟨before,?_⟩
  have e := g.front_shift dh before k
  rw [←hh,eq] at e
  exact ((List.map_injective_iff.2 (shifted_row_inj s.h k)) e).symm

/-- Some actual release from the final episode supplies the entire retained
front of the full terminal reset. This is the original release for a
direct run or the pure release in the last switch. -/
theorem Reset.episode_origin (h : Reset t s) :
    ∃ (w a v e : EscapeSite d n) (mode : Bool),
      w.FourBound ∧ w.Stage mode false e ∧ a.Release mode v ∧
      v.h = w.h ∧ w.pre <+: v.pre ∧ v.pre <+: e.frozen ∧ v.ActivePrefixShift t := by
  obtain ⟨q,f,x,y,_,rfl,b,rel,_,path,_⟩ := h
  obtain ⟨z,dir,origin⟩ := packet_episode path
  have found : ∃ (w : EscapeSite d n) (mode : Bool),
      w.FourBound ∧ w.Stage mode false z.2 := by
    rcases origin with rfl | ⟨c,step,src,tgt,_⟩
    · obtain ⟨w,mode,_,bw,_,stage⟩ := rel.source b
      exact ⟨w,mode,bw,stage⟩
    cases step with
    | direct ep => simp_all
    | switch ep j tail =>
      exact ⟨_,false,fourBound_of_bound (beforeLastThree_bounded _ ep.gap.2 _),tail⟩
  obtain ⟨w,mode,bw,stage⟩ := found
  obtain ⟨_,_,_,a,v,r,wa,_,vh,ve,shift,_,_,_⟩ := stage.released bw
  have av : a.pre <+: v.pre := by
    obtain ⟨_,_,_,_,_,p,_⟩ := r
    rw [fourCap_pre] at p
    exact (List.prefix_append ..).trans p
  exact ⟨w,a,v,z.2,mode,bw,stage,r,vh,wa.trans av,ve,
    shift.prefixShift.trans (direct_path_prefixShift dir)⟩

theorem active_prefix_of_pre (own : s.h = t.h) (sub : s.pre <+: t.pre) :
    s.activeRows <+: t.activeRows := by
  obtain ⟨P,e⟩ := sub
  have b : s.h-1 ≤ s.pre.length := by have := s.hv; have := s.size; omega
  rw [activeRows,activeRows,←own,←e,List.drop_append_of_le_length b]
  exact List.prefix_append ..

/-- If the original active span of the release was already at least
three, no post-release packet, copy, or mode switch in the earlier
history can manufacture the terminal cap's first three rows. They
must occur in the source of the last release itself. -/
theorem Reset.cap_origin {g : FossilPacketMode} {q : EscapeSite d n}
    (h : Reset (g.cap q) s) :
    ∃ (w a v e : EscapeSite d n) (mode : Bool),
      w.FourBound ∧ w.Stage mode false e ∧ a.Release mode v ∧
      v.h = w.h ∧ w.pre <+: v.pre ∧ q.h < w.h ∧
      v.activeRows.take 3 = g.front d q.h w.h ∧
      (3 ≤ w.v-w.h → w.activeRows.take 3 = g.front d q.h w.h) := by
  obtain ⟨w,a,v,e,mode,bw,stage,r,vh,sub,_,shift⟩ := h.episode_origin
  obtain ⟨old,pre⟩ := shift.cap_front
  rw [vh] at old pre
  refine ⟨w,a,v,e,mode,bw,stage,r,vh,sub,old,pre,?_⟩
  intro bound
  have p := List.prefix_iff_eq_take.mp (active_prefix_of_pre vh.symm sub)
  have le : 3 ≤ w.activeRows.length := by simpa only [active_length] using bound
  rw [p,List.take_take,min_eq_left le,pre]

theorem beforeLastThree_positive {k : ℕ} (pos : 0 < k) (s : EscapeSite d n) :
    ∃ a : EscapeSite d n, s.beforeLastThree k = a.advanceAnchor 4 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨s,rfl⟩
    | succ k => exact ih (Nat.succ_pos k) _

theorem advanceAnchor_four_head (a : EscapeSite d n) :
    (a.advanceAnchor 4).activeRows.take 3 = anchors.front d a.h a.v := by
  simp only [activeRows,advanceAnchor,anchorPrefix,List.append_assoc]
  rw [show a.v-1=a.pre.length by have := a.size; omega,List.drop_left]
  rfl

/-- After a positive pure-side advance, a terminal three-row cap cannot
have the shifted-five front. Its surviving caller address is exactly
the older owner of the final five-row anchor block. -/
theorem Stage.positive_side_cap {q a e : EscapeSite d n} {k : ℕ} {g : FossilPacketMode}
    (pos : 0 < k) (b : (a.beforeLastThree k).FourBound)
    (stage : (a.beforeLastThree k).Stage false false e)
    (path : Relation.ReflTransGen DirectStep (false,g.cap q) (false,e)) :
    g = anchors ∧ ∃ w : EscapeSite d n,
      a.beforeLastThree k = w.advanceAnchor 4 ∧ q.h = w.h := by
  obtain ⟨_,_,_,u,v,r,sub,_,vh,_,shift,_,_,_⟩ := stage.released b
  have mid : u.pre <+: v.pre := by
    obtain ⟨_,_,_,_,_,p,_⟩ := r
    rw [fourCap_pre] at p
    exact (List.prefix_append ..).trans p
  have pp := active_prefix_of_pre vh.symm (sub.trans mid)
  obtain ⟨_,shape⟩ := (shift.prefixShift.trans (direct_path_prefixShift path)).cap_front
  obtain ⟨w,ww⟩ := beforeLastThree_positive pos a
  have len : 3 ≤ (a.beforeLastThree k).activeRows.length := by
    rw [ww,active_length]
    change 3 ≤ w.v+4+1-w.v
    omega
  have eq := List.prefix_iff_eq_take.mp pp
  have take : (a.beforeLastThree k).activeRows.take 3 = v.activeRows.take 3 := by
    rw [eq,List.take_take,min_eq_left len]
  have head : anchors.front d w.h w.v = g.front d q.h w.v := by
    rw [←advanceAnchor_four_head,←ww,take,shape,vh,ww]
    rfl
  cases g with
  | anchors =>
    refine ⟨rfl,w,ww,?_⟩
    simp [front,anchorOnlyBlock,escapeLink] at head
    exact head.1.symm
  | gapThree =>
    have clash := congrArg (fun P : Pat => (P.getD 2 ([],0)).2) head
    change (1:ℕ) = 2 at clash
    omega

/-- Specialize the shape test to a genuine switch, with its original
nonzero side index. The first side index is intentionally excluded. -/
theorem switched_cap_shape {s a e q : EscapeSite d n} {g : FossilPacketMode} {j : ℕ}
    (exit : PacketEnd true s true a) (pos : 0 < j)
    (stage : (a.beforeLastThree (2^(j+2)-4)).Stage false false e)
    (path : Relation.ReflTransGen DirectStep (false,g.cap q) (false,e)) :
    g = anchors ∧ ∃ w : EscapeSite d n,
      a.beforeLastThree (2^(j+2)-4) = w.advanceAnchor 4 ∧ q.h = w.h := by
  have pow : 8 ≤ (2:ℕ)^(j+2) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (show 3 ≤ j+2 by omega)
  exact stage.positive_side_cap (show 0 < 2^(j+2)-4 by omega)
    (fourBound_of_bound (beforeLastThree_bounded _ exit.gap.2 _)) path

end EscapeSite
end LogicUnity.Lanes.AstraA6
