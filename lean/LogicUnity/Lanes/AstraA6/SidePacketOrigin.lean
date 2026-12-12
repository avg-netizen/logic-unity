import LogicUnity.Lanes.AstraA6.TerminalEpisode

/-! Keep the origins of the caller and all still-unpeeled packets.
A cap-shaped front cannot be newly assembled out of a short caller
and subsequently appended pure packets. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6 BlockAmplification
open FossilPacketMode

variable {d n : ℕ}

namespace EscapeSite

/-- Carry the copy invariant of the caller beneath the remaining framed
packets, instead of forgetting the caller when recording their count. -/
def FramedCaller (g : FossilPacketMode) (u : EscapeSite d n) :
    ℕ → EscapeSite d n → Prop
  | 0 => u.Kept
  | k+1 => g.Framed (FramedCaller g u k)

theorem framedCaller_copy (g : FossilPacketMode) (u : EscapeSite d n) (k : ℕ) :
    CopyInvariant (FramedCaller g u k) := by
  induction k with
  | zero => exact u.kept_copy
  | succ k ih => exact g.framed_copy ih

theorem push_run_framedCaller (g : FossilPacketMode) (u : EscapeSite d n)
    (b : EntriesBounded u.pre) (k : ℕ) :
    FramedCaller g u k (g.pushRun u k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact ⟨_,g.pushRun_bound u b k,ih,rfl⟩

theorem FramedCaller.origin {g : FossilPacketMode} {u t : EscapeSite d n} {k : ℕ}
    (h : FramedCaller g u k t) :
    ∃ v, u.Kept v ∧ t = g.pushRun v k := by
  induction k generalizing t with
  | zero => exact ⟨t,h,rfl⟩
  | succ k ih =>
    obtain ⟨a,_,h₀,rfl⟩ := h
    obtain ⟨v,kv,rfl⟩ := ih h₀
    exact ⟨v,kv,rfl⟩

theorem Peel.keeps_framedCaller {g : FossilPacketMode} {u s t : EscapeSite d n}
    {i k : ℕ} (h : g.Peel i s t) (le : i ≤ k) (b : EntriesBounded s.pre)
    (frames : FramedCaller g u k s) :
    EntriesBounded t.pre ∧ FramedCaller g u (k-i) t := by
  induction i generalizing k s with
  | zero =>
    change s = t at h
    subst t
    exact ⟨b,frames⟩
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,ba,orig,rfl⟩ := frames
      obtain ⟨q,p,tail⟩ := h
      obtain ⟨bq,pq⟩ := p.base ba (framedCaller_copy g u k) orig
      simpa only [Nat.succ_sub_succ_eq_sub] using (ih tail (by omega) bq pq)

/-- Exact provenance for an interrupted as well as a completed pure run. -/
theorem PartialRun.framed_origin {g : FossilPacketMode} {u t : EscapeSite d n}
    (path : g.PartialRun u t) (b : EntriesBounded u.pre) :
    ∃ (m i : ℕ) (v : EscapeSite d n), i ≤ 2^(m+1)-1 ∧
      EntriesBounded t.pre ∧ u.Kept v ∧ t = g.pushRun v (2^(m+1)-1-i) := by
  obtain ⟨m,i,le,h⟩ := path
  obtain ⟨bt,fr⟩ := Peel.keeps_framedCaller h le
    (g.pushRun_bound u b _) (push_run_framedCaller g u b _)
  obtain ⟨v,keep,eq⟩ := fr.origin
  exact ⟨m,i,v,le,bt,keep,eq⟩

theorem push_activeRows (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.push u).activeRows = u.activeRows ++ g.front d u.h u.v := by
  change (g.cap u).pre.drop (u.h-1) = u.pre.drop (u.h-1) ++ _
  rw [g.cap_pre,List.drop_append_of_le_length (by have := u.size; have := u.hv; omega)]

/-- The cap front consists of one link of step three and then two
non-link rows. An actual older owner is part of the property. -/
def CapFront (g : FossilPacketMode) (q : ℕ) (s : EscapeSite d n) : Prop :=
  d+2 < q ∧ q < s.h ∧ s.activeRows.take 3 = g.front d q s.h

theorem cap_front_self (g : FossilPacketMode) (s : EscapeSite d n) :
    CapFront g s.h (g.cap s) := by
  refine ⟨s.dh,by simpa only [cap_h] using s.hv,?_⟩
  rw [cap_active_rows,cap_h,List.take_of_length_le (by simp)]

/-- For a first appended link owned by the current site, a short
caller cannot become a three-row cap with a strictly older owner. -/
theorem capFront_before_link {g : FossilPacketMode} {q h v : ℕ}
    {A F : Pat} (old : q < h)
    (shape : (A ++ escapeLink d h v :: F).take 3 = g.front d q h) :
    3 ≤ A.length ∧ A.take 3 = g.front d q h := by
  by_cases length : 3 ≤ A.length
  · exact ⟨length,(List.take_append_of_le_length length).symm.trans shape⟩
  · exfalso
    cases A with
    | nil =>
      have clashes := congrArg (fun P : Pat => P.head?) shape
      cases g <;> simp [front,anchorOnlyBlock,templateBlocks,templateBlock,
        templateRows,escapeLink] at clashes <;> omega
    | cons a A =>
      cases A with
      | nil =>
        have clash := congrArg (fun P : Pat => ((P.getD 1 ([],0)).2)) shape
        cases g <;> simp [front,anchorOnlyBlock,templateBlocks,templateBlock,
          templateRows,escapeLink,escapeAnchor,escapeRollFive] at clash
      | cons b A =>
        cases A with
        | nil =>
          have clash := congrArg (fun P : Pat => ((P.getD 2 ([],0)).2)) shape
          cases g <;> simp [front,anchorOnlyBlock,templateBlocks,templateBlock,
            templateRows,escapeLink,escapeAnchor,escapeRollFive] at clash
        | cons c A => simp at length

theorem CapFront.before_push {g f : FossilPacketMode} {q : ℕ} {u : EscapeSite d n}
    (h : CapFront g q (f.push u)) :
    CapFront g q u := by
  obtain ⟨dh,lt,shape⟩ := h
  rw [push_activeRows] at shape
  have shapeF :
      ∃ F : Pat, f.front d u.h u.v = escapeLink d u.h u.v :: F := by
    cases f <;> exact ⟨_,rfl⟩
  obtain ⟨F,e⟩ := shapeF
  rw [e] at shape
  exact ⟨dh,lt,(capFront_before_link lt shape).2⟩

theorem CapFront.before_pushRun {g f : FossilPacketMode} {q k : ℕ} {u : EscapeSite d n}
    (h : CapFront g q (f.pushRun u k)) :
    CapFront g q u := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.before_push


private theorem shift_rows_inj (h k : ℕ) : Function.Injective (mapRow (sh h k)) := by
  have a : Function.Injective (sh h k) := by
    intro x y e
    simp only [sh] at e
    split_ifs at e <;> omega
  intro x y eq
  apply Prod.ext
  · exact (List.map_injective_iff.2 a) (congrArg Prod.fst eq)
  · simpa only [mapRow] using congrArg Prod.snd eq

/-- Provenance for a cap front, even if its surrounding site has more
than three active rows and so is not itself a cap site. -/
theorem CapFront.of_prefixShift {g : FossilPacketMode} {q : ℕ} {s t : EscapeSite d n}
    (h : CapFront g q t) (shift : s.ActivePrefixShift t) : CapFront g q s := by
  obtain ⟨dq,qt,frontEq⟩ := h
  obtain ⟨k,ht,rows⟩ := shift.prefix_eq
  have wide : 3 ≤ t.v-t.h := by
    have e := congrArg List.length frontEq
    rw [List.length_take,active_length,g.front_length] at e
    omega
  have eq : (s.activeRows.take 3).map (mapRow (sh s.h k)) = g.front d q t.h := by
    rw [rows,←List.map_take,List.take_take,min_eq_left wide] at frontEq
    exact frontEq
  have first : ∃ r ∈ g.front d q t.h, q ∈ r.1 := by
    refine ⟨escapeLink d q t.h,?_,by simp [escapeLink]⟩
    cases g <;> simp [front,anchorOnlyBlock]
  obtain ⟨r,hr,qr⟩ := first
  rw [←eq] at hr
  obtain ⟨r₀,_,rfl⟩ := List.mem_map.mp hr
  change q ∈ r₀.1.map (sh s.h k) at qr
  obtain ⟨a,_,e⟩ := List.mem_map.mp qr
  have qs : q < s.h := by
    simp only [sh] at e
    split_ifs at e <;> omega
  have fe := g.front_shift dq qs k
  rw [←ht] at fe
  exact ⟨dq,qs,((List.map_injective_iff.2 (shift_rows_inj s.h k)) (fe.trans eq.symm)).symm⟩

theorem CapFront.before_partialRun {g f : FossilPacketMode} {q : ℕ} {u t : EscapeSite d n}
    (path : f.PartialRun u t) (b : EntriesBounded u.pre) (h : CapFront g q t) :
    CapFront g q u := by
  obtain ⟨_,_,v,_,_,keep,rfl⟩ := PartialRun.framed_origin path b
  exact h.before_pushRun.of_prefixShift keep.1.prefixShift

theorem archiveFrame_active {g : ArchiveFrame} (u : EscapeSite d n) (m : ArchiveMark) :
    ∃ F : Pat, (g.archivePacket u m).activeRows = u.activeRows ++ g.front d u.h u.v ++ F := by
  have lo : u.h-1 ≤ u.pre.length := by have := u.hv; have := u.size; omega
  change ∃ F : Pat, (((g.cap u).walkPairWord m.word).olderStems m.stems).drop (u.h-1) =
    u.activeRows ++ g.front d u.h u.v ++ F
  rw [olderStems,walkPairWord_rows,g.cap_pre]
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length lo]
  refine ⟨mixedPairRows d (g.cap u).h (g.cap u).v m.word ++
    fixedStemRows [d,d+1,d+2,((g.cap u).walkPairWord m.word).h] 3
      ((g.cap u).walkPairWord m.word).v m.stems,?_⟩
  rfl

theorem CapFront.before_framePacket {g : FossilPacketMode} {f : ArchiveFrame}
    {q : ℕ} {u : EscapeSite d n}
    (head : ∀ a v, ∃ tail : Pat, f.front d a v = escapeLink d a v :: tail)
    (m : ArchiveMark) (h : CapFront g q (f.archivePacket u m)) : CapFront g q u := by
  obtain ⟨F,e⟩ := archiveFrame_active (g:=f) u m
  obtain ⟨dq,lt,shape⟩ := h
  rw [ArchiveFrame.archivePacket_h] at lt shape
  rw [e,List.append_assoc] at shape
  obtain ⟨tail,he⟩ := head u.h u.v
  rw [he,List.cons_append] at shape
  exact ⟨dq,lt,(capFront_before_link lt shape).2⟩

theorem CapFront.before_frameTape {g : FossilPacketMode} {f : ArchiveFrame} {q : ℕ}
    {u : EscapeSite d n} {ms : List ArchiveMark}
    (head : ∀ a v, ∃ tail : Pat, f.front d a v = escapeLink d a v :: tail)
    (h : CapFront g q (f.archiveTape u ms)) : CapFront g q u := by
  induction ms using List.reverseRecOn with
  | nil => exact h
  | append_singleton ms m ih =>
    rw [f.archiveTape_snoc] at h
    exact ih (h.before_framePacket head m)

private theorem fossil_front_link (f : FossilPacketMode) (a v : ℕ) :
    ∃ tail : Pat, f.frame.front d a v = escapeLink d a v :: tail := by
  cases f <;> exact ⟨_,rfl⟩

private theorem four_front_link (five : Bool) (a v : ℕ) :
    ∃ tail : Pat, (fourFrame five).front d a v = escapeLink d a v :: tail := by
  cases five <;> exact ⟨_,rfl⟩

theorem CapFront.before_archiveTape {g f : FossilPacketMode} {q : ℕ}
    {u : EscapeSite d n} {ms : List ArchiveMark}
    (h : CapFront g q (f.archiveTape u ms)) : CapFront g q u :=
  h.before_frameTape (fossil_front_link f)

theorem CapFront.unique {g f : FossilPacketMode} {q r : ℕ} {s : EscapeSite d n}
    (a : CapFront g q s) (b : CapFront f r s) : g = f ∧ q = r := by
  have e := a.2.2.symm.trans b.2.2
  cases g <;> cases f
  · refine ⟨rfl,?_⟩
    simpa [front,anchorOnlyBlock,escapeLink] using (List.cons.inj e).1
  · have clash := congrArg (fun P : Pat => (P.getD 2 ([],0)).2) e
    change (1 : ℕ) = 2 at clash
    omega
  · have clash := congrArg (fun P : Pat => (P.getD 2 ([],0)).2) e
    change (2 : ℕ) = 1 at clash
    omega
  · refine ⟨rfl,?_⟩
    simpa [front,escapeLink] using (List.cons.inj e).1

/-- An explicit gap branch may create a cap; ordinary archives and
partial returns can only carry an already active front. -/
def CapBorn (g : FossilPacketMode) (q : ℕ) (t : EscapeSite d n) : Prop :=
  ∃ v, t = gapThree.cap v ∧ g = gapThree ∧ q = v.h

theorem Drain.side_front {packet g : FossilPacketMode}
    {I : EscapeSite d n → Prop} {u t : EscapeSite d n} {x : MixedArchiveIndex} {side : Bool}
    (run : packet.Drain I u x side t) (b : EntriesBounded u.pre) (here : I u)
    (flag : side = true) (front : CapFront g q t) :
    ∃ v, I v ∧ CapFront g q v := by
  induction run with
  | push _ _ bv hv _ ih | pop _ _ _ _ bv hv _ ih => exact ih bv hv flag front
  | finish _ => contradiction
  | @side u t xs _ path =>
    exact ⟨u,here,(front.before_partialRun path (packet.archiveTape_bound u xs b)).before_archiveTape⟩

theorem AfterCap.side_front {five : Bool} {u t : EscapeSite d n} {g : FossilPacketMode}
    (path : AfterCap five u true t) (b : EntriesBounded u.pre) (front : CapFront g q t) :
    CapFront g q u ∨ CapBorn g q t := by
  cases path with
  | gap _ =>
    obtain ⟨a,c⟩ := front.unique (cap_front_self gapThree u)
    exact Or.inr ⟨u,rfl,a,c⟩
  | returned out =>
    obtain ⟨_,_,_,_,run⟩ := out
    obtain ⟨v,keep,shape⟩ := Drain.side_front run b (.refl _) rfl front
    exact Or.inl (shape.of_prefixShift keep.1.prefixShift)

theorem BlankTail.side_front {five side : Bool} {u s t : EscapeSite d n}
    {g : FossilPacketMode} {k : ℕ}
    (run : BlankTail five u k s side t) (b : EntriesBounded s.pre) (keep : u.Kept s)
    (flag : side = true) (front : CapFront g q t) :
    CapFront g q u ∨ CapBorn g q t := by
  induction run with
  | @gap j s t h =>
    have bound : EntriesBounded (blanks five s j).pre :=
      (fourFrame five).archiveTape_bound s _ b
    rcases AfterCap.side_front h bound front with p | born
    · exact Or.inl ((p.before_frameTape (four_front_link five)).of_prefixShift keep.1.prefixShift)
    · exact Or.inr born
  | done _ => contradiction
  | pop _ _ _ _ bv kv _ ih => exact ih bv kv flag front

theorem BlankRun.side_front {five : Bool} {u t : EscapeSite d n}
    {g : FossilPacketMode} (run : BlankRun five u true t) (b : EntriesBounded u.pre)
    (front : CapFront g q t) : CapFront g q u ∨ CapBorn g q t := by
  obtain ⟨k,h⟩ := run
  exact BlankTail.side_front h b (.refl _) rfl front

theorem FourDrain.side_front {five side : Bool} {I : EscapeSite d n → Prop}
    {u t : EscapeSite d n} {g : FossilPacketMode} {x : MixedArchiveIndex}
    (run : FourDrain five I u x side t) (b : EntriesBounded u.pre) (here : I u)
    (flag : side = true) (front : CapFront g q t) :
    (∃ v, I v ∧ CapFront g q v) ∨ CapBorn g q t := by
  induction run with
  | push _ _ bv hv _ ih | pop _ _ _ _ bv hv _ ih => exact ih bv hv flag front
  | finish _ => contradiction
  | @gap u t xs path =>
    rcases BlankRun.side_front path ((fourFrame five).archiveTape_bound u xs b) front with p | born
    · exact Or.inl ⟨u,here,p.before_frameTape (four_front_link five)⟩
    · exact Or.inr born

/-- Provenance of a cap-shaped front on an actual side packet. -/
theorem PacketEnd.side_front {five : Bool} {s t : EscapeSite d n} {g : FossilPacketMode}
    (endpt : PacketEnd five s true t) (shape : CapFront g q t) :
    ∃ (u : EscapeSite d n) (m : ArchiveMark), s = (fourFrame five).archivePacket u m ∧
      (CapFront g q u ∨ CapBorn g q t) := by
  cases endpt with
  | blank p out =>
    obtain ⟨u,_,_,_,eq,_,bv,kv,_⟩ := p
    refine ⟨u,⟨[],0⟩,eq,?_⟩
    rcases AfterCap.side_front out bv shape with front | born
    · exact Or.inl (front.of_prefixShift kv.1.prefixShift)
    · exact Or.inr born
  | marked _ _ eq ret =>
    obtain ⟨_,_,_,_,bv,kv,_,_,path⟩ := ret
    refine ⟨_,_,eq,?_⟩
    rcases FourDrain.side_front path bv kv rfl shape with ⟨v,keep,f⟩ | born
    · exact Or.inl (f.of_prefixShift keep.1.prefixShift)
    · exact Or.inr born



/-- A short side cannot retain even one unpeeled pure packet. -/
theorem PartialRun.short_kept {g : FossilPacketMode} {u t : EscapeSite d n}
    (path : g.PartialRun u t) (b : EntriesBounded u.pre) (short : t.v-t.h < 3) :
    u.Kept t := by
  obtain ⟨m,i,v,_,_,keep,eq⟩ := PartialRun.framed_origin path b
  have zero : 2^(m+1)-1-i = 0 := by
    rw [eq,g.pushRun_v,g.pushRun_h] at short
    have := v.hv
    omega
  rw [eq,zero]
  exact keep

theorem archiveFrame_empty_of_short (g : ArchiveFrame) (width : 3 ≤ g.width)
    (u : EscapeSite d n) {xs : List ArchiveMark}
    (short : (g.archiveTape u xs).v-(g.archiveTape u xs).h < 3) : xs = [] := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs m _ =>
    exfalso
    rw [g.archiveTape_snoc,ArchiveFrame.archivePacket_v,ArchiveFrame.archivePacket_h] at short
    have := (g.archiveTape u xs).hv
    omega

theorem Drain.short_side {packet : FossilPacketMode}
    {I : EscapeSite d n → Prop} {u t : EscapeSite d n} {x : MixedArchiveIndex} {side : Bool}
    (run : packet.Drain I u x side t) (b : EntriesBounded u.pre) (here : I u)
    (flag : side = true) (short : t.v-t.h < 3) :
    ∃ v, I v ∧ v.Kept t := by
  induction run with
  | push _ _ bv hv _ ih | pop _ _ _ _ bv hv _ ih => exact ih bv hv flag short
  | finish _ => contradiction
  | @side u t xs _ path =>
    have keep := PartialRun.short_kept path (packet.archiveTape_bound u xs b) short
    have oldShort : (packet.archiveTape u xs).v-(packet.archiveTape u xs).h < 3 :=
      keep.span ▸ short
    have no : xs = [] := archiveFrame_empty_of_short packet.frame (by cases packet <;> decide) u oldShort
    subst xs
    exact ⟨u,here,keep⟩

theorem AfterCap.short_side {five : Bool} {u t : EscapeSite d n}
    (path : AfterCap five u true t) (b : EntriesBounded u.pre) (short : t.v-t.h < 3) :
    u.Kept t := by
  cases path with
  | gap _ => simp at short
  | returned out =>
    obtain ⟨_,_,_,_,run⟩ := out
    obtain ⟨v,ku,kt⟩ := Drain.short_side run b (.refl _) rfl short
    exact ku.trans kt

theorem BlankTail.short_side {five side : Bool} {u s t : EscapeSite d n} {k : ℕ}
    (run : BlankTail five u k s side t) (b : EntriesBounded s.pre) (keep : u.Kept s)
    (flag : side = true) (short : t.v-t.h < 3) : u.Kept t := by
  induction run with
  | @gap j s t h =>
    have bound : EntriesBounded (blanks five s j).pre :=
      (fourFrame five).archiveTape_bound s _ b
    have kt := AfterCap.short_side h bound short
    have oldShort : (blanks five s j).v-(blanks five s j).h < 3 := kt.span ▸ short
    have none : List.replicate j (ArchiveMark.mk [] 0) = [] :=
      archiveFrame_empty_of_short (fourFrame five) (by cases five <;> decide) s oldShort
    have zero : j=0 := by simpa using congrArg List.length none
    subst j
    exact keep.trans kt
  | done _ => contradiction
  | pop _ _ _ _ bv kv _ ih => exact ih bv kv flag short

theorem FourDrain.short_side {five side : Bool} {I : EscapeSite d n → Prop}
    {u t : EscapeSite d n} {x : MixedArchiveIndex}
    (run : FourDrain five I u x side t) (b : EntriesBounded u.pre) (here : I u)
    (flag : side = true) (short : t.v-t.h < 3) :
    ∃ v, I v ∧ v.Kept t := by
  induction run with
  | push _ _ bv hv _ ih | pop _ _ _ _ bv hv _ ih => exact ih bv hv flag short
  | finish _ => contradiction
  | @gap u t xs path =>
    obtain ⟨_,r⟩ := path
    have a := (fourFrame five).archiveTape_bound u xs b
    have keep := BlankTail.short_side r a (.refl _) rfl short
    have oldShort : ((fourFrame five).archiveTape u xs).v -
        ((fourFrame five).archiveTape u xs).h < 3 := keep.span ▸ short
    have none := archiveFrame_empty_of_short (fourFrame five) (by cases five <;> decide) u oldShort
    subst xs
    exact ⟨u,here,keep⟩

/-- The actual short lateral exit, if present, is a translated bare caller.
There is no new gap cap and no live archive or pure packet in its span. -/
theorem PacketEnd.short_side {five : Bool} {s t : EscapeSite d n}
    (endpt : PacketEnd five s true t) (short : t.v-t.h < 3) :
    ∃ (u : EscapeSite d n) (m : ArchiveMark), s = (fourFrame five).archivePacket u m ∧
      u.Kept t := by
  cases endpt with
  | blank p out =>
    obtain ⟨u,_,_,_,eq,_,bv,kv,_⟩ := p
    exact ⟨u,⟨[],0⟩,eq,kv.trans (AfterCap.short_side out bv short)⟩
  | marked _ _ eq ret =>
    obtain ⟨_,_,_,_,bv,kv,_,_,path⟩ := ret
    obtain ⟨v,keep,kt⟩ := FourDrain.short_side path bv kv rfl short
    exact ⟨_,_,eq,keep.trans kt⟩

/-- A pure release and its subsequent direct episode cannot change
the inherited three-row front when its source already has three rows. -/
theorem Stage.inherited_front {w e t : EscapeSite d n} {g : FossilPacketMode}
    {mode b₁ b₂ : Bool} (stage : w.Stage mode false e) (b : w.FourBound)
    (path : Relation.ReflTransGen DirectStep (b₂,t) (b₁,e))
    (wide : 3 ≤ w.v-w.h) (front : CapFront g q t) : CapFront g q w := by
  obtain ⟨_,_,_,a,v,r,sub,_,hv,_,shift,_,_,_⟩ := stage.released b
  have av : a.pre <+: v.pre := by
    obtain ⟨_,_,_,_,_,p,_⟩ := r
    rw [fourCap_pre] at p
    exact (List.prefix_append ..).trans p
  have pres := active_prefix_of_pre hv.symm (sub.trans av)
  have eq := List.prefix_iff_eq_take.mp pres
  have wide' : 3 ≤ w.activeRows.length := by simpa only [active_length] using wide
  have old := front.of_prefixShift (shift.prefixShift.trans (direct_path_prefixShift path))
  obtain ⟨dq,lt,shape⟩ := old
  rw [hv] at lt shape
  refine ⟨dq,lt,?_⟩
  rw [eq,List.take_take,min_eq_left wide',shape]

/-- The zero-side escape has no extra ordinary anchor advance. If its
front is at least three rows long, the terminal cap is inherited from
the source packet or created by an explicit gap, not by the tape drain. -/
theorem switched_zero_cap_provenance {s a e q : EscapeSite d n} {g : FossilPacketMode}
    (exit : PacketEnd true s true a)
    (stage : (a.beforeLastThree (2^(0+2)-4)).Stage false false e)
    (path : Relation.ReflTransGen DirectStep (false,g.cap q) (false,e)) :
    ∃ (u : EscapeSite d n) (m : ArchiveMark),
      s = (fourFrame true).archivePacket u m ∧
        ((a.v-a.h < 3 ∧ u.Kept a) ∨ CapFront g q.h u ∨ CapBorn g q.h a) := by
  by_cases wide : 3 ≤ a.v-a.h
  · have st : a.Stage false false e := stage
    have h := st.inherited_front (fourBound_of_bound exit.gap.2) path wide (cap_front_self g q)
    obtain ⟨u,m,eq,face⟩ := PacketEnd.side_front exit h
    exact ⟨u,m,eq,Or.inr face⟩
  · have short : a.v-a.h < 3 := by omega
    obtain ⟨u,m,eq,keep⟩ := PacketEnd.short_side exit short
    exact ⟨u,m,eq,Or.inl ⟨short,keep⟩⟩

/-- In the explicit-gap case the zero-side terminal front has shifted-five
mode, unlike the strictly positive sides. This describes any such
terminal, without asserting that it exists. -/
theorem zero_cap_after_explicit_gap {a e q : EscapeSite d n} {g : FossilPacketMode}
    (stage : ((gapThree.cap a).beforeLastThree (2^(0+2)-4)).Stage false false e)
    (b : (gapThree.cap a).FourBound)
    (path : Relation.ReflTransGen DirectStep (false,g.cap q) (false,e)) :
    g = gapThree ∧ q.h = a.h := by
  have st : (gapThree.cap a).Stage false false e := stage
  have wide : 3 ≤ (gapThree.cap a).v-(gapThree.cap a).h := by simp
  have origin := st.inherited_front b path wide (cap_front_self g q)
  exact origin.unique (cap_front_self gapThree a)

end EscapeSite

end LogicUnity.Lanes.AstraA6
