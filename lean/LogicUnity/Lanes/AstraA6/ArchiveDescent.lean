import LogicUnity.Lanes.AstraA6.PacketReturnInvariant
import LogicUnity.Lanes.AstraA6.OlderMixedArchiveTransitions

/-! Nonempty fossil packets carry a mixed word and its external
stems. An older-owner copy transports that entire packet along with
its internal owner. Normalization then reactivates the packet at that
internal owner, decreasing the archive score. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace FossilPacketMode

variable {d n : ℕ}

private def payload (d h v : ℕ) (m : ArchiveMark) : Pat :=
  mixedPairRows d h v m.word ++ fixedStemRows [d,d+1,d+2,h] 3 (v+pairWordWidth m.word) m.stems

private theorem payload_terminal (s : EscapeSite d n) (m : ArchiveMark) :
    TerminalTail d s.h (payload d s.h s.v m) :=
  (TerminalTail.mixedPair d s.h s.v s.hv.le m.word).append
    (TerminalTail.stems d s.h s.h (s.v+pairWordWidth m.word) m.stems le_rfl (by have := s.hv; omega))

private theorem payload_shift (s : EscapeSite d n) (m : ArchiveMark) (off : ℕ) :
    (payload d s.h s.v m).map (mapRow (sh s.h off)) =
      payload d (s.h+off) (s.v+off) m := by
  unfold payload
  rw [List.map_append, mixedPairRows_shift_at_owner, shifted_older_stems s.dh (by have := s.hv; omega)]
  rw [show s.v+pairWordWidth m.word+off=s.v+off+pairWordWidth m.word by omega]

private theorem tail_map_eq {h a off : ℕ} {T : Pat}
    (H : TerminalTail d a T) (dh : d+2<h) (ha : h≤a) :
    T.map (mapRow (sh h off)) = T.map (mapRow (sh a off)) := by
  apply List.map_congr_left
  intro r hr
  unfold mapRow
  congr 1
  apply List.map_congr_left
  intro x hx
  rcases (H r hr).2 x hx with xh | xa
  · rw [sh, if_pos (by omega : x<h), sh, if_pos (by omega : x<a)]
  · rw [sh, if_neg (by omega : ¬x<h), sh, if_neg (by omega : ¬x<a)]

@[simp] theorem cap_v (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.cap u).v = u.v+3 :=
  g.push_v u

private def packetRows (g : FossilPacketMode) (d a v : ℕ) (m : ArchiveMark) : Pat :=
  g.front d a v ++ payload d v (v+3) m

@[simp] private theorem packetRows_length (g : FossilPacketMode) (d a v : ℕ) (m : ArchiveMark) :
    (g.packetRows d a v m).length = 3+pairWordWidth m.word+m.stems := by
  simp [packetRows, payload, mixedPairRows_length, fixedStemRows_length, Nat.add_assoc]

/-- A complete marked fossil packet following a base, with the caller's
owner still active. Its raw rows end at the local mixed word and stems. -/
def archivePacket (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) : EscapeSite d n := by
  let z := (g.cap u).walkPairWord m.word
  refine ⟨z.olderStems m.stems,u.h,z.v+m.stems,u.dh,?_,z.olderStems_len _,z.olderStems_stable _,z.chain.append _,?_⟩
  · have hv := u.hv
    have zv := z.hv
    have zh : z.h = u.v := by simp [z]
    omega
  · obtain ⟨xs, eq⟩ := z.starts
    exact ⟨xs ++ fixedStemRows [d,d+1,d+2,z.h] 3 z.v m.stems, by
      rw [EscapeSite.olderStems, eq]; rfl⟩

@[simp] theorem archivePacket_h (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) :
    (g.archivePacket u m).h = u.h := rfl

@[simp] theorem archivePacket_v (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) :
    (g.archivePacket u m).v = u.v+3+pairWordWidth m.word+m.stems := by
  change ((g.cap u).walkPairWord m.word).v+m.stems = _
  rw [EscapeSite.walkPairWord_span, g.cap_v]

private theorem archivePacket_pre (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) :
    (g.archivePacket u m).pre = u.pre ++ g.packetRows d u.h u.v m := by
  change ((g.cap u).walkPairWord m.word).olderStems m.stems = _
  rw [EscapeSite.olderStems, EscapeSite.walkPairWord_span, EscapeSite.walkPairWord_owner,
    EscapeSite.walkPairWord_rows, g.cap_pre, g.cap_h, g.cap_v]
  simp only [packetRows,payload,List.append_assoc]

theorem archivePacket_bound (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark)
    (b : EntriesBounded u.pre) : EntriesBounded (g.archivePacket u m).pre :=
  ((g.cap u).walkPairWord m.word).olderStems_entries ((g.cap u).walkPairWord_bound (g.push_bound u b) _) _

private theorem frame_shift (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) (off : ℕ) :
    (g.packetRows d u.h u.v m).map (mapRow (sh u.h off)) =
      g.packetRows d (u.h+off) (u.v+off) m := by
  have H := payload_terminal (g.cap u) m
  rw [g.cap_h,g.cap_v] at H
  unfold packetRows
  rw [List.map_append, g.front_shift_owner, tail_map_eq H u.dh u.hv.le]
  have p := payload_shift (g.cap u) m off
  rw [g.cap_h,g.cap_v] at p
  rw [p, show u.v+3+off=u.v+off+3 by omega]

private def Archived (g : FossilPacketMode) (m : ArchiveMark)
    (I : EscapeSite d n → Prop) (s : EscapeSite d n) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ I u ∧ s = g.archivePacket u m

private theorem archived_copy (g : FossilPacketMode) (m : ArchiveMark) {I : EscapeSite d n → Prop}
    (C : CopyInvariant I) : CopyInvariant (g.Archived m I) := by
  rintro _ ⟨u,bu,iu,rfl⟩ _ T st bd j
  let F := g.packetRows d u.h u.v m
  have pre : (g.archivePacket u m).pre ++ T = u.pre ++ (F ++ T) := by
    rw [g.archivePacket_pre, List.append_assoc]
  dsimp only
  rw [pre, g.archivePacket_h]
  obtain ⟨v,bv,iv,hv,vv,copy⟩ := C u iu bu (F ++ T) (pre ▸ st) (pre ▸ bd) j
  refine ⟨g.archivePacket v m, g.archivePacket_bound v m bv, ⟨v,bv,iv,rfl⟩, hv, ?_, ?_⟩
  · rw [g.archivePacket_v, g.archivePacket_v, vv]
    omega
  · rw [copy, List.map_append, ← List.append_assoc, g.archivePacket_pre]
    unfold F
    rw [hv,vv,g.frame_shift]

private theorem archived_bare_choice (g : FossilPacketMode) (m : ArchiveMark)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I) {s : EscapeSite d n}
    (B : EntriesBounded s.pre) (A : g.Archived m I s) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      E (s.olderStemCut 0) (j+1) = some (g.archivePacket v m).pre := by
  obtain ⟨_,_,⟨v,bv,iv,rfl⟩,_,_,e⟩ :=
    g.archived_copy m C s A B [] (by simpa using s.stable) (by simpa using B) j
  exact ⟨v,bv,iv,by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,List.map_nil] using e⟩

/-- Every earlier return and final bare choice re-exposes the full
marked packet at the end, transporting every invariant of its base
that is preserved by older-owner copies. -/
theorem archivePacket_return (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I) (B : EntriesBounded u.pre) (A : I u)
    {z : EscapeSite d n} (exit : (g.archivePacket u m).BareExit z) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      E (z.olderStemCut 0) (j+1) = some (g.archivePacket v m).pre := by
  have az := exit.preserves (g.archivePacket_bound u m B) (g.archived_copy m C) ⟨u,B,A,rfl⟩
  have bz : EntriesBounded z.pre := by
    obtain ⟨v,bv,_,rfl⟩ := az
    exact g.archivePacket_bound v m bv
  exact g.archived_bare_choice m C bz az j

/-- Install marked packets in their order on the tape. -/
def archiveTape (g : FossilPacketMode) (u : EscapeSite d n) (marks : List ArchiveMark) : EscapeSite d n :=
  marks.foldl g.archivePacket u

theorem archiveTape_append (g : FossilPacketMode) (u : EscapeSite d n) (xs ys : List ArchiveMark) :
    g.archiveTape u (xs++ys) = g.archiveTape (g.archiveTape u xs) ys := by
  simp only [archiveTape,List.foldl_append]

theorem archiveTape_snoc (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark) (m : ArchiveMark) :
    g.archiveTape u (xs++[m]) = g.archivePacket (g.archiveTape u xs) m :=
  g.archiveTape_append u xs [m]

theorem archiveTape_bound (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (B : EntriesBounded u.pre) : EntriesBounded (g.archiveTape u xs).pre := by
  induction xs using List.reverseRecOn with
  | nil => exact B
  | append_singleton xs x ih =>
    rw [g.archiveTape_snoc]
    exact g.archivePacket_bound _ _ ih

private def Tape (g : FossilPacketMode) (xs : List ArchiveMark)
    (I : EscapeSite d n → Prop) (s : EscapeSite d n) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ I u ∧ s = g.archiveTape u xs

private theorem tape_copy (g : FossilPacketMode) (xs : List ArchiveMark) {I : EscapeSite d n → Prop}
    (C : CopyInvariant I) : CopyInvariant (g.Tape xs I) := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro s A B T st bd j
    obtain ⟨u,_,iu,e⟩ := A
    change s = u at e
    subst s
    obtain ⟨v,bv,iv,C⟩ := C u iu B T st bd j
    exact ⟨v,bv,⟨v,bv,iv,rfl⟩,C⟩
  | append_singleton xs x ih =>
    have eq : g.Tape (xs++[x]) I = g.Archived x (g.Tape xs I) := by
      funext s
      apply propext
      constructor
      · rintro ⟨u,bu,iu,rfl⟩
        exact ⟨_,g.archiveTape_bound u xs bu,⟨u,bu,iu,rfl⟩,g.archiveTape_snoc u xs x⟩
      · rintro ⟨_,_,⟨u,bu,iu,rfl⟩,rfl⟩
        exact ⟨u,bu,iu,(g.archiveTape_snoc u xs x).symm⟩
    rw [eq]
    exact g.archived_copy x ih

/-- An actual caller-owner return to an archived stem pops the
last packet and reactivates its word with one fewer live stem. The
ordinal decrease allows arbitrary earlier packets on the tape. -/
theorem archiveTape_popStem (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (k : ℕ) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (B : EntriesBounded u.pre) (A : I u) {z : EscapeSite d n}
    (exit : (g.archiveTape u (xs++[⟨w,k+1⟩])).BareExit z) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      (E (z.olderStemCut 0) (j+1)).bind (moves n) =
        some (((g.cap (g.archiveTape v xs)).walkPairWord w).olderStemCut k) ∧
      (MixedArchiveIndex.mk xs ⟨w,k⟩).Below (MixedArchiveIndex.mk (xs++[⟨w,k+1⟩]) ⟨[],0⟩) := by
  rw [g.archiveTape_snoc] at exit
  obtain ⟨_,_,⟨v,bv,iv,rfl⟩,e⟩ := g.archivePacket_return (g.archiveTape u xs) ⟨w,k+1⟩
    (g.tape_copy xs C) (g.archiveTape_bound u xs B) ⟨u,B,A,rfl⟩ exit j
  refine ⟨v,bv,iv,?_,.popStem xs w k⟩
  rw [e,Option.bind_some]
  exact ((g.cap (g.archiveTape v xs)).walkPairWord w).older_stems_moves k

/-- An actual caller-owner return to an archived mixed word removes
its last outer block. Every branch reactivates only lower-priority
words, including all of its final stem counts. -/
theorem archiveTape_popOuter (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (r : ℕ) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (B : EntriesBounded u.pre) (A : I u) {z : EscapeSite d n}
    (exit : (g.archiveTape u (xs++[⟨w++[r],0⟩])).BareExit z) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      let t := (g.cap (g.archiveTape v xs)).walkPairWord w
      (E (z.olderStemCut 0) (j+1)).bind (moves (olderWordFuel n r)) = some (t.outerPost r) ∧
      ∀ tail k p, t.outerBranches r tail k p →
        p = ((g.cap (g.archiveTape v xs)).walkPairWord (w++tail)).olderStemCut k ∧
        (MixedArchiveIndex.mk xs ⟨w++tail,k⟩).Below
          (MixedArchiveIndex.mk (xs++[⟨w++[r],0⟩]) ⟨[],0⟩) := by
  rw [g.archiveTape_snoc] at exit
  obtain ⟨_,_,⟨v,bv,iv,rfl⟩,e⟩ := g.archivePacket_return (g.archiveTape u xs) ⟨w++[r],0⟩
    (g.tape_copy xs C) (g.archiveTape_bound u xs B) ⟨u,B,A,rfl⟩ exit j
  refine ⟨v,bv,iv,?_,?_⟩
  · rw [e,Option.bind_some]
    exact WidthAnchorRun.olderStems_zero_outer_normalizes _ w r
  · intro tail k p h
    refine ⟨?_,.popOuter xs w tail r k (EscapeSite.outerBranches_small h)⟩
    rw [EscapeSite.outerBranches_cut h,EscapeSite.walkPairWord_append]

private theorem packetRows_shift (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) (off : ℕ) :
    (g.packetRows d u.h u.v m).map (mapRow (sh u.v off)) =
      g.packetRows d u.h (u.v+off) m := by
  have p := payload_shift (g.cap u) m off
  rw [g.cap_h,g.cap_v] at p
  unfold packetRows
  rw [List.map_append, g.front_shift u.dh u.hv, p, show u.v+3+off=u.v+off+3 by omega]

@[simp] theorem archiveTape_h (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark) :
    (g.archiveTape u xs).h = u.h := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => rw [g.archiveTape_snoc,g.archivePacket_h,ih]

private theorem archiveTape_replicate_v (g : FossilPacketMode) (u : EscapeSite d n) (x : ArchiveMark) (q : ℕ) :
    (g.archiveTape u (List.replicate q x)).v = u.v+(g.packetRows d u.h u.v x).length*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ',g.archiveTape_snoc,g.archivePacket_v,ih,packetRows_length,Nat.mul_succ]
    omega

/-- A local positive choice archives its entire marked packet in
each copy except the last. The result is literal, before any
normalization at the last copy. -/
theorem archiveTape_exact_copy (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (w : List ℕ) (k j : ℕ) :
    let x := ArchiveMark.mk w k
    let q := 2^(j+1)-1
    E (((g.cap u).walkPairWord w).olderStemCut k) (j+1) =
      some (((g.cap (g.archiveTape u (List.replicate q x))).walkPairWord w).olderStems k) := by
  let x := ArchiveMark.mk w k
  let F := g.packetRows d u.h u.v x
  have pos : 0<F.length := by simp [F]
  have bd : ∀ z∈F, ∀ a∈z.1, a≤u.v+F.length := by
    have b := g.archivePacket_bound u x B
    rw [g.archivePacket_pre] at b
    intro z hz a ha
    have h := b z (List.mem_append_right u.pre hz) a ha
    rw [List.length_append] at h
    change a ≤ u.pre.length + F.length + 1 at h
    have := u.size
    omega
  let L := suffixLayout u.v F pos bd
  have blocks (q : ℕ) : u.pre ++ L.blocks u.v q = (g.archiveTape u (List.replicate q x)).pre := by
    induction q with
    | zero => exact List.append_nil _
    | succ q ih =>
      rw [Layout.blocks,←List.append_assoc,ih,List.replicate_succ',g.archiveTape_snoc,g.archivePacket_pre]
      change _ ++ F.map (mapRow (sh u.v (u.v+F.length*q-u.v))) =
        _ ++ g.packetRows d (g.archiveTape u (List.replicate q x)).h
          (g.archiveTape u (List.replicate q x)).v x
      rw [Nat.add_sub_cancel_left,g.archiveTape_h,g.archiveTape_replicate_v]
      exact congrArg (fun P => _ ++ P) (g.packetRows_shift u x _)
  have e := E_suffix u.size (by have := u.dh; have := u.hv; omega) pos bd ((u.pre++F).length+1) (j+1)
  rw [blocks] at e
  have qpos : 0 < (2:ℕ)^(j+1) := by positivity
  let q := (2:ℕ)^(j+1)-1
  have hq : 2^(j+1) = q+1 := by dsimp [q]; omega
  rw [hq,List.replicate_succ',g.archiveTape_snoc] at e
  have pre := g.archivePacket_pre u x
  change ((g.cap u).walkPairWord w).olderStems k = u.pre++F at pre
  simpa only [EscapeSite.olderStemCut,EscapeSite.walkPairWord_owner,g.cap_h,pre,q,archivePacket,x] using e

theorem archiveTape_pushStem (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (B : EntriesBounded u.pre) (w : List ℕ) (k j : ℕ) :
    let ts := xs++List.replicate (2^(j+1)-1) ⟨w,k+1⟩
    (E (((g.cap (g.archiveTape u xs)).walkPairWord w).olderStemCut (k+1)) (j+1)).bind (moves n) =
      some (((g.cap (g.archiveTape u ts)).walkPairWord w).olderStemCut k) ∧
    (MixedArchiveIndex.mk ts ⟨w,k⟩).Below (MixedArchiveIndex.mk xs ⟨w,k+1⟩) := by
  dsimp only
  refine ⟨?_,.pushStem _ _ _ _⟩
  rw [g.archiveTape_exact_copy _ (g.archiveTape_bound u xs B) w (k+1) j,Option.bind_some,g.archiveTape_append]
  exact EscapeSite.older_stems_moves _ _

theorem archiveTape_pushOuter (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (B : EntriesBounded u.pre) (w : List ℕ) (r j : ℕ) :
    let ts := xs++List.replicate (2^(j+1)-1) ⟨w++[r],0⟩
    let t := (g.cap (g.archiveTape u ts)).walkPairWord w
    (E (((g.cap (g.archiveTape u xs)).walkPairWord (w++[r])).olderStemCut 0) (j+1)).bind
      (moves (olderWordFuel n r)) = some (t.outerPost r) ∧
    ∀ tail k p, t.outerBranches r tail k p →
      p = ((g.cap (g.archiveTape u ts)).walkPairWord (w++tail)).olderStemCut k ∧
      (MixedArchiveIndex.mk ts ⟨w++tail,k⟩).Below (MixedArchiveIndex.mk xs ⟨w++[r],0⟩) := by
  dsimp only
  refine ⟨?_,?_⟩
  · rw [g.archiveTape_exact_copy _ (g.archiveTape_bound u xs B) (w++[r]) 0 j,Option.bind_some,g.archiveTape_append]
    exact WidthAnchorRun.olderStems_zero_outer_normalizes _ w r
  · intro tail k p h
    refine ⟨?_,.pushOuter xs w tail r k _ (EscapeSite.outerBranches_small h)⟩
    rw [EscapeSite.outerBranches_cut h,EscapeSite.walkPairWord_append]

private theorem archivePacket_empty (g : FossilPacketMode) (u : EscapeSite d n) :
    g.archivePacket u ⟨[],0⟩ = g.push u := by
  apply EscapeSite.ext_pre_h
  · change ((g.cap u).walkPairWord []).olderStems 0 = (g.cap u).pre
    simp [EscapeSite.olderStems, fixedStemRows]
  · rfl

private theorem pushRun_archive (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark) (k : ℕ) :
    g.pushRun (g.archiveTape u xs) k = g.archiveTape u (xs ++ List.replicate k ⟨[],0⟩) := by
  induction k with
  | zero => simp [pushRun]
  | succ k ih =>
    rw [pushRun,ih,List.replicate_succ',←List.append_assoc,g.archiveTape_snoc,g.archivePacket_empty]

private theorem ranked_pushRun (g : FossilPacketMode) (xs : List ArchiveMark)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked (g.archiveTape u xs))
    (side : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → ∀ ys, g.SideRanks (g.archiveTape u ys))
    (k : ℕ) (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    g.Ranked (g.pushRun (g.archiveTape u xs) k) := by
  induction k generalizing u with
  | zero =>
    exact (g.ranked_split _).mpr ⟨side u B A xs,base u B A⟩
  | succ k ih =>
    rw [g.ranked_split]
    refine ⟨by rw [g.pushRun_archive]; exact side u B A _,?_⟩
    apply (g.push_rank_iff (g.pushRun (g.archiveTape u xs) k)
      (g.pushRun_bound _ (g.archiveTape_bound u xs B) k)).mpr
    intro t P
    let marks := xs ++ List.replicate k (ArchiveMark.mk [] 0)
    have eq : g.pushRun (g.archiveTape u xs) k = g.archiveTape u marks :=
      g.pushRun_archive u xs k
    obtain ⟨_,⟨v,bv,iv,h⟩⟩ := P.base
      (g.pushRun_bound _ (g.archiveTape_bound u xs B) k) (g.tape_copy marks C) ⟨u,B,A,eq⟩
    rw [h,←g.pushRun_archive]
    exact ih v bv iv

private theorem rank_from_normalizations {p : Pat} (L : Raw.case p = .limit)
    (children : ∀ j : ℕ, ∃ q fuel, (E p (j+1)).bind (moves fuel) = some q ∧
      ∃ α, HasRankRaw q α) :
    ∃ α, HasRankRaw p α := by
  classical
  have child (j : ℕ) : ∃ c α, E p (j+1) = some c ∧ HasRankRaw c α := by
    obtain ⟨q,fuel,mv,α,r⟩ := children j
    obtain ⟨c,e,norm⟩ := Option.bind_eq_some_iff.mp mv
    exact ⟨c,α,e,(moves_rank_iff norm).mpr r⟩
  choose c α H using child
  exact ⟨_,HasRankRaw.lim α c L (fun j => (H j).1) (fun j => (H j).2)⟩

/-- The live mixed and stem obligations above a cap are eliminated
by a well-founded induction on the archived packet marks. Only
the underlying anchor continuations and the gap-three side choices
are used as external rank obligations. -/
theorem archiveTape_cut_rank (g : FossilPacketMode) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked u)
    (side : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → ∀ ys, g.SideRanks (g.archiveTape u ys))
    (xs : List ArchiveMark) (proper : ∀ m∈xs, m.Proper) (x : ArchiveMark)
    (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    ∃ α, HasRankRaw (((g.cap (g.archiveTape u xs)).walkPairWord x.word).olderStemCut x.stems) α := by
  have go (X : MixedArchiveIndex) : (∀ m∈X.stored, m.Proper) →
      ∀ u : EscapeSite d n, EntriesBounded u.pre → I u →
        ∃ α, HasRankRaw (((g.cap (g.archiveTape u X.stored)).walkPairWord X.live.word).olderStemCut X.live.stems) α := by
    induction X using MixedArchiveIndex.below_wf.induction with
    | h X ih =>
      rcases X with ⟨xs,⟨w,k⟩⟩
      intro proper u B A
      cases k with
      | succ k =>
        apply rank_from_normalizations (EscapeSite.olderStemCut_case _ _)
        intro j
        obtain ⟨mv,lt⟩ := g.archiveTape_pushStem u xs B w k j
        have positive : ∀ x ∈ xs++List.replicate (2^(j+1)-1) ⟨w,k+1⟩, x.Proper := by
          intro x hx
          rcases List.mem_append.mp hx with hx|hx
          · exact proper x hx
          · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
            exact Or.inr (Nat.succ_pos _)
        exact ⟨_,n,mv,ih _ lt positive u B A⟩
      | zero =>
        rcases List.eq_nil_or_concat' w with rfl|⟨w,r,rfl⟩
        · have hbase : ∀ v : EscapeSite d n, EntriesBounded v.pre → I v →
              anchors.Ranked (g.archiveTape v xs) := by
            intro v bv av
            rcases List.eq_nil_or_concat' xs with rfl|⟨xs,⟨w,k⟩,rfl⟩
            · exact base v bv av
            have p := proper ⟨w,k⟩ (by simp)
            have p' : ∀ m∈xs, m.Proper := fun m hm => proper m (List.mem_append_left _ hm)
            rw [Ranked,EscapeSite.anchor_continuation_rank_iff_bareExit _
              (g.archiveTape_bound v _ bv)]
            intro z ex
            apply rank_from_normalizations (z.olderStemCut_case 0)
            intro j
            cases k with
            | succ k =>
              obtain ⟨t,bt,at',mv,lt⟩ := g.archiveTape_popStem v xs w k C bv av ex j
              exact ⟨_,n,mv,ih _ lt p' t bt at'⟩
            | zero =>
              have ne : w ≠ [] := p.resolve_right (by simp)
              obtain ⟨w,r,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left ne
              obtain ⟨t,bt,at',mv,branches⟩ := g.archiveTape_popOuter v xs w r C bv av ex j
              refine ⟨_,olderWordFuel n r,mv, (EscapeSite.outerPost_rank_iff_branches _ _).mpr ?_⟩
              intro tail k q h
              obtain ⟨eq,lt⟩ := branches tail k q h
              rw [eq]
              exact ih _ lt p' t bt at'
          change ∃ α, HasRankRaw (((g.cap (g.archiveTape u xs)).walkPairWord []).olderStemCut 0) α
          rw [EscapeSite.walkPairWord_nil]
          apply (g.cap_rank_iff_runs _ (g.archiveTape_bound u xs B)).mpr
          intro j
          exact g.ranked_pushRun xs C hbase side _ u B A
        · apply rank_from_normalizations (EscapeSite.olderStemCut_case _ _)
          intro j
          obtain ⟨mv,branches⟩ := g.archiveTape_pushOuter u xs B w r j
          have positive : ∀ x∈xs++List.replicate (2^(j+1)-1) ⟨w++[r],0⟩, x.Proper := by
            intro x hx
            rcases List.mem_append.mp hx with hx|hx
            · exact proper x hx
            · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
              exact Or.inl (by simp)
          refine ⟨_,olderWordFuel n r,mv,(EscapeSite.outerPost_rank_iff_branches _ _).mpr ?_⟩
          intro tail k q h
          obtain ⟨eq,lt⟩ := branches tail k q h
          rw [eq]
          exact ih _ lt positive u B A
  exact go ⟨xs,x⟩ proper u B A

/-- The anchor continuation above either fossil cap ranks once its
caller copy orbit and the mode's side choices are ranked. This
includes all earlier nonempty tails. -/
theorem anchor_cap_rank_of_archive (g : FossilPacketMode) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked u)
    (side : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → ∀ ys, g.SideRanks (g.archiveTape u ys))
    (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    anchors.Ranked (g.cap u) := by
  classical
  let s := g.cap u
  have H (j : ℕ) : ∃ α, HasRankRaw ((s.advanceAnchor 1).linkReturn (j+1)) α := by
    rw [s.advanceAnchor_one_linkReturn]
    apply (s.pairLink_rank_iff_older_returns _).mpr
    intro p hp
    obtain ⟨w,k,_,eq⟩ := s.pairLinkReturns_word _ hp
    rw [eq]
    exact g.archiveTape_cut_rank C base side [] (by simp) ⟨w,k⟩ u B A
  choose f r using H
  exact ⟨_,(s.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩⟩

theorem anchors_cap_rank_of_archive {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked u)
    (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    anchors.Ranked (anchors.cap u) :=
  anchors.anchor_cap_rank_of_archive C base (fun _ _ _ _ => trivial) u B A

end FossilPacketMode
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_popStem
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_popOuter
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_pushStem
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_pushOuter
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.anchor_cap_rank_of_archive
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.anchors_cap_rank_of_archive
