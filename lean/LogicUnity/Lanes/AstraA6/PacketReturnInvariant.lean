import LogicUnity.Lanes.AstraA6.BOFossilPacketRank

/-! A cap and a returned packet have identical rows but use different
owners. In a returned packet, copying translates both the owner and
the start of the front. The next mixed/stem return thus consumes
three units of the active span when the last front has no tail. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

variable {d n : ℕ}

namespace FossilPacketMode

/-- Keep the old owner when appending a pure packet. -/
def push (g : FossilPacketMode) (u : EscapeSite d n) : EscapeSite d n :=
  { g.cap u with h := u.h, dh := u.dh, hv := u.hv.trans (by
      simpa only [g.cap_h] using (g.cap u).hv) }

@[simp] theorem push_h (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.push u).h = u.h := rfl

@[simp] theorem push_v (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.push u).v = u.v + 3 := by
  rw [← (g.push u).size, ← u.size]
  change (g.cap u).pre.length + 1 = _
  rw [g.cap_pre, List.length_append, g.front_length]

theorem push_bound (g : FossilPacketMode) (u : EscapeSite d n) (b : EntriesBounded u.pre) :
    EntriesBounded (g.push u).pre := by
  cases g
  · exact u.advanceAnchor_endBound 2 b
  · exact (WidthAnchorRun.emptyChart u).advanced_site_bound b 0

theorem front_shift_owner (g : FossilPacketMode) (u : EscapeSite d n) (off : ℕ) :
    (g.front d u.h u.v).map (mapRow (sh u.h off)) =
      g.front d (u.h+off) (u.v+off) := by
  have low (i : ℕ) (h : i < u.h) : sh u.h off i = i := if_pos h
  have high (i : ℕ) (h : u.h ≤ i) : sh u.h off i = i+off := if_neg (by omega)
  have := u.dh
  have hv := u.hv
  cases g <;>
    simp [front, anchorOnlyBlock, templateBlocks, templateBlock, templateRows,
      escapeLink, escapeAnchor, escapeRollFive, mapRow,
      low d (by omega), low (d+1) (by omega), low (d+2) (by omega),
      high u.h le_rfl, high u.v (by omega), high (u.v+1) (by omega),
      high (u.v+2) (by omega), high (u.v+3) (by omega),
      show u.v+1+off=u.v+off+1 by omega, show u.v+2+off=u.v+off+2 by omega,
      show u.v+3+off=u.v+off+3 by omega]

def Framed (g : FossilPacketMode) (I : EscapeSite d n → Prop) (s : EscapeSite d n) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ I u ∧ s = g.push u

/-- Copying through a pure packet acts on its base by copying with
the front included in the tail. This works even for suitable fives. -/
theorem framed_copy (g : FossilPacketMode) {I : EscapeSite d n → Prop}
    (C : CopyInvariant I) : CopyInvariant (g.Framed I) := by
  rintro _ ⟨u,bu,iu,rfl⟩ _ T st bd m
  let F := g.front d u.h u.v
  have pre : (g.push u).pre ++ T = u.pre ++ (F ++ T) := by
    change (g.cap u).pre ++ T = _
    rw [g.cap_pre, List.append_assoc]
  dsimp only
  rw [pre, g.push_h]
  obtain ⟨v,bv,iv,hv,vv,copy⟩ := C u iu bu (F ++ T) (pre ▸ st) (pre ▸ bd) m
  refine ⟨g.push v, g.push_bound v bv, ⟨v,bv,iv,rfl⟩, hv, ?_, ?_⟩
  · rw [g.push_v, g.push_v, vv]
    omega
  · rw [copy, List.map_append, ← List.append_assoc]
    change some (_ ++ _) = some ((g.cap v).pre ++ _)
    unfold F
    rw [g.cap_pre, hv, vv, g.front_shift_owner]

end FossilPacketMode

namespace EscapeSite

/-- The exact mixed/stem quantifiers of the anchor continuation, up
to and including the bare site, before its final positive choice. -/
def BareExit (s z : EscapeSite d n) : Prop :=
  ∃ (j : ℕ), ∃ w k, (s.walkPairWord w).olderStemCut k ∈ s.pairLinkReturns (2^(j+1)-1) ∧
    ∃ y ∈ (s.walkPairWord w).olderStemLeaves k,
      ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ y = v.walkPairWord w ∧ MixedBareReach v w z

theorem BareExit.preserves_controlled {s z : EscapeSite d n} (exit : s.BareExit z)
    (B : EntriesBounded s.pre) {I : EscapeSite d n → Prop} (C : ControlledCopyInvariant I) (A : I s) :
    I z := by
  obtain ⟨_,w,_,_,_,hy,v,bv,eq,reach⟩ := exit
  obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) C ⟨s,B,A,rfl⟩ hy
  have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
  exact reach.controlled_copy C bv (vt.symm ▸ ct)

theorem BareExit.preserves {s z : EscapeSite d n} (exit : s.BareExit z)
    (B : EntriesBounded s.pre) {I : EscapeSite d n → Prop} (C : CopyInvariant I) (A : I s) :
    I z :=
  exit.preserves_controlled B (fun x ix bx T _ => C x ix bx T) A

theorem anchor_continuation_rank_iff_bareExit (s : EscapeSite d n) (B : EntriesBounded s.pre) :
    (∃ α, HasRankRaw (FossilPacketMode.anchors.continuation s) α) ↔
      ∀ z, s.BareExit z → ∃ α, HasRankRaw (z.olderStemCut 0) α := by
  classical
  constructor
  · rintro ⟨_,r⟩ z ⟨j,w,k,mem,y,hy,v,bv,eq,reach⟩
    obtain ⟨f,rf,_⟩ := (s.advanceAnchor 1).linkReturn_rank.mp r
    have L := rf j
    rw [s.advanceAnchor_one_linkReturn] at L
    exact (s.pairLinkCut_rank_iff_earlier_bare B _).mp ⟨_,L⟩ w k mem y hy v bv eq z reach
  · intro all
    have K (j : ℕ) : ∃ α, HasRankRaw ((s.advanceAnchor 1).linkReturn (j+1)) α := by
      rw [s.advanceAnchor_one_linkReturn]
      apply (s.pairLinkCut_rank_iff_earlier_bare B _).mpr
      intro w k mem y hy v bv eq z reach
      exact all z ⟨j,w,k,mem,y,hy,v,bv,eq,reach⟩
    choose f rf using K
    exact ⟨_,(s.advanceAnchor 1).linkReturn_rank.mpr ⟨f,rf,rfl⟩⟩

/-- Include the actual choice and the translated owner, so the raw
child identifies a site even when the same rows have other owners. -/
def PacketPop (s : EscapeSite d n) (g : FossilPacketMode) (t : EscapeSite d n) : Prop :=
  ∃ z m, s.BareExit z ∧ t.h = z.h + fossilOffset z.pre z.h m ∧
    E (z.olderStemCut 0) (m+1) = some (g.push t).pre

private theorem copy_bare {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    {z : EscapeSite d n} (B : EntriesBounded z.pre) (A : I z) (m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧ v.h = z.h + fossilOffset z.pre z.h m ∧
      E (z.olderStemCut 0) (m+1) = some v.pre := by
  obtain ⟨v,bv,iv,h,_,e⟩ := C z A B [] (by simpa using z.stable) (by simpa using B) m
  refine ⟨v,bv,iv,by simpa only [fossilOffset,List.append_nil] using h,?_⟩
  simpa only [olderStemCut,olderStems,fixedStemRows,List.append_nil,List.map_nil] using e

/-- Every copy invariant of the base survives the whole return,
including the final E. -/
theorem PacketPop.base {g : FossilPacketMode} {u t : EscapeSite d n}
    (P : (g.push u).PacketPop g t) (B : EntriesBounded u.pre)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I) (A : I u) :
    EntriesBounded t.pre ∧ I t := by
  obtain ⟨z,m,exit,h,e⟩ := P
  have F := g.framed_copy C
  have iz := exit.preserves (g.push_bound u B) F ⟨u,B,A,rfl⟩
  have bz : EntriesBounded z.pre := by
    obtain ⟨a,b,_,rfl⟩ := iz
    exact g.push_bound a b
  obtain ⟨_,_,⟨v,bv,iv,rfl⟩,hv,ev⟩ := copy_bare F bz iz m
  have eq : g.push t = g.push v := EscapeSite.ext_pre_h
    (Option.some.inj (e.symm.trans ev)) (h.trans hv.symm)
  have pre := congrArg EscapeSite.pre eq
  change (g.cap t).pre = (g.cap v).pre at pre
  have th : t.h = v.h := h.trans hv.symm
  have tv : t.v = v.v := by
    simpa only [g.push_v, Nat.add_right_cancel_iff] using congrArg EscapeSite.v eq
  rw [g.cap_pre, g.cap_pre, th, tv] at pre
  have te := EscapeSite.ext_pre_h (List.append_cancel_right pre) th
  exact te.symm ▸ ⟨bv,iv⟩

/-- No shape assumption on the input is needed for the span law.
The output must actually have the reported pure front. -/
theorem PacketPop.span {s t : EscapeSite d n} {g : FossilPacketMode}
    (P : s.PacketPop g t) (B : EntriesBounded s.pre) :
    t.v - t.h + 3 = s.v - s.h := by
  let I (x : EscapeSite d n) := EntriesBounded x.pre ∧ x.v - x.h = s.v - s.h
  have C : CopyInvariant I := by
    intro x ix bx T st bd m
    have xspan := ix.2
    obtain ⟨y,by',h,v,e⟩ := x.replicate_older_tail bx T st bd m
    exact ⟨y,by',⟨by',by rw [h,v]; omega⟩,h,v,e⟩
  obtain ⟨z,m,exit,h,e⟩ := P
  have iz := exit.preserves B C ⟨B,rfl⟩
  obtain ⟨v,_,iv,hv,ev⟩ := copy_bare C iz.1 iz m
  have eq : g.push t = v := EscapeSite.ext_pre_h
    (Option.some.inj (e.symm.trans ev)) (h.trans hv.symm)
  have sz := iv.2
  rw [← eq, g.push_h, g.push_v] at sz
  have := t.hv
  omega

theorem packetPop_wf :
    WellFounded (fun t s : EscapeSite d n => EntriesBounded s.pre ∧ ∃ g, s.PacketPop g t) := by
  apply Subrelation.wf _ (measure (fun s : EscapeSite d n => s.v - s.h)).wf
  rintro t s ⟨b,g,p⟩
  exact show t.v - t.h < s.v - s.h by have := p.span b; omega

end EscapeSite

namespace FossilPacketMode

private theorem universal_copy : CopyInvariant (fun _ : EscapeSite d n => True) := by
  intro x _ bx T st bd m
  obtain ⟨y,b,h,v,e⟩ := x.replicate_older_tail bx T st bd m
  exact ⟨y,b,trivial,h,v,e⟩

/-- Exact rank recursion at an exposed pure packet. For a gap-three
packet the target is a fresh empty template. -/
theorem push_rank_iff (g : FossilPacketMode) (u : EscapeSite d n) (B : EntriesBounded u.pre) :
    (∃ α, HasRankRaw (anchors.continuation (g.push u)) α) ↔
      ∀ t, (g.push u).PacketPop g t → ∃ α, HasRankRaw (g.continuation t) α := by
  classical
  rw [EscapeSite.anchor_continuation_rank_iff_bareExit _ (g.push_bound u B)]
  constructor
  · rintro all t ⟨z,m,exit,_,e⟩
    obtain ⟨_,r⟩ := all z exit
    obtain ⟨b,_,rb⟩ := below_E m (z.olderStemCut_case 0) e r
    exact ⟨b,(moves_rank_iff (g.normalizes t)).mp rb⟩
  · intro all z exit
    have F := g.framed_copy (universal_copy (d:=d) (n:=n))
    have iz := exit.preserves (g.push_bound u B) F ⟨u,B,trivial,rfl⟩
    have bz : EntriesBounded z.pre := by
      obtain ⟨a,b,_,rfl⟩ := iz
      exact g.push_bound a b
    have H (m : ℕ) : ∃ p b, E (z.olderStemCut 0) (m+1) = some p ∧ HasRankRaw p b := by
      obtain ⟨_,_,⟨t,_,_,rfl⟩,h,e⟩ := EscapeSite.copy_bare F bz iz m
      obtain ⟨b,r⟩ := all t ⟨z,m,exit,h,e⟩
      exact ⟨_,b,e,(moves_rank_iff (g.normalizes t)).mpr r⟩
    choose p b K using H
    exact ⟨_,HasRankRaw.lim b p (z.olderStemCut_case 0) (fun m => (K m).1) (fun m => (K m).2)⟩

def pushRun (g : FossilPacketMode) (u : EscapeSite d n) : ℕ → EscapeSite d n
  | 0 => u
  | k+1 => g.push (g.pushRun u k)

@[simp] theorem pushRun_h (g : FossilPacketMode) (u : EscapeSite d n) (k : ℕ) :
    (g.pushRun u k).h = u.h := by
  induction k <;> simp_all [pushRun]

@[simp] theorem pushRun_v (g : FossilPacketMode) (u : EscapeSite d n) (k : ℕ) :
    (g.pushRun u k).v = u.v + 3*k := by
  induction k <;> simp_all [pushRun, Nat.mul_succ, Nat.add_assoc]

theorem pushRun_bound (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (k : ℕ) : EntriesBounded (g.pushRun u k).pre := by
  induction k with
  | zero => exact B
  | succ k ih => exact g.push_bound _ ih

/-- The unnormalized child is exactly a run of returned packets,
with its final packet still present. -/
theorem cap_copy_run (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (m : ℕ) :
    E ((g.cap u).olderStemCut 0) m = some (g.pushRun u (2^m)).pre := by
  let F := g.front d u.h u.v
  have pos : 0 < F.length := by simp [F]
  have bd : ∀ z ∈ F, ∀ x ∈ z.1, x ≤ u.v + F.length := by
    have b : EntriesBounded (g.cap u).pre := g.push_bound u B
    rw [g.cap_pre] at b
    intro z hz x hx
    have h := b z (List.mem_append_right u.pre hz) x hx
    rw [List.length_append] at h
    have := u.size
    change x ≤ u.v + (g.front d u.h u.v).length
    omega
  let L := suffixLayout u.v F pos bd
  have blocks (k : ℕ) : u.pre ++ L.blocks u.v k = (g.pushRun u k).pre := by
    induction k with
    | zero => exact List.append_nil _
    | succ k ih =>
      rw [Layout.blocks, ← List.append_assoc, ih]
      change _ ++ F.map (mapRow (sh u.v (u.v+F.length*k-u.v))) =
        (g.cap (g.pushRun u k)).pre
      rw [Nat.add_sub_cancel_left,g.cap_pre,g.pushRun_h,g.pushRun_v]
      unfold F
      rw [g.front_length,g.front_shift u.dh u.hv]
  have e := E_suffix u.size (by have := u.dh; have := u.hv; omega) pos bd
    ((u.pre ++ F).length+1) m
  rw [← blocks]
  simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,
    List.append_nil,g.cap_pre,g.cap_h,F,L] using e

theorem cap_rank_iff_runs (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) :
    (∃ α, HasRankRaw ((g.cap u).olderStemCut 0) α) ↔
      ∀ m, ∃ α, HasRankRaw (g.continuation (g.pushRun u (2^(m+1)-1))) α := by
  classical
  have L := (g.cap u).olderStemCut_case 0
  have step (m : ℕ) : E ((g.cap u).olderStemCut 0) (m+1) =
      some (g.cap (g.pushRun u (2^(m+1)-1))).pre := by
    rw [g.cap_copy_run u B]
    have pos : 0 < (2:ℕ)^(m+1) := by positivity
    conv_lhs => rw [show 2^(m+1) = 2^(m+1)-1+1 by omega]
    rfl
  constructor
  · rintro ⟨_,r⟩ m
    obtain ⟨a,_,ra⟩ := below_E m L (step m) r
    exact ⟨a,(moves_rank_iff (g.normalizes _)).mp ra⟩
  · intro all
    choose f rf using all
    exact ⟨_,HasRankRaw.lim f _ L step (fun m => (moves_rank_iff (g.normalizes _)).mpr (rf m))⟩

end FossilPacketMode

namespace FossilPacketMode

/-- A certified suffix of pure packets. Its base may be arbitrary. -/
def PureSuffix (g : FossilPacketMode) : ℕ → EscapeSite d n → Prop
  | 0 => fun _ => True
  | k+1 => g.Framed (g.PureSuffix k)

theorem pureSuffix_copy (g : FossilPacketMode) (k : ℕ) :
    CopyInvariant (g.PureSuffix (d:=d) (n:=n) k) := by
  induction k with
  | zero => exact universal_copy
  | succ k ih => exact g.framed_copy ih

theorem pushRun_suffix (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (k : ℕ) : g.PureSuffix k (g.pushRun u k) := by
  induction k with
  | zero => exact trivial
  | succ k ih => exact ⟨_,g.pushRun_bound u B k,ih,rfl⟩

def Peel (g : FossilPacketMode) : ℕ → EscapeSite d n → EscapeSite d n → Prop
  | 0, s, t => s = t
  | k+1, s, t => ∃ x, s.PacketPop g x ∧ g.Peel k x t

theorem peel_span {g : FossilPacketMode} {k : ℕ} {s t : EscapeSite d n}
    (path : g.Peel k s t) (B : EntriesBounded s.pre) (S : g.PureSuffix k s) :
    EntriesBounded t.pre ∧ t.v - t.h + 3*k = s.v - s.h := by
  induction k generalizing s with
  | zero =>
    change s = t at path
    subst s
    exact ⟨B,by simp⟩
  | succ k ih =>
    obtain ⟨u,bu,su,rfl⟩ := S
    obtain ⟨x,p,q⟩ := path
    obtain ⟨bx,sx⟩ := p.base bu (g.pureSuffix_copy k) su
    obtain ⟨bt,span⟩ := ih q bx sx
    have := p.span B
    exact ⟨bt,by omega⟩

theorem pushRun_endpoint {g : FossilPacketMode} {k : ℕ} {u t : EscapeSite d n}
    (path : g.Peel k (g.pushRun u k) t) (B : EntriesBounded u.pre) :
    EntriesBounded t.pre ∧ t.v - t.h = u.v - u.h := by
  obtain ⟨b,h⟩ := peel_span path (g.pushRun_bound u B k) (g.pushRun_suffix u B k)
  rw [g.pushRun_h, g.pushRun_v] at h
  have := u.hv
  exact ⟨b,by omega⟩

def Ranked (g : FossilPacketMode) (s : EscapeSite d n) : Prop :=
  ∃ α, HasRankRaw (g.continuation s) α

/-- Only gap-three introduces choices other than the next anchor
continuation. These are exactly the positive children numbered ≥ 2. -/
def SideRanks (g : FossilPacketMode) (s : EscapeSite d n) : Prop :=
  match g with
  | .anchors => True
  | .gapThree => ∀ j : ℕ, ∃ p b, E (s.pattern []) (j+2) = some p ∧ HasRankRaw p b

theorem ranked_split (g : FossilPacketMode) (s : EscapeSite d n) :
    g.Ranked s ↔ g.SideRanks s ∧ anchors.Ranked s := by
  classical
  cases g with
  | anchors => simp [SideRanks]
  | gapThree =>
    have step := s.return_anchor 1
    change (E (s.pattern []) 1).bind (moves (2+n)) = some (s.advanceAnchor 1).anchorTerminal at step
    obtain ⟨p,e,mv⟩ := Option.bind_eq_some_iff.mp step
    have lim := s.pattern_case []
    constructor
    · rintro ⟨_,r⟩
      obtain ⟨b,_,rb⟩ := below_E 0 lim e r
      refine ⟨?_,b,(moves_rank_iff mv).mp rb⟩
      intro j
      obtain ⟨q,eq⟩ := Option.bind_eq_some_iff.mp (s.return_anchor (j+2))
      obtain ⟨a,_,ra⟩ := below_E (j+1) lim eq.1 r
      exact ⟨q,a,eq.1,ra⟩
    · rintro ⟨side,b,r⟩
      have H (j : ℕ) : ∃ q a, E (s.pattern []) (j+1) = some q ∧ HasRankRaw q a := by
        cases j with
        | zero => exact ⟨p,b,e,(moves_rank_iff mv).mpr r⟩
        | succ j => exact side j
      choose q a K using H
      exact ⟨_,HasRankRaw.lim a q lim (fun j => (K j).1) (fun j => (K j).2)⟩

/-- All interrupted branches and all endpoints, without a rank
assumption at any intervening minimal return. -/
def Remainders (g : FossilPacketMode) (k : ℕ) (s : EscapeSite d n) : Prop :=
  (∀ t, g.Peel k s t → g.Ranked t) ∧
  (∀ j < k, ∀ t, g.Peel j s t → g.SideRanks t)

theorem pure_suffix_rank_iff (g : FossilPacketMode) (k : ℕ) (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (S : g.PureSuffix k s) :
    g.Ranked s ↔ g.Remainders k s := by
  induction k generalizing s with
  | zero => simp [Remainders, Peel]
  | succ k ih =>
    obtain ⟨u,bu,su,rfl⟩ := S
    rw [g.ranked_split]
    have H : anchors.Ranked (g.push u) ↔
        ∀ t, (g.push u).PacketPop g t → g.Remainders k t := by
      refine (g.push_rank_iff u bu).trans ?_
      apply forall_congr'
      intro t
      apply forall_congr'
      intro P
      obtain ⟨bt,st⟩ := P.base bu (g.pureSuffix_copy k) su
      exact ih t bt st
    rw [H]
    constructor
    · rintro ⟨side,tail⟩
      constructor
      · rintro t ⟨x,p,q⟩
        exact (tail x p).1 t q
      · intro j hj t path
        cases j with
        | zero =>
          change g.push u = t at path
          exact path ▸ side
        | succ j =>
          obtain ⟨x,p,q⟩ := path
          exact (tail x p).2 j (by omega) t q
    · rintro ⟨endpoints,side⟩
      refine ⟨side 0 (by omega) _ rfl,?_⟩
      intro x p
      exact ⟨fun t q => endpoints t ⟨x,p,q⟩,
        fun j hj t q => side (j+1) (by omega) t ⟨x,p,q⟩⟩

/-- Eliminate every pure front introduced by the last bare copy of
a fossil cap. This is an equivalence for all positive choices. -/
theorem cap_rank_iff_remainders (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) :
    (∃ α, HasRankRaw ((g.cap u).olderStemCut 0) α) ↔
      ∀ m : ℕ, let r := 2^(m+1)-1
               g.Remainders r (g.pushRun u r) := by
  rw [g.cap_rank_iff_runs u B]
  exact forall_congr' fun m => g.pure_suffix_rank_iff _ _
    (g.pushRun_bound u B _) (g.pushRun_suffix u B _)

/-- Start at a capped anchor continuation, including its mixed and
stem phase. The final pure run disappears. Every complete endpoint
still carries exactly the span contributed by the earlier archive. -/
theorem anchor_cap_rank_iff (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) :
    anchors.Ranked (g.cap u) ↔
      ∀ z, (g.cap u).BareExit z →
        ∃ (v : EscapeSite d n) (S : Pat), EntriesBounded v.pre ∧ z = g.cap v ∧
          v.h = u.h ∧ v.pre = u.pre ++ S ∧ FossilPackets g d u.h u.v S ∧
          (∀ k t, g.Peel k (g.pushRun v k) t →
            t.v - t.h = u.v - u.h + S.length) ∧
          ∀ m : ℕ, let r := 2^(m+1)-1
                   g.Remainders r (g.pushRun v r) := by
  have b : EntriesBounded (g.cap u).pre := g.push_bound u B
  unfold Ranked
  rw [EscapeSite.anchor_continuation_rank_iff_bareExit _ b]
  constructor
  · intro all z exit
    have I := packetScope_controlledCopyInvariant (d:=d) (n:=n) g u.h u.pre
    obtain ⟨v,bv,hv,⟨S,pre,ps⟩,rfl⟩ :=
      exit.preserves_controlled b I ⟨u,B,rfl,FossilTape.refl _ _ _ _,rfl⟩
    rw [u.size] at ps
    refine ⟨v,S,bv,rfl,hv,pre,ps,?_,(g.cap_rank_iff_remainders v bv).mp (all _ exit)⟩
    intro k t path
    rw [(pushRun_endpoint path bv).2, hv]
    have L := v.size
    rw [pre,List.length_append] at L
    have := u.size
    have := u.hv
    omega
  · intro all z exit
    obtain ⟨v,_,bv,rfl,_,_,_,_,rk⟩ := all z exit
    exact (g.cap_rank_iff_remainders v bv).mpr rk

end FossilPacketMode
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.packetPop_wf
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.cap_rank_iff_remainders
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.anchor_cap_rank_iff
