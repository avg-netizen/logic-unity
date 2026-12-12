import LogicUnity.Lanes.AstraA6.FourCopies

/-! Returning across a three-row cap. Every positive peel moves the
entire previous site below the next owner. The cut there is a bounded
site in its own right, with the original caller's owner available. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

variable {d n : ℕ}

namespace EscapeSite

theorem BareExit.carried {s z : EscapeSite d n} (exit : s.BareExit z)
    (B : EntriesBounded s.pre) : EntriesBounded z.pre ∧ s.pre <+: z.pre := by
  let I (x : EscapeSite d n) := EntriesBounded x.pre ∧ s.pre <+: x.pre
  have copy : CopyInvariant I := by
    intro x ix bx T st bd m
    obtain ⟨y,b,h,v,e⟩ := x.replicate_older_tail bx T st bd m
    have kept := (positive_copy_cut (z:=y) (m:=m) st bd h e).2.2
    exact ⟨y,b,⟨b,ix.2.trans ((List.prefix_append ..).trans
      (kept.trans (List.take_prefix ..)))⟩,h,v,e⟩
  exact exit.preserves B copy ⟨B,List.prefix_refl _⟩

/-- Every pop leaves a stable bounded cut before the translated owner.
Even the front removed from the active rows survives below the cut. -/
theorem PacketPop.carried {s t : EscapeSite d n} {g : FossilPacketMode}
    (p : s.PacketPop g t) (B : EntriesBounded s.pre) :
    Stable (t.pre.take (t.h-1)) ∧ EntriesBounded (t.pre.take (t.h-1)) ∧
      s.pre <+: t.pre.take (t.h-1) := by
  obtain ⟨z,m,exit,h,e⟩ := p
  obtain ⟨bz,pre⟩ := exit.carried B
  have st : Stable (z.pre++[]) := by simpa using z.stable
  have bd : EntriesBounded (z.pre++[]) := by simpa using bz
  have cut := positive_copy_cut (z:=g.push t) (m:=m) st bd
    (by simpa only [g.push_h,List.append_nil,fossilOffset] using h)
    (by simpa only [olderStemCut,olderStems,fixedStemRows,List.map_nil,List.append_nil] using e)
  have eq : (g.push t).pre.take ((g.push t).h-1) = t.pre.take (t.h-1) := by
    change (g.cap t).pre.take (t.h-1) = _
    rw [g.cap_pre,List.take_append_of_le_length (by have := t.size; have := t.hv; omega)]
  rw [eq,List.append_nil] at cut
  exact ⟨cut.1,cut.2.1,pre.trans cut.2.2⟩

end EscapeSite

namespace FossilPacketMode

theorem Peel.carried {g : FossilPacketMode} {k : ℕ} {s t : EscapeSite d n}
    (path : g.Peel k s t) (pos : 0 < k) (B : EntriesBounded s.pre) (S : g.PureSuffix k s) :
    Stable (t.pre.take (t.h-1)) ∧ EntriesBounded (t.pre.take (t.h-1)) ∧
      s.pre <+: t.pre.take (t.h-1) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨u,bu,su,rfl⟩ := S
    obtain ⟨x,p,q⟩ := path
    have c := p.carried B
    by_cases h : 0 < k
    · obtain ⟨bx,sx⟩ := p.base bu (g.pureSuffix_copy k) su
      obtain ⟨st,bd,pre⟩ := ih q h bx sx
      exact ⟨st,bd,c.2.2.trans ((List.take_prefix ..).trans pre)⟩
    · obtain rfl : k=0 := by omega
      change x=t at q
      exact q ▸ c

/-- Recover a bounded site at the original owner. Its end is the new
owner, and its prefix includes the whole run before any peels. -/
theorem Peel.caller {g : FossilPacketMode} {k : ℕ} {u t : EscapeSite d n}
    (path : g.Peel k (g.pushRun u k) t) (pos : 0 < k) (B : EntriesBounded u.pre) :
    ∃ w : EscapeSite d n, EntriesBounded w.pre ∧ w.h=u.h ∧ w.v=t.h ∧
      w.pre=t.pre.take (t.h-1) ∧ (g.pushRun u k).pre <+: w.pre ∧ u.v+3*k ≤ t.h := by
  obtain ⟨st,bd,pre⟩ := path.carried pos (g.pushRun_bound u B k) (g.pushRun_suffix u B k)
  let U := t.pre.take (t.h-1)
  have size := t.size
  have lo := t.dh
  have hi := t.hv
  have len : U.length+1 = t.h := by
    simp [U,min_eq_left (by omega : t.h-1 ≤ t.pre.length)]; omega
  have bound : u.v+3*k ≤ t.h := by
    rw [←g.pushRun_v,←(g.pushRun u k).size,←len]
    exact Nat.succ_le_succ pre.length_le
  have ch : TerminalOwnerChain U d n := by
    apply TerminalOwnerChain.cut (S:=t.activeRows) _ (by omega)
    rw [show U++t.activeRows=t.pre from List.take_append_drop ..]
    exact t.chain
  have first : ∃ xs, U = ([0,1,2],1)::xs := by
    obtain ⟨xs,p⟩ := t.starts
    exact ⟨xs.take (t.h-2),by rw [show U=t.pre.take (t.h-1) from rfl,p,
      show t.h-1=t.h-2+1 by omega]; rfl⟩
  exact ⟨⟨U,u.h,t.h,u.dh,by have := u.hv; omega,len,st,ch,first⟩,bd,rfl,rfl,rfl,pre,bound⟩

theorem cap_injective (g : FossilPacketMode) :
    Function.Injective (g.cap (d:=d) (n:=n)) := by
  intro u v eq
  have h := congrArg EscapeSite.h eq
  rw [g.cap_h,g.cap_h] at h
  have p := congrArg EscapeSite.pre eq
  rw [g.cap_pre,g.cap_pre,h] at p
  have len : u.pre.length=v.pre.length := by have := u.size; have := v.size; omega
  have pre := congrArg (List.take u.pre.length) p
  rw [List.take_left,len,List.take_left] at pre
  rw [pre] at p
  have f := List.append_cancel_left p
  have own : u.h=v.h := by
    cases g <;> simp [front,anchorOnlyBlock,escapeLink] at f <;> tauto
  exact EscapeSite.ext_pre_h pre own

theorem cap_exit {g : FossilPacketMode} {u v : EscapeSite d n}
    (exit : (g.cap u).BareExit (g.cap v)) (B : EntriesBounded u.pre) :
    EntriesBounded v.pre ∧ v.h=u.h ∧ ∃ S, v.pre=u.pre++S ∧ FossilPackets g d u.h u.v S := by
  have b : EntriesBounded (g.cap u).pre := g.push_bound u B
  have I := packetScope_controlledCopyInvariant (d:=d) (n:=n) g u.h u.pre
  obtain ⟨w,bw,hw,⟨S,pre,ps⟩,e⟩ :=
    exit.preserves_controlled b I ⟨u,B,rfl,FossilTape.refl _ _ _ _,rfl⟩
  obtain rfl := g.cap_injective e
  rw [u.size] at ps
  exact ⟨bw,hw,S,pre,ps⟩

/-- The complete return after the positive choice numbered m+1. -/
def CapReturn (g : FossilPacketMode) (u : EscapeSite d n) (m : ℕ) (t : EscapeSite d n) : Prop :=
  ∃ v, (g.cap u).BareExit (g.cap v) ∧ g.Peel (2^(m+1)-1) (g.pushRun v (2^(m+1)-1)) t

/-- A nonminimal gap choice taken strictly before the last peel. -/
def CapInterrupt (g : FossilPacketMode) (u t : EscapeSite d n) : Prop :=
  g=gapThree ∧ ∃ v m i x j, (g.cap u).BareExit (g.cap v) ∧ i < 2^(m+1)-1 ∧
    g.Peel i (g.pushRun v (2^(m+1)-1)) x ∧ x.SideExit j t

theorem CapReturn.shape {g : FossilPacketMode} {u t : EscapeSite d n} {m : ℕ}
    (ret : g.CapReturn u m t) (B : EntriesBounded u.pre) :
    EntriesBounded t.pre ∧ ∃ (w : EscapeSite d n) (S : Pat) (off : ℕ),
      EntriesBounded w.pre ∧ w.h=u.h ∧ w.v=t.h ∧ w.pre=t.pre.take (t.h-1) ∧
      (g.cap u).pre <+: w.pre ∧ FossilPackets g d u.h u.v S ∧
      u.v+S.length+3*(2^(m+1)-1) ≤ t.h ∧ t.h=u.h+off ∧
      t.pre=w.pre++(u.activeRows++S).map (mapRow (sh u.h off)) ∧
      t.v-t.h=u.v-u.h+S.length := by
  obtain ⟨v,exit,path⟩ := ret
  obtain ⟨bv,hv,S,pv,ps⟩ := cap_exit exit B
  obtain ⟨bt,span⟩ := pushRun_endpoint path bv
  obtain ⟨off,ht,act⟩ := path.activeShift bv
  have pos : 0 < (2:ℕ)^(m+1)-1 := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  obtain ⟨w,bw,hw,vw,pw,pre,bound⟩ := path.caller pos bv
  have pc : (g.cap v).pre <+: (g.pushRun v (2^(m+1)-1)).pre := by
    generalize 2^(m+1)-1 = k at pos ⊢
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact List.prefix_refl _
      | succ k =>
        apply (ih (by omega)).trans
        change _ <+: (g.cap _).pre
        rw [g.cap_pre]
        exact List.prefix_append ..
  have cu := (exit.carried (g.push_bound u B)).2
  have L := v.size
  rw [pv,List.length_append] at L
  have := u.size
  have := u.hv
  refine ⟨bt,w,S,off,bw,hw.trans hv,vw,pw,cu.trans (pc.trans pre),ps,by omega,by omega,?_,by omega⟩
  rw [show v.activeRows=v.pre.drop (v.h-1) from rfl,pv,hv,List.drop_append_of_le_length (by omega)] at act
  rw [pw,←show t.activeRows=(u.activeRows++S).map (mapRow (sh u.h off)) from act]
  exact (List.take_append_drop ..).symm

theorem Peel.bounded_of_le {g : FossilPacketMode} {u t : EscapeSite d n} {k i : ℕ}
    (path : g.Peel i (g.pushRun u k) t) (B : EntriesBounded u.pre) (le : i ≤ k) :
    EntriesBounded t.pre := by
  have sub {r j : ℕ} {s : EscapeSite d n} (h : j ≤ r) (S : g.PureSuffix r s) :
      g.PureSuffix j s := by
    induction j generalizing r s with
    | zero => trivial
    | succ j ih =>
      cases r with
      | zero => omega
      | succ r =>
        obtain ⟨a,ba,sa,rfl⟩ := S
        exact ⟨a,ba,ih (by omega : j ≤ r) sa,rfl⟩
  exact (peel_span path (g.pushRun_bound _ B _) (sub le (g.pushRun_suffix _ B _))).1

/-- Exact caller obligations. The interrupted branches are empty for
anchors. At a completed gap return all choices belong to the caller. -/
theorem anchor_cap_rank_iff_returns (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) :
    anchors.Ranked (g.cap u) ↔
      (∀ m t, g.CapReturn u m t → g.Ranked t) ∧
      (∀ t, g.CapInterrupt u t → anchors.Ranked t) := by
  have b : EntriesBounded (g.cap u).pre := g.push_bound u B
  rw [Ranked,EscapeSite.anchor_continuation_rank_iff_bareExit _ b]
  constructor
  · intro all
    constructor
    · rintro m t ⟨v,exit,path⟩
      have bv := (cap_exit exit B).1
      exact ((g.cap_rank_iff_remainders v bv).mp (all _ exit) m).1 t path
    · rintro t ⟨rfl,v,m,i,x,j,exit,lt,path,side⟩
      have bv := (cap_exit exit B).1
      have bx := path.bounded_of_le bv lt.le
      have sides := ((gapThree.cap_rank_iff_remainders v bv).mp (all _ exit) m).2 i lt x path
      exact (x.nonminimal_rank_iff bx j).mp (sides j) t side
  · rintro ⟨ends,interrupt⟩ z exit
    have I := packetScope_controlledCopyInvariant (d:=d) (n:=n) g u.h u.pre
    obtain ⟨v,bv,_,_,rfl⟩ :=
      exit.preserves_controlled b I ⟨u,B,rfl,FossilTape.refl _ _ _ _,rfl⟩
    apply (g.cap_rank_iff_remainders v bv).mpr
    intro m
    refine ⟨fun t path => ends m t ⟨v,exit,path⟩,?_⟩
    intro i lt x path
    cases g with
    | anchors => trivial
    | gapThree =>
      have bx := path.bounded_of_le bv lt.le
      intro j
      exact (x.nonminimal_rank_iff bx j).mpr fun t side =>
        interrupt t ⟨rfl,v,m,i,x,j,exit,lt,path,side⟩

/-- Neither owner, prefix length, nor the original caller's active span
can decrease on a complete return. The new owner is at or beyond the cap end. -/
theorem CapReturn.growth {g : FossilPacketMode} {u t : EscapeSite d n} {m : ℕ}
    (ret : g.CapReturn u m t) (B : EntriesBounded u.pre) :
    (g.cap u).v ≤ t.h ∧ (g.cap u).h < t.h ∧
      (g.cap u).pre.length < t.pre.length ∧ u.v-u.h ≤ t.v-t.h := by
  obtain ⟨_,w,_,_,_,_,vw,_,p,_,_,_,_,span⟩ := ret.shape B
  have := p.length_le
  have := w.size
  have := t.size
  have := t.hv
  have := (g.cap u).size
  have := (g.cap u).hv
  omega

end FossilPacketMode
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.Peel.caller
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.CapReturn.shape
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.CapReturn.growth
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.anchor_cap_rank_iff_returns
