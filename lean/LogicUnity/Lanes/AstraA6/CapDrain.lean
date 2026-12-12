import LogicUnity.Lanes.AstraA6.TapeDrain
import LogicUnity.Lanes.AstraA6.TapeHistory

/-! A cap can be removed in either mode. All anchor leaves are
translations of the underlying caller, with its whole prefix
strictly below the new owner. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace FossilPacketMode

/-- Require an actual bare exit. The stored word records both a
nonempty first packet and the last outer replacement. -/
def Outlet (g : FossilPacketMode) (I : EscapeSite d n → Prop) (u : EscapeSite d n)
    (side : Bool) (v : EscapeSite d n) : Prop :=
  ∃ xs : List ArchiveMark,
    (∀ m ∈ xs ++ [⟨[],1⟩], m.Proper) ∧
    (∃ w k before after, w ≠ [] ∧ 0 < k ∧
      xs = (ArchiveMark.mk w k :: before) ++ ⟨[0],0⟩ :: after ∧
      ∀ m ∈ after, m.word = [] ∧ 0 < m.stems) ∧
    (g.cap u).BareExit (g.cap (g.archiveTape u (xs ++ [⟨[],1⟩]))) ∧
    g.Drain I u ⟨xs ++ [⟨[],1⟩],⟨[],0⟩⟩ side v

variable {I : EscapeSite d n → Prop} {u v : EscapeSite d n}
    {g : FossilPacketMode} {x : MixedArchiveIndex} {side : Bool}

theorem anchor_cap_iff_outlet (g : FossilPacketMode) (C : CopyInvariant I)
    (b : EntriesBounded u.pre) (a : I u) :
    anchors.Ranked (g.cap u) ↔ ∀ side v, g.Outlet I u side v → LeafRank side v := by
  rw [Ranked,EscapeSite.anchor_continuation_rank_iff_bareExit (g.cap u) (g.push_bound u b)]
  constructor
  · rintro all side v ⟨xs,_,_,ex,h⟩
    exact h.forward b (all _ ex)
  · intro all z ex
    obtain ⟨xs,p,hist,rfl⟩ := bareExit_unit_history g u b ex
    exact (tapeCut_rank_iff_drain (g:=g) (x:=⟨xs++[⟨[],1⟩],⟨[],0⟩⟩) C b a p).mpr
      fun s v h => all s v ⟨xs,p,hist,ex,h⟩

theorem Outlet.leaf (h : g.Outlet I u side v) (b : EntriesBounded u.pre)
    (C : CopyInvariant I) (a : I u) :
    EntriesBounded v.pre ∧ (if side then g = gapThree else I v) := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact h.leaf b C a

theorem Drain.final_run (h : g.Drain I u x side v) (b : EntriesBounded u.pre)
    (a : I u) (last : side = false) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ I t ∧ g.Full t v := by
  induction h with
  | push _ _ bv av _ ih | pop _ _ _ _ bv av _ ih => exact ih bv av last
  | finish path => exact ⟨_,b,a,path⟩
  | side => contradiction

theorem Outlet.last (h : g.Outlet I u false v) (b : EntriesBounded u.pre) (a : I u) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ I t ∧ t.ActiveShift v ∧
      t.pre <+: v.pre.take (v.h-1) ∧ Stable (v.pre.take (v.h-1)) ∧
      EntriesBounded (v.pre.take (v.h-1)) ∧ t.v+3 ≤ v.h := by
  obtain ⟨_,_,_,_,h⟩ := h
  obtain ⟨t,bt,it,m,path⟩ := h.final_run b a rfl
  have pos : 0 < (2:ℕ)^(m+1)-1 := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  obtain ⟨w,bw,_,_,e,pre,len⟩ := path.caller pos bt
  have pushed (k : ℕ) : t.pre <+: (g.pushRun t k).pre := by
    induction k with
    | zero => exact List.prefix_refl _
    | succ k ih =>
      apply ih.trans
      change _ <+: (g.cap _).pre
      rw [cap_pre]
      exact List.prefix_append ..
  exact ⟨t,bt,it,path.activeShift bt,(pushed _).trans (show _ <+: v.pre.take (v.h-1) by rw [← e]; exact pre),
    e ▸ w.stable,e ▸ bw,by omega⟩

end FossilPacketMode

namespace EscapeSite

/-- Permit a forward reference at the initial predecessor.
The final full run will certify the cut independently. -/
def FourCone (u : EscapeSite d n) (five : Bool) (z : EscapeSite d n) : Prop :=
  ∃ s : EscapeSite d n, s.h = u.h ∧ u.pre <+: s.pre ∧ z = s.fourCap five

theorem fourCone_copy (u : EscapeSite d n) (five : Bool) : CopyInvariant (u.FourCone five) := by
  rintro t ⟨s,ha,pre,e⟩ B T st bd m
  obtain ⟨z,v,bz,_,hv,sub,cap,hz,vz,cp⟩ := s.four_copy t five e B T st bd m
  have ext : s.pre <+: t.pre := by rw [e,fourCap_pre]; exact List.prefix_append ..
  exact ⟨z,bz,⟨v,hv.trans ha,pre.trans (ext.trans ((List.prefix_append ..).trans sub)),cap⟩,
    hz,vz,cp⟩

def SevenOutlet (u : EscapeSite d n) (five : Bool) :=
  (fourMode five).Outlet (u.FourCone five) (u.fourCap five)

variable {u v : EscapeSite d n} {five side : Bool}

theorem seven_iff_outlet (b : u.FourBound) (five : Bool) :
    anchors.Ranked (u.seven five) ↔ ∀ side v, u.SevenOutlet five side v → LeafRank side v :=
  anchor_cap_iff_outlet _ (u.fourCone_copy five) ((u.four_bound_iff five).mpr b)
    ⟨u,rfl,List.prefix_refl _,rfl⟩

theorem SevenOutlet.side_case (h : u.SevenOutlet five true v) (b : u.FourBound) :
    five = true ∧ EntriesBounded v.pre := by
  obtain ⟨bv,mode⟩ := Outlet.leaf h ((u.four_bound_iff five).mpr b) (u.fourCone_copy five)
    ⟨u,rfl,List.prefix_refl _,rfl⟩
  exact ⟨by cases five <;> first | rfl | contradiction,bv⟩

theorem SevenOutlet.four (h : u.SevenOutlet five false v) (b : u.FourBound) :
    ∃ s : EscapeSite d n, EntriesBounded s.pre ∧ s.h = u.h ∧ u.pre <+: s.pre ∧
      u.v+7 ≤ s.v ∧ v = s.fourCap five := by
  obtain ⟨t,bt,⟨a,ha,pa,rfl⟩,⟨j,hj,e⟩,p,st,bd,len⟩ :=
    Outlet.last h ((u.four_bound_iff five).mpr b) ⟨u,rfl,List.prefix_refl _,rfl⟩
  rw [fourCap_h] at hj
  rw [fourCap_active,fourCap_h] at e
  have f : a.FourFrom v five := ⟨j,hj,e⟩
  obtain ⟨s,bs,hs,ps,eq⟩ := f.decompose st bd
  have pre : a.pre <+: s.pre := by
    rw [ps]
    exact (show a.pre <+: (a.fourCap five).pre by rw [fourCap_pre]; exact List.prefix_append ..).trans p
  have av : (a.fourCap five).v = a.v+4 := by cases five <;> rfl
  have sv : v.h = s.v := by rw [eq,fourCap_h]
  have := pa.length_le
  have := u.size
  have := a.size
  exact ⟨s,bs,hs.trans ha,pa.trans pre,by omega,eq⟩

end EscapeSite
end LogicUnity.Lanes.AstraA6
