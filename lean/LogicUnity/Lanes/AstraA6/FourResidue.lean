import LogicUnity.Lanes.AstraA6.BORelease

/-! A positive release leaves at least one complete four-row packet
at the external owner. This also holds after translating that owner. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

def backed (s : EscapeSite d n) (five : Bool) :=
  (fourFrame five).archivePacket s ⟨[],0⟩

theorem backed_pre (s : EscapeSite d n) (five : Bool) :
    (s.backed five).pre = (s.fourCap five).pre := by
  change (((fourFrame five).cap s).walkPairWord []).olderStems 0 = _
  simp only [walkPairWord_nil,olderStems,fixedStemRows,List.append_nil]
  rfl

theorem backed_width (s : EscapeSite d n) (five : Bool) :
    (s.backed five).v - (s.backed five).h = s.v-s.h+4 := by
  have size := (s.backed five).size
  rw [backed_pre] at size
  have e : (s.fourCap five).v = s.v+4 := by cases five <;> rfl
  have := (s.fourCap five).size
  have := s.hv
  rw [show (s.backed five).h = s.h from rfl]
  omega

def Backing (five : Bool) (s : EscapeSite d n) : Prop :=
  ∃ a : EscapeSite d n, EntriesBounded a.pre ∧ s = a.backed five

variable {s v t u : EscapeSite d n} {five : Bool}

theorem Kept.backing (q : s.Kept t) (h : Backing five s) : Backing five t := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨x,bx,_,e⟩ := q.2.2 _ ((fourFrame five).tape_copy [⟨[],0⟩] a.kept_copy)
    ⟨a,b,.refl _,rfl⟩
  exact ⟨x,bx,e⟩

theorem Release.backing (r : s.Release five v) (b : EntriesBounded s.pre) :
    Backing five v := by
  obtain ⟨z,j,ex,_,_,_,_,_,cp,_⟩ := r
  obtain ⟨a,ba,_,_,rfl⟩ := ex.preserves ((s.four_bound_iff five).mpr (fourBound_of_bound b))
    (fourCap_copyInvariant five s.h s.pre) ⟨s,b,rfl,List.prefix_refl _,rfl⟩
  let F := fourFrame five
  let xs := List.replicate (2^(j+1)-1) (ArchiveMark.mk [] 0)
  let x := F.archiveTape a xs
  have e := F.archiveTape_exact_copy a ba [] 0 j
  simp only [walkPairWord_nil,olderStems,fixedStemRows,List.append_nil] at e
  have p : (v.fourCap five).pre = (x.fourCap five).pre := Option.some.inj (cp.symm.trans e)
  have len := congrArg List.length p
  have ev : (v.fourCap five).v = v.v+4 := by cases five <;> rfl
  have ex' : (x.fourCap five).v = x.v+4 := by cases five <;> rfl
  have hv : (v.fourCap five).h = (x.fourCap five).h := by
    rw [fourCap_h,fourCap_h]
    have := (v.fourCap five).size
    have := (x.fourCap five).size
    omega
  obtain eq := fourCap_injective five (ext_pre_h p hv)
  rw [eq]
  have pos : 0 < (2:ℕ)^(j+1)-1 := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  unfold x xs
  rw [hi,List.replicate_succ',F.archiveTape_snoc]
  exact ⟨_,F.archiveTape_bound a _ ba,rfl⟩

theorem Stage.backing (h : u.Stage five false t) (b : u.FourBound) :
    Backing five t := by
  cases h with
  | through e r out =>
    obtain ⟨s,bs,_,_,_,eq⟩ := e.four b
    obtain rfl := fourCap_injective five eq
    have kept := (out.leaf r.bound (kept_copy _) (.refl _)).2
    exact Kept.backing kept (r.backing bs)

theorem Kept.span (h : u.Kept t) : t.v-t.h = u.v-u.h := by
  obtain ⟨_,_,eq⟩ := h.1
  have L := congrArg List.length eq
  simp only [activeRows,List.length_drop,List.length_map] at L
  have := u.size
  have := t.size
  have := t.dh
  have := u.dh
  omega

end EscapeSite
end LogicUnity.Lanes.AstraA6
