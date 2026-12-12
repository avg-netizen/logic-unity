import LogicUnity.Lanes.AstraA6.CapDrain

/-! Eliminate the recovered four-row block and then the last
three-row cap. The material above the original owner becomes the
active suffix of the next anchor, translated past the whole cut. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

def Kept (s t : EscapeSite d n) : Prop :=
  s.ActiveShift t ∧ s.pre <+: t.pre ∧
    ∀ I : EscapeSite d n → Prop, CopyInvariant I → I s → I t

theorem Kept.refl (s : EscapeSite d n) : s.Kept s :=
  ⟨.refl _,List.prefix_refl _,fun _ _ h => h⟩

theorem kept_copy (s : EscapeSite d n) : CopyInvariant s.Kept := by
  rintro x ⟨shift,pre,all⟩ bx T st bd m
  obtain ⟨z,bz,sz,hz,vz,e⟩ := s.activeShift_copy x shift bx T st bd m
  have sub := (positive_copy_cut (t:=x) (z:=z) (m:=m) st bd hz e).2.2
  refine ⟨z,bz,⟨sz,pre.trans ((List.prefix_append _ T).trans (sub.trans (List.take_prefix ..))),?_⟩,hz,vz,e⟩
  intro I C h
  obtain ⟨y,_,iy,hy,_,ey⟩ := C x (all I C h) bx T st bd m
  have eq := ext_pre_h (List.append_cancel_right (Option.some.inj (ey.symm.trans e))) (hy.trans hz.symm)
  exact eq ▸ iy

/-- The cut under the internal owner has carried every old row.
The next three-row cap is based at that cut. -/
def Release (s : EscapeSite d n) (five : Bool) (v : EscapeSite d n) : Prop :=
  let g := fourMode five
  let fuel := if five then 1+(n+1) else 2+n+1
  ∃ (z : EscapeSite d n) (j : ℕ), (s.fourCap five).BareExit z ∧ EntriesBounded v.pre ∧
    v.h = s.h ∧ (s.fourCap five).pre <+: v.pre ∧ z.pre <+: v.pre ∧
    v.v = z.h+4*(2^(j+1)-1) ∧
    E (z.olderStemCut 0) (j+1) = some (v.fourCap five).pre ∧
    (E (z.olderStemCut 0) (j+1)).bind (moves fuel) = some (g.continuation (g.cap v))

variable {s u v t : EscapeSite d n} {five side : Bool}

theorem release_iff (s : EscapeSite d n) (five : Bool) (b : s.FourBound) :
    anchors.Ranked (s.fourCap five) ↔
      ∀ v, s.Release five v → (fourMode five).Ranked ((fourMode five).cap v) := by
  have B := (s.four_bound_iff five).mpr b
  have f := s.fourCap_from five
  constructor
  · rintro rank v ⟨z,j,ex,_,_,_,_,_,_,e⟩
    obtain ⟨_,r⟩ := (anchor_continuation_rank_iff_bareExit _ B).mp rank z ex
    obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨a,_,h⟩ := below_E j (z.olderStemCut_case 0) cp r
    exact ⟨a,(moves_rank_iff mv).mp h⟩
  · intro all
    apply (f.rank_iff_bare_children B).mpr
    intro z ex j
    obtain ⟨bz,fz,pre,_⟩ := f.bareExit B ex
    obtain ⟨v,bv,h,sub,eq,cp,mv⟩ := fz.bare_child bz j
    have e := Option.bind_eq_some_iff.mpr ⟨_,cp,mv⟩
    rw [cap_h] at eq
    exact ⟨v,bv,h,sub,by rw [cap_h,eq],e,all v ⟨z,j,ex,bv,h,pre.trans sub,sub,eq,cp,e⟩⟩

/-- One complete reduction of a seven-row anchor. The two ways to
branch off are an interrupted archive and a gap at the released cap. -/
inductive Stage (u : EscapeSite d n) (five : Bool) : Bool → EscapeSite d n → Prop
  | early {t : EscapeSite d n} (h : u.SevenOutlet five true t) : Stage u five true t
  | gap {s v : EscapeSite d n} (h : u.SevenOutlet five false (s.fourCap five)) (r : s.Release five v)
      (mode : five = true) : Stage u five true (gapThree.cap v)
  | through {s v t : EscapeSite d n} {side : Bool} (h : u.SevenOutlet five false (s.fourCap five)) (r : s.Release five v)
      (out : (fourMode five).Outlet v.Kept v side t) : Stage u five side t

theorem Release.bound (r : s.Release five v) : EntriesBounded v.pre := by
  obtain ⟨_,_,_,b,_⟩ := r
  exact b

theorem Stage.side_case (h : u.Stage five true t) (b : u.FourBound) :
    five = true ∧ EntriesBounded t.pre := by
  cases h with
  | early e => exact e.side_case b
  | gap _ r mode => exact ⟨mode,gapThree.push_bound _ r.bound⟩
  | through _ r out =>
    obtain ⟨bt,mode⟩ := out.leaf r.bound (kept_copy _) (.refl _)
    exact ⟨by cases five <;> first | rfl | contradiction,bt⟩

theorem seven_iff_stage (b : u.FourBound) (five : Bool) :
    anchors.Ranked (u.seven five) ↔ ∀ side t, u.Stage five side t → LeafRank side t := by
  rw [seven_iff_outlet b]
  constructor
  · intro all side t h
    have released {s v : EscapeSite d n} (e : u.SevenOutlet five false (s.fourCap five))
        (r : s.Release five v) : (fourMode five).Ranked ((fourMode five).cap v) := by
      have bound := (Outlet.leaf e ((u.four_bound_iff five).mpr b) (u.fourCone_copy five)
        ⟨u,rfl,List.prefix_refl _,rfl⟩).1
      exact (release_iff s five ((s.four_bound_iff five).mp bound)).mp (all _ _ e) v r
    cases h with
    | early e => exact all _ _ e
    | gap e r mode =>
      have rank := ((fourMode five).ranked_split _).mp (released e r)
      subst five
      exact rank.1
    | through e r out =>
      have rank := ((fourMode five).ranked_split _).mp (released e r)
      exact (anchor_cap_iff_outlet _ (kept_copy _) r.bound (.refl _)).mp
        rank.2 _ _ out
  · rintro all (_|_) t e
    · obtain ⟨s,bs,_,_,_,rfl⟩ := e.four b
      apply (release_iff s five (fourBound_of_bound bs)).mpr
      intro v r
      apply (ranked_split _ _).mpr
      refine ⟨?_,(anchor_cap_iff_outlet _ v.kept_copy r.bound (.refl _)).mpr
        (fun _ _ out => all _ _ (.through e r out))⟩
      cases five
      · trivial
      · exact all _ _ (.gap e r rfl)
    · exact all _ _ (.early e)

end EscapeSite
end LogicUnity.Lanes.AstraA6
