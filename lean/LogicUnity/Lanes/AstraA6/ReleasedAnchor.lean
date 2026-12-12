import LogicUnity.Lanes.AstraA6.OwnerRelease

/-! After the two tape reductions, all remaining anchor requests
carry the old prefix below the new owner. The active part is exactly
the translated suffix at the released external owner. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace FossilPacketMode

theorem PartialRun.carries {g : FossilPacketMode} {u v : EscapeSite d n}
    (h : g.PartialRun u v) (b : EntriesBounded u.pre) : u.pre <+: v.pre := by
  obtain ⟨m,i,le,path⟩ := h
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
  have add (j : ℕ) : g.pushRun u (k+j) = g.pushRun (g.pushRun u k) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.add_succ,pushRun,ih]; rfl
  have pre (j : ℕ) : u.pre <+: (g.pushRun u j).pre := by
    induction j with
    | zero => exact List.prefix_refl _
    | succ j ih =>
      apply ih.trans
      change _ <+: (g.cap _).pre
      rw [cap_pre]
      exact List.prefix_append ..
  rw [eq,Nat.add_comm,add] at path
  by_cases pos : 0 < i
  · obtain ⟨w,_,_,_,e,pr,_⟩ := path.caller pos (g.pushRun_bound u b k)
    rw [←add,e] at pr
    exact (pre _).trans (pr.trans (List.take_prefix ..))
  · obtain rfl : i = 0 := by omega
    change g.pushRun u k = v at path
    exact path ▸ pre k

theorem Drain.carries {g : FossilPacketMode} {u v : EscapeSite d n}
    {I : EscapeSite d n → Prop} {x : MixedArchiveIndex} {side : Bool}
    (h : g.Drain I u x side v) (b : EntriesBounded u.pre) (a : I u)
    {p : Pat} (kept : ∀ s, I s → p <+: s.pre) : p <+: v.pre := by
  induction h with
  | push _ _ bv av _ ih | pop _ _ _ _ bv av _ ih => exact ih bv av
  | finish path =>
    obtain ⟨m,path⟩ := path
    exact (kept _ a).trans (PartialRun.carries ⟨m,_,le_rfl,path⟩ b)
  | @side u v xs mode path =>
    exact (kept _ a).trans ((g.archiveTape_prefix u xs).trans
      (path.carries (g.archiveTape_bound _ _ b)))

end FossilPacketMode

namespace EscapeSite

variable {u v t s : EscapeSite d n} {five side : Bool}

theorem fourCap_injective (five : Bool) :
    Function.Injective (fun s : EscapeSite d n => s.fourCap five) := by
  intro a b eq
  have hv := congrArg EscapeSite.h eq
  have ep := congrArg EscapeSite.pre eq
  dsimp only at hv ep
  rw [fourCap_h,fourCap_h] at hv
  rw [fourCap_pre,fourCap_pre] at ep
  have len : a.pre.length = b.pre.length := by have := a.size; have := b.size; omega
  have p := congrArg (List.take a.pre.length) ep
  rw [List.take_left,len,List.take_left] at p
  rw [p] at ep
  have f := List.append_cancel_left ep
  apply ext_pre_h p
  cases five <;> simp [fourRows,pureAnchorSpine,shiftedFiveSpine,escapeLink] at f <;> tauto

theorem Stage.carries (h : u.Stage five side t) (b : u.FourBound) : u.pre <+: t.pre := by
  have sub {s v : EscapeSite d n} (e : u.SevenOutlet five false (s.fourCap five))
      (r : s.Release five v) : u.pre <+: v.pre := by
    obtain ⟨w,_,_,p,_,eq⟩ := e.four b
    obtain rfl := fourCap_injective five eq
    obtain ⟨_,_,_,_,_,q,_⟩ := r
    rw [fourCap_pre] at q
    exact p.trans ((List.prefix_append ..).trans q)
  cases h with
  | early e =>
    obtain ⟨_,_,_,_,path⟩ := e
    apply path.carries ((u.four_bound_iff five).mpr b) ⟨u,rfl,List.prefix_refl _,rfl⟩
    rintro _ ⟨a,_,p,rfl⟩
    rw [fourCap_pre]
    exact p.trans (List.prefix_append ..)
  | gap e r _ =>
    rw [cap_pre]
    exact (sub e r).trans (List.prefix_append ..)
  | through e r out =>
    obtain ⟨_,_,_,_,path⟩ := out
    exact path.carries r.bound (Kept.refl _) (fun _ p => (sub e r).trans p.2.1)

/-- A direct anchor return has a bounded cut below its new owner
and preserves the entire released span, with no compression. -/
theorem Stage.released (h : u.Stage five false t) (b : u.FourBound) :
    EntriesBounded t.pre ∧ Stable (t.pre.take (t.h-1)) ∧ EntriesBounded (t.pre.take (t.h-1)) ∧
    ∃ s v : EscapeSite d n, s.Release five v ∧ u.pre <+: s.pre ∧ s.h = u.h ∧
      v.h = u.h ∧ v.pre <+: t.pre.take (t.h-1) ∧ v.ActiveShift t ∧
      u.v+11 ≤ v.v ∧ v.v+3 ≤ t.h ∧ t.v-t.h = v.v-u.h := by
  cases h with
  | @through s v t side e r out =>
    obtain ⟨w,_,hs,ps,len,eq⟩ := e.four b
    obtain rfl := fourCap_injective five eq
    have leaf := out.leaf r.bound v.kept_copy (Kept.refl _)
    have shift : v.ActiveShift t := leaf.2.1
    obtain ⟨x,_,⟨_,px,_⟩,_,pt,st,bt,lt⟩ := out.last r.bound (Kept.refl _)
    have hv : v.h = u.h ∧ (s.fourCap five).pre <+: v.pre := by
      obtain ⟨_,_,_,_,hv,q,_⟩ := r
      exact ⟨hv.trans hs,q⟩
    refine ⟨leaf.1,st,bt,s,v,r,ps,hs,hv.1,px.trans pt,shift,?_,?_,?_⟩
    · have := hv.2.length_le
      have := (s.fourCap five).size
      have := v.size
      have eq : (s.fourCap five).v = s.v+4 := by cases five <;> rfl
      omega
    · have := px.length_le
      have := v.size
      have := x.size
      omega
    · obtain ⟨_,_,eq⟩ := shift
      have L := congrArg List.length eq
      simp only [activeRows,List.length_drop,List.length_map] at L
      have := v.size
      have := t.size
      have := t.dh
      have := u.dh
      omega

end EscapeSite
end LogicUnity.Lanes.AstraA6
