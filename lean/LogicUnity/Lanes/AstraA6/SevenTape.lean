import LogicUnity.Lanes.AstraA6.SevenPaths
import LogicUnity.Lanes.AstraA6.SideTape

/-! Every completed seven-row return carries an actual bounded
predecessor followed by four rows and a nonempty marked tape. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace FossilPacketMode

theorem archiveTape_prefix (g : FossilPacketMode) (a : EscapeSite d n) (xs : List ArchiveMark) :
    a.pre <+: (g.archiveTape a xs).pre := by
  induction xs using List.reverseRecOn with
  | nil => exact List.prefix_refl _
  | append_singleton xs m ih =>
    rw [archiveTape_snoc]
    apply ih.trans
    let s := g.archiveTape a xs
    change s.pre <+: ((g.cap s).walkPairWord m.word).olderStems m.stems
    rw [EscapeSite.olderStems,EscapeSite.walkPairWord_rows,cap_pre,List.append_assoc,List.append_assoc]
    exact List.prefix_append ..

theorem CapReturn.tape {g : FossilPacketMode} {a t : EscapeSite d n} {m : ℕ}
    (r : g.CapReturn a m t) (B : EntriesBounded a.pre) :
    ∃ (b : EscapeSite d n) (xs : List ArchiveMark),
      EntriesBounded b.pre ∧ a.ActiveShift b ∧
      (∀ l ∈ xs ++ [⟨[],1⟩], l.Proper) ∧
      t = g.archiveTape b (xs ++ [⟨[],1⟩]) := by
  obtain ⟨v,exit,path⟩ := r
  obtain ⟨xs,p,e⟩ := bareExit_unit g a B exit
  have ev := g.cap_injective e
  obtain ⟨_,b,bb,h,eq⟩ := path.lift_base (cap_exit exit B).1
    (g.frame.tape_copy (xs ++ [ArchiveMark.mk [] 1]) a.activeShift_copy) ⟨a,B,.refl a,ev⟩
  exact ⟨b,xs,bb,h,p,eq⟩

/-- The translated four rows have a genuine predecessor even when the
original seven-row request only satisfied the four-row ceiling. -/
theorem CapReturn.seven_tape {u t : EscapeSite d n} {five : Bool} {m : ℕ}
    (r : (fourMode five).CapReturn (u.fourCap five) m t) (B : u.FourBound) :
    ∃ (v : EscapeSite d n) (xs : List ArchiveMark),
      EntriesBounded v.pre ∧ v.h = u.h ∧ (u.seven five).pre <+: v.pre ∧
      v.v = t.h ∧ (∀ l ∈ xs ++ [⟨[],1⟩], l.Proper) ∧
      t = (fourMode five).archiveTape (v.fourCap five) (xs ++ [⟨[],1⟩]) := by
  have b := (u.four_bound_iff five).mpr B
  obtain ⟨a,xs,_,⟨j,hj,e⟩,p,et⟩ := r.tape b
  obtain ⟨_,q,_,_,bq,_,_,cut,pre,_⟩ := r.shape b
  have h : u.FourFrom a five := by
    rw [EscapeSite.fourCap_h] at hj
    rw [EscapeSite.fourCap_active,EscapeSite.fourCap_h] at e
    exact ⟨j,hj,e⟩
  have own : t.h = a.h := by rw [et,archiveTape_h]
  have c : q.pre = a.pre.take (a.h-1) := by
    rw [cut,own,et]
    have pa := archiveTape_prefix (fourMode five) a (xs ++ [⟨[],1⟩])
    have fit : a.h-1 ≤ a.pre.length := by have := a.hv; have := a.size; omega
    obtain ⟨S,es⟩ := pa
    rw [←es,List.take_append_of_le_length fit]
  obtain ⟨v,bv,vh,pv,rfl⟩ := h.decompose (c ▸ q.stable) (c ▸ bq)
  refine ⟨v,xs,bv,vh,?_,?_,p,et⟩
  · rw [pv,←c]
    exact pre
  · rw [own,EscapeSite.fourCap_h]

end FossilPacketMode

namespace EscapeSite

/-- A concrete site carrying all the data needed for the next pop. -/
def StemTape (t : EscapeSite d n) (five : Bool) (v : EscapeSite d n)
    (xs : List ArchiveMark) (w : List ℕ) (k : ℕ) : Prop :=
  EntriesBounded v.pre ∧ (∀ l ∈ xs ++ [⟨w,k+1⟩], l.Proper) ∧
    t = (fourMode five).archiveTape (v.fourCap five) (xs ++ [⟨w,k+1⟩])

theorem SevenEnd.stemTape {t : EscapeSite d n} (h : t.SevenEnd) :
    ∃ five v xs, t.StemTape five v xs [] 0 := by
  obtain ⟨u,five,m,b,r⟩ := h.returned
  obtain ⟨v,xs,bv,_,_,_,p,e⟩ := r.seven_tape b
  exact ⟨five,v,xs,bv,p,e⟩

theorem StemTape.terminal {t v : EscapeSite d n} {five : Bool}
    {xs : List ArchiveMark} {w : List ℕ} {k : ℕ} (h : t.StemTape five v xs w k) :
    EntriesBounded t.pre ∧ 8 ≤ t.v-t.h ∧ ¬ Exposed t ∧ ¬ t.FourSpine := by
  obtain ⟨b,_,rfl⟩ := h
  let g := fourMode five
  have bound := (v.four_bound_iff five).mpr (fourBound_of_bound b)
  have hv : (v.fourCap five).v = v.v+4 := by cases five <;> rfl
  have size := (archiveTape_prefix g (v.fourCap five) xs).length_le
  have len := (g.archiveTape (v.fourCap five) xs).size
  have start := (v.fourCap five).size
  have large : 8 ≤ (g.archiveTape (v.fourCap five) (xs ++ [⟨w,k+1⟩])).v -
      (g.archiveTape (v.fourCap five) (xs ++ [⟨w,k+1⟩])).h := by
    rw [archiveTape_h,fourCap_h,archiveTape_snoc,archivePacket_v]
    dsimp only
    omega
  refine ⟨g.archiveTape_bound _ _ bound,large,archiveTape_stem_unexposed g _ _ _ _,?_⟩
  rintro ⟨s,j,_,shape⟩
  have size' := (g.archiveTape (v.fourCap five) (xs ++ [⟨w,k+1⟩])).size
  have d' := (g.archiveTape (v.fourCap five) (xs ++ [⟨w,k+1⟩])).dh
  dsimp only [g] at large size' d'
  rcases shape with e | e <;> have l := congrArg List.length e <;>
    rw [activeRows,List.length_drop,List.length_map] at l <;> change _ = 4 at l <;> omega

end EscapeSite
end LogicUnity.Lanes.AstraA6
