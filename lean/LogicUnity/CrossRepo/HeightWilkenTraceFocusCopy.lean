import LogicUnity.CrossRepo.HeightWilkenTraceFocus

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Comparison of distinguished positions

Move the entire source into the target room, with its distinguished
point at or below the target's. Descending into a skipped vertex can
only lower the bound on that point. A matched vertex splits the
interval into an interior prefix, chosen path and terminal suffix.
-/

variable (hR : presents (· ≤ 2) false R)
include hR

theorem Focus.copy {xs ys : Path} (g : Room R A i u y)
    (vs : GoodPath N i xs) (vt : GoodPath N i ys)
    (p : Focus R A i ys u y x) (h : Gap (SideLE (TagLE N)) xs ys) :
    ∃ z ≤ x, Focus R A i xs u y z := by
  induction h generalizing A i u y x with
  | nil => exact ⟨0, zero_le, .nil p.le⟩
  | @skip k j L M xs ys kj _ ih =>
    cases p with
    | cons ji l q t r a row dy =>
      have g' := g.install hR ji l q ((t.le.trans r.le).trans a.le) row dy
      obtain ⟨z,lz,f⟩ := ih (g'.fit hR t.le r.le a.le) (vs.change (kj.trans (Nat.le_succ j)))
        vt.parts.2.2.2.1 r
      exact ⟨z,lz.trans (le_max_right ..),
        f.change (fun _ h => install_before (lt_of_lt_of_le h kj)) vs.parts.1
          (l.le.trans t.le) (a.le.trans dy)⟩
  | @take j L M xs ys m z ih =>
    cases p with
    | @cons _ _ _ _ _ _ c _ _ _ _ _ ji l q t r a row dy =>
      obtain ⟨_,_,ls,sx,e⟩ := vs.parts
      obtain ⟨_,_,lt,ty,_⟩ := vt.parts
      have g' := g.install hR ji l q ((t.le.trans r.le).trans a.le) row dy
      obtain ⟨b,lb,f⟩ := ih (g'.fit hR t.le r.le a.le) sx ty r
      exact ⟨max c b,max_le_max le_rfl lb,
        .cons ji l q (g'.copy_before hR ls.1 lt.1 t e (fun n => (r.lt n).trans_le a.le) m.1 z)
          f (TailRun.copy hR (g'.advance (t.le.trans r.le)) ls.2 lt.2 a m.2) row dy⟩

theorem Marked.copy {s t : Descriptor Trace} (g : Room R A i u y)
    (vs : GoodMark N i s) (vt : GoodMark N i t)
    (p : Marked R A i t u y x) (h : DescriptorLE (TagLE N) s t) :
    ∃ z ≤ x, Marked R A i s u y z := by
  obtain ⟨e,w,l,z,r⟩ := p
  obtain ⟨b,lb,f⟩ := Focus.copy hR (g.fit hR l.le z.le r.le) vs.2.1 vt.2.1 z h.2
  exact ⟨b,lb,e,w,g.copy hR vs.1.1 vt.1.1 l ((z.lt vt.2.2).trans_le r.le) h.1.1,
    f,TailRun.copy hR (g.advance (l.le.trans z.le)) vs.1.2 vt.1.2 r h.1.2⟩

theorem Marked.copy_zero {s t : Descriptor Trace}
    (vs : GoodMark N 0 s) (vt : GoodMark N 0 t)
    (p : Marked R A 0 t u y x)
    (h : DescriptorLE (· ≤ ·) (encode N s) (encode N t)) :
    ∃ z ≤ x, Marked R A 0 s u y z :=
  Marked.copy hR (Room.zero ..) vs vt p (descriptor_of_encode h)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Focus.copy
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Marked.copy
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Marked.copy_zero

