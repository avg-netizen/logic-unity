import LogicUnity.CrossRepo.HeightWilkenTraceEnds

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Copying a terminal path

Skipping a marker of rank at least j preserves the first j anchors.
At a matched marker the complete part ends inside the row-one reach
if there is a further child. Otherwise that part is empty by design.
-/

universe w
variable {α : Type w} {E : α → α → Prop}

theorem Gap.empty {xs : List (ℕ × α)} (h : Gap E xs []) : xs = [] := by
  cases h
  rfl

variable (hR : presents (· ≤ 2) false R)
include hR

theorem Room.copy_before (g : Room R A i u y) (vs : Legal N i s) (vt : Legal N i t)
    (p : Play R A i t u v) {xs ys : List (ℕ × α)}
    (e : xs = [] → s = .nil) (l : ys ≠ [] → v < y) (h : TagLE N s t)
    (z : Gap E xs ys) : Play R A i s u v := by
  by_cases b : ys = []
  · subst ys
    rw [e z.empty]
    exact .nil p.le
  · exact g.copy hR vs vt p (l b) h

theorem Ends.copy {xs ys : Stem} (g : Room R A i u y)
    (vs : GoodStem N i xs) (vt : GoodStem N i ys)
    (p : Ends R A i ys u y) (h : Gap (TagLE N) xs ys) :
    Ends R A i xs u y := by
  induction h generalizing A i u y with
  | nil => exact .nil p.le
  | @skip k j L M xs ys kj _ ih =>
    cases p with
    | @cons _ _ _ _ _ _ c e d _ ji l q t r row dy =>
      have g' := g.install hR ji l q (t.le.trans r.le) row dy
      have z := ih (g'.advance t.le) (vs.change (kj.trans (Nat.le_succ j))) vt.parts.2.2.2.1 r
      exact z.change (fun _ a => install_before (lt_of_lt_of_le a kj)) vs.parts.1
        (l.le.trans t.le) dy
  | @take j L M xs ys m z ih =>
    cases p with
    | cons ji l q t r row dy =>
      obtain ⟨_,_,ls,sx,e⟩ := vs.parts
      obtain ⟨_,_,lt,ty,_⟩ := vt.parts
      have g' := g.install hR ji l q (t.le.trans r.le) row dy
      exact .cons ji l q (g'.copy_before hR ls lt t e r.lt m z)
        (ih (g'.advance t.le) sx ty r) row dy

theorem TailRun.copy {s t : TailCode Trace} (g : Room R A i u y)
    (vs : GoodTail N i s) (vt : GoodTail N i t)
    (p : TailRun R A i t u y) (h : TailLE (TagLE N) s t) :
    TailRun R A i s u y := by
  obtain ⟨v,t',x⟩ := p
  exact ⟨v, g.copy_before hR vs.1 vt.1 t' vs.2.2 x.lt h.1 h.2,
    Ends.copy hR (g.advance t'.le) vs.2.1 vt.2.1 x h.2⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Room.copy_before
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Ends.copy
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.TailRun.copy

