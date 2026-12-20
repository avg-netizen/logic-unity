import LogicUnity.CrossRepo.HeightWilkenTraceDirect

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open Wilken2021
open ConeWilkenCompare (Frame Param)
open DotBuchholzWilken (Principal)
variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-! The reading respects order and is unique on labels. -/

theorem atom_eq (h : call N j s = call N j t) : atom N j s = atom N j t :=
  le_antisymm (atom_mono h.le) (atom_mono h.ge)

theorem related (F : Frame) (N n : ℕ) : Related F N n := by
  induction n with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro j k s t x y h a b
    rcases lt_trichotomy j k with l|rfl|l
    · exact .of_lt (atom_separate _ l _ _) (a.valid.separate b.valid l)
    · cases a with
      | inheritAt _ g e p =>
        rw [atom_eq e]
        have w := g.short
        exact ih (by omega) p b
      | direct hj l f u v =>
        have p : Direct F N j s _ _ _ := ⟨hj, l, f, u, v⟩
        cases b with
        | inheritAt _ g e q =>
          rw [atom_eq e]
          have w := g.short
          exact ih (by omega) p.node q
        | direct hj l f u v => exact p.align ih (by omega) ⟨hj, l, f, u, v⟩
    · exact (Align.of_lt (atom_separate _ l _ _) (b.valid.separate a.valid l)).symm

theorem Script.align (p : Script F N i s x) (q : Script F N i t y) :
    Align (mass N s) (mass N t) x y := script_order (related F N _) p q le_rfl

theorem Script.unique (p : Script F N i s x) (q : Script F N i t y) (e : mass N s = mass N t) :
    x = y := (p.align q).eq e

theorem Script.strict (p : Script F N i s x) (q : Script F N i t y) (e : mass N s < mass N t) :
    x < y := (p.align q).lt e

theorem Script.bound (p : Script F N 0 t y) (hN : 0 < N) : y < thetaSup F.Ω N 0 :=
  (T_iff_lt_thetaSup F.ladder hN p.valid.low).mp p.valid.term

theorem endpoint_lt_iff (hR : presents (· ≤ 2) false R)
    (ps : IsLeast {z | Play R A 0 s b z} u) (pt : IsLeast {z | Play R A 0 t b z} v)
    (p : Script F N 0 s x) (q : Script F N 0 t y) : u < v ↔ x < y := by
  rw [least_lt_iff hR p.valid.legal q.valid.legal ps pt]
  exact ⟨p.strict q, fun l => lt_of_not_ge fun e => l.not_ge ((q.align p).le e)⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.related
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Script.align
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Script.unique
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Script.strict
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Script.bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.endpoint_lt_iff

