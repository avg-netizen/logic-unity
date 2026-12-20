import LogicUnity.CrossRepo.HeightWilkenTraceEqual

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Comparison of arbitrary finite placements

At rank zero the ordinal label alone suffices. The conclusion for
equal labels permits shared terminal points and arbitrary early
summands that disappear in ordinal addition.
-/

theorem single_width (k : ℕ) (a r : Trace) : width (single k a) ≤ width (.cons k a r) :=
  Occ.here.width_le

variable (hR : presents (· ≤ 2) false R)
include hR

theorem transfer (N n : ℕ) : Transfer R N n := by
  induction n with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro A i s t u y h o vs vt ready pl l
    cases s with
    | nil =>
      refine ⟨u, pl.le, fun e => pl.lt ?_, .nil le_rfl⟩
      intro t0
      rw [t0] at e
      exact lt_irrefl _ e
    | cons j a r =>
      obtain ⟨k, p, z, w, e, eq⟩ := peel (atom_principal N j a) (le_self_add.trans l)
      have V := w.legal vt
      have W := w.budget
      have bs := single_width j a r
      have bt := single_width k p z
      have b : width (single j a) + width (single k p) ≤ n := by omega
      obtain ⟨ji, hj, va, vr⟩ := vs.parts
      obtain ⟨ki, hk, vp, vz⟩ := V.parts
      have readyA := ready.inner ji (.here ..)
      cases w.take pl with
      | @cons _ _ _ _ _ _ c d _ _ uc link body row tail =>
        have P : Marker R A k p c d := ⟨link, body, row⟩
        rcases e.lt_or_eq with e|e
        · have cof : Cof R A j a c := by
            rcases (rank_le e.le).eq_or_lt with q|jk
            · subst k
              exact P.smaller hR ih (o.lower ji) b hj va vp readyA (index_lt e)
            · exact ready.lift_lower hR o jk ki link (.here ..)
          obtain ⟨v, vc, first⟩ := cof u uc
          have h' : width r + width (.cons k p z) < n := by rw [width] at h; omega
          have next : Play R A i (.cons k p z) v y := .cons ki vc link body row tail
          have eq' : mass N t = mass N (.cons k p z) := eq
          have l' : mass N r ≤ mass N (.cons k p z) := (le_add_self.trans l).trans_eq eq'
          obtain ⟨m, my, mlt, pr⟩ := ih h' o vr V ready.rest next l'
          exact ⟨m, my, fun q => mlt ((le_add_self.trans_lt q).trans_eq eq'),
            first.prepend ji pr⟩
        · have rank := le_antisymm (rank_le e.le) (rank_le e.ge)
          subst k
          have same := le_antisymm (vp.index_le e.le) (va.index_le e.ge)
          have first := P.equal hR ih (o.lower ji) b hj va vp readyA same uc
          have h' : width r + width z < n := by rw [width] at h W; omega
          rw [mass_cons, eq, e, add_le_add_iff_left] at l
          obtain ⟨m, my, mlt, pr⟩ := ih h' o vr vz ready.rest tail l
          refine ⟨m, my, fun q => mlt ?_, first.prepend ji pr⟩
          rwa [mass_cons, eq, e, add_lt_add_iff_left] at q

theorem compare (o : Ordered A i) (vs : Legal N i s) (vt : Legal N i t)
    (ready : Ready R A i s) (pl : Play R A i t u y) (l : mass N s ≤ mass N t) :
    Play R A i s u y :=
  Transfer.weak (transfer hR N _) (Nat.lt_succ_self _) o vs vt ready pl l

theorem compare_zero (vs : Legal N 0 s) (vt : Legal N 0 t)
    (pl : Play R A 0 t u y) (l : mass N s ≤ mass N t) : Play R A 0 s u y :=
  compare hR (fun _ m => (Nat.not_lt_zero _ m).elim) vs vt (Ready.zero R A s) pl l

theorem strict_zero (vs : Legal N 0 s) (vt : Legal N 0 t)
    (pl : Play R A 0 t u y) (l : mass N s < mass N t) :
    ∃ b < y, Play R A 0 s u b :=
  Transfer.strict (transfer hR N _) (Nat.lt_succ_self _) (fun _ m => (Nat.not_lt_zero _ m).elim)
    vs vt (Ready.zero R A s) pl l

theorem least_lt_iff (vs : Legal N 0 s) (vt : Legal N 0 t)
    (ps : IsLeast {z | Play R A 0 s u z} x) (pt : IsLeast {z | Play R A 0 t u z} y) :
    x < y ↔ mass N s < mass N t := by
  constructor
  · exact fun h => lt_of_not_ge fun l => h.not_ge (pt.2 (compare_zero hR vt vs ps.1 l))
  · intro h
    obtain ⟨b, by', p⟩ := strict_zero hR vs vt pt.1 h
    exact (ps.2 p).trans_lt by'

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.transfer
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.compare_zero
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.strict_zero
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.least_lt_iff

