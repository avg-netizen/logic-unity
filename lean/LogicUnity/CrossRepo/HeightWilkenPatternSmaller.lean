import LogicUnity.CrossRepo.HeightWilkenPatternReady

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare
open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)
open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}
variable {t s r a z : Trace} {xs ys : List Letter}
open OriginalProblems.Patterns
open RnSigmaBackAndForth (FinIso)
variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

variable (hR : presents (· ≤ 2) false R)

/-! Two sources of smaller letters below a marker.

For a descending argument, the required letter already occurs, or is
smaller than an occurrence strictly inside the play. For an increasing
argument, a second induction supplies the visible letters required at
the new marker. In both cases the room beyond the argument allows
row-one reflection. -/

include hR

theorem cofinal_of_visible (short : Shorter R F N m) (o : Ordered A i)
    (ht : width t < m) (vt : Good F N t) (p : Links R A i c)
    (arg : Play R (install A i c) (i+1) t c e) (ed : e < d) (row : R 1 c d)
    (vs : Good F N (single i s)) (rdy : Ready R A i s)
    (g : Visible i a t) (l : headV F N i s ≤ headV F N i a) :
    Cof R A i s c := by
  obtain ⟨u, y, cu, ye, tr⟩ := arg.visible g
  have pl : Play R A i (single i a) u y := tr.congr fun _ ki => install_before ki
  have va := g.good vt
  intro z zc
  rcases l.lt_or_eq with l|l
  · have lt : value F N (single i s) < value F N (single i a) := by
      rw [value_single, value_single]
      exact l
    obtain ⟨w, wy, q⟩ := short (g.smaller.trans_lt ht) o va vs pl lt rdy.single
    exact (q.weaken (zc.le.trans cu)).reflect hR row (fun _ h => (p _ h).1)
      zc ((wy.trans_le ye).trans ed)
  · have sv : s = a := (head_unique vs va l).2
    rw [sv]
    exact (pl.weaken (zc.le.trans cu)).reflect hR row (fun _ h => (p _ h).1) zc (ye.trans_lt ed)

theorem smaller_letter (short : Shorter R F N m) (o : Ordered A i)
    (ht : width t < m) (vt : Good F N t) (p : Links R A i c)
    (arg : Play R (install A i c) (i+1) t c e) (ed : e < d) (row : R 1 c d)
    (vs : Good F N (single i s)) (rdy : Ready R A i s)
    (l : headV F N i s < headV F N i t) :
    Cof R A i s c := by
  induction z : width s using Nat.strong_induction_on generalizing s with
  | h b ih =>
    obtain ⟨hi, v, _⟩ := vs.parts
    rcases lt_trichotomy (value F N s) (value F N t) with q|q|q
    · have previous : ∀ a, Visible i a s → Cof R A i a c := by
        intro a g
        have w := g.smaller
        simp only [single, width] at w
        exact ih (width a) (by omega) (g.good v) (rdy.inner le_rfl g)
          (visible_lt_of_lt hi v vt q l g) rfl
      obtain ⟨u, ue, h⟩ := short ht (o.install le_rfl p) vt v arg q (rdy.install previous)
      exact cofinal_of_reach hR p row h ue ed
    · exact (l.ne (congrArg (theta F.Ω N i) q)).elim
    · obtain ⟨a, g, le⟩ := visible_ge_of_gt hi v vt q l
      exact cofinal_of_visible hR short o ht vt p arg ed row vs rdy g le

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.cofinal_of_visible
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.smaller_letter

