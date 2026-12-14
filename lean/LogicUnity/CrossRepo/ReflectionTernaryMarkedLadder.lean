import LogicUnity.CrossRepo.ReflectionTernaryTwoSuccessors

/-! Unconditional canonical marks between all pairs of an increasing
chart below a regular initial ordinal. The roof depends on the
right anchor, so this is deliberately not a triangle clique. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

open Cardinal Ordinal Set Order

abbrev RegPoint (d : Cardinal.{0}) := ↥(Set.Iio d.ord)

private theorem regCofinal {d : Cardinal.{0}} (reg : d.IsRegular) (unc : ℵ₀<d)
    (U : RegPoint d → Prop) (q : RegPoint d) :
    ∃ a : RegPoint d, q<a ∧ ProfileInitial U a := by
  have h' : ℵ₀ < Cardinal.lift.{1} d := by
    simpa only [Cardinal.lift_lt,Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.mpr unc : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} d)
  obtain ⟨a,qa,cert⟩ := profileInitial_cofinal_of_cut (b := d.ord) (q := q.val) U
    reg.lift h'
    (by rw [Cardinal.mk_Iio_ordinal,Cardinal.card_ord])
    (fun o oh => by rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_lt]; exact Cardinal.lt_ord.mp oh)
    q.prop
  exact ⟨a,qa,cert⟩

private theorem regSucc_lt {d : Cardinal.{0}} (unc : ℵ₀<d) (o : RegPoint d) :
    o.val+1<d.ord := by
  exact (Cardinal.isSuccLimit_ord unc.le).add_one_lt o.prop

def regSucc {d : Cardinal.{0}} (unc : ℵ₀<d) (o : RegPoint d) : RegPoint d :=
  ⟨o.val+1,regSucc_lt unc o⟩

theorem point_lt_succ {d : Cardinal.{0}} (unc : ℵ₀<d) (o : RegPoint d) :
    o < regSucc unc o := by
  change o.val < o.val + 1
  exact lt_add_one _

theorem le_of_lt_point_succ {d : Cardinal.{0}} {unc : ℵ₀<d} {x o : RegPoint d}
    (h : x < regSucc unc o) : x ≤ o := by
  change x.val ≤ o.val
  change x.val < o.val + 1 at h
  exact lt_add_one_iff.mp h

theorem canonical_marked_ladder {d : Cardinal.{0}} (reg : d.IsRegular) (unc : ℵ₀<d)
    (q : RegPoint d) :
    ∃ X : ℕ → RegPoint d, q<X 0 ∧ StrictMono X ∧
      (∀ i, regSucc unc (X i) < X (i+1)) ∧
      (∀ i, ProfileInitial (MarkProfile (Ω := RegPoint d)) (X i)) ∧
      ∀ i j, i<j → T (X i) (X j) (regSucc unc (regSucc unc (X j))) := by
  classical
  let higher (x : RegPoint d) := regCofinal reg unc MarkProfile (regSucc unc x)
  let X : ℕ → RegPoint d := Nat.rec (higher q).choose (fun _ x => (higher x).choose)
  have high (i : ℕ) : regSucc unc (X i)<X (i+1) := (higher (X i)).choose_spec.1
  have inc : StrictMono X := strictMono_nat_of_lt_succ (fun i =>
    (point_lt_succ unc _).trans (high i))
  have rich (i : ℕ) : ProfileInitial MarkProfile (X i) := by
    cases i with
    | zero => exact (higher q).choose_spec.2
    | succ i => exact (higher (X i)).choose_spec.2
  refine ⟨X,(point_lt_succ unc _).trans (higher q).choose_spec.1,inc,high,rich,?_⟩
  intro i j ij
  exact two_successor_mark (rich i) (rich j) (point_lt_succ unc _)
    ((high i).trans_le (inc.monotone (Nat.succ_le_of_lt ij))) (point_lt_succ unc _)
    (point_lt_succ unc _) (fun _ => le_of_lt_point_succ)
    (fun _ => le_of_lt_point_succ) (fun _ => le_of_lt_point_succ)

theorem countable_marked_ladder (q : RegPoint (ℵ_ (0+1))) :
    ∃ X : ℕ → RegPoint (ℵ_ (0+1)), q<X 0 ∧ StrictMono X ∧
      (∀ i, regSucc (by simp) (X i) < X (i+1)) ∧
      (∀ i, ProfileInitial (MarkProfile (Ω := RegPoint (ℵ_ (0+1)))) (X i)) ∧
      ∀ i j, i<j → T (X i) (X j) (regSucc (by simp) (regSucc (by simp) (X j))) :=
  canonical_marked_ladder (Cardinal.isRegular_aleph_add_one 0) (by simp) q

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.canonical_marked_ladder
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.countable_marked_ladder
