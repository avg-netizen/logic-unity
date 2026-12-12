import LogicUnity.Lanes.AstraA.Pending

/-! Reindexing the relative Veblen hierarchy and absorption of the base
derivative by its first diagonal derivative (A-R47, equations 4–5). -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.Lanes.AstraA

/-- Starting the hierarchy at level `a` shifts every index by left addition of `a`. -/
theorem veblenWith_rebase {f : O → O} (hf : IsNormal f) (a b : O) :
    veblenWith (veblenWith f a) b = veblenWith f (a + b) := by
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · rw [veblenWith_zero, add_zero]
    have hab := (add_pos_of_right (pos_iff_ne_zero.2 hb) a).ne'
    apply ((isNormal_veblenWith (isNormal_veblenWith hf a) b).strictMono.range_inj
      (isNormal_veblenWith hf (a + b)).strictMono).mp
    ext z
    rw [mem_range_veblenWith (isNormal_veblenWith hf a) hb, mem_range_veblenWith hf hab]
    constructor
    · intro h j hj
      rcases lt_or_ge j a with hja | haj
      · have hbase := h 0 (pos_iff_ne_zero.2 hb)
        rw [veblenWith_zero] at hbase
        exact veblenWith_eq_self_of_le hf hja.le hbase
      · have e := Ordinal.add_sub_cancel_of_le haj
        have hsub : j - a < b := (add_lt_add_iff_left a).1 (e.symm ▸ hj)
        simpa only [ih _ hsub, e] using h _ hsub
    · intro h i hi
      rw [ih _ hi]
      exact h _ ((add_lt_add_iff_left a).2 hi)

/-- The first diagonal derivative absorbs differentiation of a positive normal
base whose fixed points are epsilon numbers. -/
theorem diagonal_deriv_absorption {f : O → O} (hf : IsNormal f) (hp : 0 < f 0)
    (he : ∀ z, f z = z → ω ^ z = z) :
    deriv (diagonal (deriv f)) = deriv (diagonal f) := by
  have hd : IsNormal (deriv f) := isNormal_deriv f
  have hdp : 0 < deriv f 0 := by
    rw [← veblenWith_one hf]
    exact veblenWith_pos hf hp
  have shift (z : O) : diagonal (deriv f) z = veblenWith f (1 + z) 0 := by
    rw [diagonal, ← veblenWith_one hf, veblenWith_rebase hf]
  have absorb {i z : O} (hi : 0 < i) (hz : veblenWith f i 0 = z) : 1 + z = z := by
    have pos := (veblenWith_pos hf hp).trans_eq hz
    have fix := veblenWith_veblenWith_of_lt hf hi (0 : O)
    rw [veblenWith_zero, hz] at fix
    have bound := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pos)
    rw [opow_one, he z fix] at bound
    exact one_add_of_omega0_le bound
  have nd : IsNormal (diagonal (deriv f)) := isNormal_veblenWith_zero hd hdp
  have nf : IsNormal (diagonal f) := isNormal_veblenWith_zero hf hp
  rw [deriv_eq_enumOrd nd, deriv_eq_enumOrd nf]
  congr 1
  ext z
  change diagonal (deriv f) z = z ↔ diagonal f z = z
  rw [shift]
  constructor
  · intro h
    rwa [absorb (zero_lt_one.trans_le (le_add_right le_rfl)) h] at h
  · intro h
    have pos := (veblenWith_pos hf hp).trans_eq h
    rwa [absorb pos h]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.veblenWith_rebase
#print axioms LogicUnity.Lanes.AstraA6.diagonal_deriv_absorption
