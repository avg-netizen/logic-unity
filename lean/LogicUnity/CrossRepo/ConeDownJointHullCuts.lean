import LogicUnity.CrossRepo.ConeDownJointHullClosure

/-!
# The interval assertion is closed under sums and exponentials

The induction hypothesis for a lower term includes all its remainders.
For a sum, first fit its left summand into the interval. Any excess used
there can be subtracted from the right summand before the second fit.
-/

namespace LogicUnity.CrossRepo.ConeDownJointHull
open Ordinal
open O6Gain2 (E ep plus pow)
open ConeBuchholzNCardinal
open ConeDownCrossLevelBridge (constN_E_and_ge fsN_E_and_ge)
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

variable {N i k : ℕ} {a b u v x y : O}


def Meet (N i k : ℕ) (a b u : O) : Prop :=
  ∀ ⦃v⦄, GenHull [baseN N] (fsN N k) b v → u ≤ v →
    ∃ y, u ≤ y ∧ y ≤ v ∧ GenHull [baseN N] (fsN N i) a y ∧ GenHull [baseN N] (fsN N k) b y

def Cut (N i k : ℕ) (a b u : O) : Prop := ∀ d, Meet N i k a b (u - d)

theorem Cut.all (h : Cut N i k a b u) : Meet N i k a b u := by
  simpa using h 0

theorem both (ha : GenHull [baseN N] (fsN N i) a u) (hb : GenHull [baseN N] (fsN N k) b u) :
    Meet N i k a b u :=
  by intro v _ e; exact ⟨_,le_rfl,e,ha,hb⟩

theorem power_cut (ea : E a) (eb : E b) (m : Meet N i k a b (ω ^ x)) :
    Cut N i k a b (ω ^ x) := by
  intro d
  rcases lt_or_ge d (ω ^ x) with l|l
  · have t : ω ^ x - d = ω ^ x := by
      apply add_left_cancel (a := d)
      rw [Ordinal.add_sub_cancel_of_le l.le, add_omega0_opow l]
    rwa [t]
  · rw [Ordinal.sub_eq_zero_iff_le.mpr l]
    exact both (.old (ep ea)) (.old (ep eb))

theorem Cut.exp (hk : k < N) (ea : E a) (eb : E b) (h : Cut N i k a b x) :
    Cut N i k a b (ω ^ x) := by
  apply power_cut ea eb
  intro v hv l
  have e : x ≤ log ω v := (log_opow one_lt_omega0 x).symm.trans_le (log_mono_right _ l)
  obtain ⟨y,p,q,w,z⟩ := h.all (hull_log hk hv) e
  have nz : v ≠ 0 := ((opow_pos x omega0_pos).trans_le l).ne'
  exact ⟨_,opow_le_opow_right omega0_pos p,
    (opow_le_opow_right omega0_pos q).trans (opow_log_le_self _ nz),.exp w,.exp z⟩

theorem add_meet (hk : k < N) (eb : E b)
    (hx : Meet N i k a b x) (hy : Cut N i k a b y) : Meet N i k a b (x + y) := by
  intro v hv l
  obtain ⟨z,xz,zv,za,zb⟩ := hx hv (le_self_add.trans l)
  rcases le_or_gt (x+y) z with lz|lz
  · exact ⟨z,lz,zv,za,zb⟩
  have sub : x+y-z = y-(z-x) := by
    have t : x+y-(x+(z-x)) = y-(z-x) := by rw [← Ordinal.sub_sub, Ordinal.add_sub_cancel]
    rwa [Ordinal.add_sub_cancel_of_le xz] at t
  have g : y-(z-x) ≤ v-z := by
    rw [←sub]
    apply (add_le_add_iff_left z).mp
    rwa [Ordinal.add_sub_cancel_of_le lz.le,Ordinal.add_sub_cancel_of_le zv]
  obtain ⟨w,p,q,wa,wb⟩ := hy (z-x) (hull_sub hk eb hv z) g
  rw [←sub] at p
  exact ⟨z+w,(Ordinal.add_sub_cancel_of_le lz.le).symm.trans_le (add_le_add le_rfl p),
    (add_le_add le_rfl q).trans_eq (Ordinal.add_sub_cancel_of_le zv),.add za wa,.add zb wb⟩

theorem Cut.add (hk : k < N) (eb : E b)
    (hx : Cut N i k a b x) (hy : Cut N i k a b y) : Cut N i k a b (x+y) := by
  intro d
  rcases le_total d x with l|l
  · have e : x+y-d = x-d+y := by
      apply add_left_cancel (a:=d)
      rw [Ordinal.add_sub_cancel_of_le (l.trans le_self_add),←add_assoc,Ordinal.add_sub_cancel_of_le l]
    rw [e]
    exact add_meet hk eb (hx d) hy
  · have e : x+y-d = y-(d-x) := by
      have t : x+y-(x+(d-x)) = y-(d-x) := by rw [← Ordinal.sub_sub, Ordinal.add_sub_cancel]
      rwa [Ordinal.add_sub_cancel_of_le l] at t
    rw [e]
    exact hy _


end LogicUnity.CrossRepo.ConeDownJointHull

#print axioms LogicUnity.CrossRepo.ConeDownJointHull.Cut.all
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.both
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.power_cut
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.Cut.exp
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.add_meet
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.Cut.add

