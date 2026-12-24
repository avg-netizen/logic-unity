import LogicUnity.CrossRepo.RoadCrossRootMainBenchPclSub

/-! {0, 1, ω, ω²}: every indecomposable point is some ω^p, and still the copies are not renamings. So "contains a power" must mean x^m = y with a mark m. -/
namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren nf nf_idem)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasPcl
universe u v

def sq : LPat := ⟨typN ([[], [[]], [[(none, [])]], [[(none, []), (none, [])]]] : List (Tx ℕ)), by decide +kernel⟩

theorem sq_not_pw : ¬ Pw sq.1 := by
  have : ∀ a < sq.1.1, ∀ t ∈ (nm sq.1 a).flatten, t.2 = [] := by decide +kernel
  rintro ⟨a, ha, t, ht, c⟩; exact c (this a ha t ht)

/-- The copy with the closed letter z in the place of ω. -/
noncomputable def cpy (w : Iterate.{u, v}) (z : WithBot w.I) : Fin sq.1.1 → pcl.Pt w := fun a => ptx w.reg w.unc (gx (G fun _ => z) (nm sq.1 a))

theorem cpy_copy (w : Iterate.{u, v}) (z : WithBot w.I) : pcl.Copy sq w (cpy w z) := by
  have n1 : nc sq.1 = 1 := by decide +kernel
  exact (cop_char w.reg w.unc sq.2 _).mpr ⟨fun _ => z, fun a b l lb => by omega, fun p => absurd p sq_not_pw, rfl⟩

/-- **The place 3 has the value ω·ω in one copy and κ·κ in another**, for every seed κ. -/
theorem sq_free (w : Iterate.{u, v}) (i : w.I) (h3 : 3 < sq.1.1) : pcl.Copy sq w (cpy w none) ∧ pcl.Copy sq w (cpy w (some i)) ∧
    cpy w none ⟨3, h3⟩ = ptx w.reg w.unc [[(none, []), (none, [])]] ∧ cpy w (some i) ⟨3, h3⟩ = ptx w.reg w.unc [[(some i, []), (some i, [])]] := by
  have e3 : nm sq.1 3 = [[(none, []), (none, [])]] := by decide +kernel
  refine ⟨cpy_copy w _, cpy_copy w _, ?_, ?_⟩
  · unfold cpy; simp only [e3]; rfl
  · unfold cpy; simp only [e3]; rfl

theorem sq_three : 3 < sq.1.1 := by decide +kernel

/-- The relations 0..5 are all in `Iso`, 6 is the power, and larger codes are the power again: nothing is left out. -/
theorem codes_big {θ : Cardinal.{u}} (r : θ.IsRegular) (h : Cardinal.aleph0 < θ) {I : Type v} [LinearOrder I] (k : ℕ) (hk : 6 ≤ k) (p q t : (times r h).Iter I) :
    MainMeasPcl.rel r h k p q t ↔ MainMeasPcl.rel r h 6 p q t := by
  unfold MainMeasPcl.rel
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

/-- No partial copies: a copy decides every fact, true and false. -/
theorem copy_all (D : LPat) {w : Iterate.{u, v}} {x : Fin D.1.1 → pcl.Pt w} (H : pcl.Copy D w x) (c : Cd) (k : c.1 < 7) (hc : In D.1.1 c) :
    (rel w.reg w.unc c.1 (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) ↔ (c, true) ∈ D.1.2) ∧
      (¬ rel w.reg w.unc c.1 (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) ↔ (c, false) ∈ D.1.2) := by
  obtain ⟨s, hs⟩ := (CP.full D.2) c k hc
  have h1 := H _ hs hc
  constructor
  · constructor
    · intro h; have := h1.mp h; simp only at this; exact this ▸ hs
    · intro h; exact (H _ h hc).mpr rfl
  · constructor
    · intro h; cases s with
      | true => exact absurd (h1.mpr rfl) h
      | false => exact hs
    · intro h k; exact Bool.noConfusion ((H _ h hc).mp k)

#print axioms sq_free
#print axioms cpy_copy
#print axioms copy_all
#print axioms pcl_rep
#print axioms pcl_passes
#print axioms pcl_rigid
#print axioms pcl_free
#print axioms pcl_const_iff
end LogicUnity.CrossRepo.MainBench
