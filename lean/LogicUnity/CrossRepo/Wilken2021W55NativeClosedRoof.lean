import LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
import LogicUnity.CrossRepo.RnLimitAtoms
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

namespace LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness
open LogicUnity.CrossRepo.RnSerialCalibration (rows2_rows1)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking

abbrev X (E : Ord) : Ord := E*ω
abbrev Y (E : Ord) : Ord := E*ω+E

variable {R : Rows} {E : Ord} {m : ℕ}

theorem rowOne_block_roof_iff (hR : presents (· ≤ 2) false R) (D : BlockData R E m)
    {b : Ord} (hb : b < E) : R 1 (X E+b) (Y E) ↔ b=0 := by
  constructor
  · intro h
    by_contra nz
    have p : E < ε_ (ω^(m:Ord)) := by
      simpa using (D.mul_nat_lt_omega 1).trans D.lev
    have iso := blockIso_lt hR D.hm D.lim p D.lev D.reach (D.top hR)
    have hre : ∀ t, E+b≤t → t<E+E → R 1 (E+b) t := by
      intro t hb' htop
      have he : E ≤ t := le_self_add.trans hb'
      have et := Ordinal.add_sub_cancel_of_le he
      have dt : t-E < E := by
        rw [← add_lt_add_iff_left E,et]; exact htop
      have bd : b ≤ t-E := by
        rw [← add_le_add_iff_left E,et]; exact hb'
      have H := rows1_between' hR ((add_le_add_iff_left _).2 bd)
        ((add_le_add_iff_left _).2 dt.le) h
      rw [← et]
      exact (iso b (t-E) bd dt).1.mpr H
    have no := D.inside_block hR 1 le_rfl b (pos_iff_ne_zero.2 nz) hb
    have H : R 1 (E+b) (E+E) := by
      have hb0 : E+b < E+E := (add_lt_add_iff_left _).2 hb
      refine Proofs.N61.rowOne_right_at_limit hR (by decide) hb0 ?_ hre
      intro a ha
      by_cases hh : E≤a
      · have ea := Ordinal.add_sub_cancel_of_le hh
        have hlt : a-E<E := by
          rw [← add_lt_add_iff_left E,ea]; exact ha
        refine ⟨E+(a-E+1), (add_lt_add_iff_left _).2 (D.lim _ hlt),?_⟩
        conv_lhs => rw [← ea]
        exact (add_lt_add_iff_left _).2 (lt_add_one _)
      · exact ⟨E,by simpa using (add_lt_add_iff_left E).2 D.pos,lt_of_not_ge hh⟩
    apply no
    norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show (2:Ord)=1+1 by norm_num,mul_add,mul_one]
    exact H
  · rintro rfl
    simpa using reach_closed_block hR D.lim D.pos (D.top hR)

theorem rowTwo_block_roof_iff (hR : presents (· ≤ 2) false R) (D : BlockData R E m)
    {b : Ord} (hb : b < E) : R 2 (X E+b) (Y E) ↔ b=0 := by
  constructor
  · exact fun h => (rowOne_block_roof_iff hR D hb).1 (rows2_rows1 hR h)
  · rintro rfl
    simpa [mul_add_one] using D.pair hR

theorem rowTwo_root_no_interior (hR : presents (· ≤ 2) false R) (D : BlockData R E m)
    {a : Ord} (h0 : 0 < a) (ha : a < E) : ¬ R 2 (X E) (X E+a) := by
  by_cases hS : ∃ z, a=z+1
  · obtain ⟨z,rfl⟩ := hS
    rw [← add_assoc]
    exact LogicUnity.CrossRepo.RnAnFamily.not_rows2_succ_target hR D.omega_not_succ
  · apply D.limitAtoms hR a h0 ha _ (D.top hR a ha)
    intro z hz
    rcases (add_one_le_of_lt hz).lt_or_eq with e | e
    · exact e
    · exact (hS ⟨z,e.symm⟩).elim

theorem roof_no_rowOne_succ (hR : presents (· ≤ 2) false R) (D : BlockData R E m) :
    ¬ R 1 (Y E) (Y E+1) := by
  have hxy : X E < Y E := by simpa [Y] using (add_lt_add_iff_left (X E)).2 D.pos
  have h2 : R 2 (X E) (Y E) := by simpa [mul_add_one] using D.pair hR
  apply not_rowOne_of_isolated_rowTwo_target hR hxy h2 hxy _ _ (lt_add_one _)
  intro g hg hY h
  have ea := Ordinal.add_sub_cancel_of_le hg.le
  have h0 : 0 < g-X E := by
    by_contra! le
    have z : g-X E=0 := le_antisymm le zero_le
    rw [z,add_zero] at ea
    exact hg.ne ea
  have ha : g-X E<E := by
    rw [← add_lt_add_iff_left (X E),ea]; exact hY
  apply rowTwo_root_no_interior hR D h0 ha
  rwa [ea]

theorem roof_rowTwo_pred_exact (hR : presents (· ≤ 2) false R) (D : BlockData R E m)
    {u : Ord} (hu : u < Y E) : R 2 u (Y E) ↔ u=X E := by
  constructor
  · intro h
    rcases lt_or_ge u (X E) with lo | hi
    · have hxy : X E ≤ Y E := le_self_add
      have h1 := rows1_between' hR lo.le hxy (rows2_rows1 hR h)
      obtain ⟨j,hj,rfl⟩ := D.reacher_eq hR lo le_rfl (D.hYmul_omega u lo) lo h1
      exact (D.rootSource hR hj ((D.root_succ_lt_omega j).trans_le hxy)
        (fun _ hs hy => rows1_between' hR hs hy.le (rows2_rows1 hR h)) h).elim
    · have eu := Ordinal.add_sub_cancel_of_le hi
      have ha : u-X E<E := by
        rw [← add_lt_add_iff_left (X E),eu]; exact hu
      have B : R 2 (X E+(u-X E)) (Y E) := by rw [eu]; exact h
      have z := (rowTwo_block_roof_iff hR D ha).1 B
      simpa [z] using eu.symm
  · rintro rfl
    simpa [mul_add_one] using D.pair hR

theorem roof_succ_no_rowTwo_pred (hR : presents (· ≤ 2) false R) (D : BlockData R E m)
    {u : Ord} (hu : u < Y E+1) : ¬ R 2 u (Y E+1) := by
  intro h
  have uY := Order.lt_add_one_iff.1 hu
  rcases uY.eq_or_lt with e | lt
  · subst u
    exact roof_no_rowOne_succ hR D (rows2_rows1 hR h)
  · rcases lt_trichotomy u (X E) with a | a | a
    · have H := rows1_between' hR a.le (le_self_add.trans le_self_add) (rows2_rows1 hR h)
      obtain ⟨j,hj,rfl⟩ := D.reacher_eq hR a le_rfl (D.hYmul_omega u a) a H
      exact D.rootSource hR hj ((D.root_succ_lt_omega j).trans_le
        (le_self_add.trans le_self_add)) (fun _ q w =>
          rows1_between' hR q w.le (rows2_rows1 hR h)) h
    · subst u
      exact LogicUnity.CrossRepo.RnAnFamily.not_rows2_succ_target hR D.omega_not_succ h
    · have eu := Ordinal.add_sub_cancel_of_le a.le
      have ltE : u-X E<E := by
        rw [← add_lt_add_iff_left (X E),eu]
        exact lt
      have hI := rows1_between' hR lt.le le_self_add (rows2_rows1 hR h)
      have q : R 1 (X E+(u-X E)) (Y E) := by rwa [eu]
      have z := (rowOne_block_roof_iff hR D ltE).1 q
      exact a.ne (by simpa [z] using eu)

theorem epsOmega_native_roof (hR : presents (· ≤ 2) false R) :
    (∀ u < Y (ε_ ω), R 2 u (Y (ε_ ω)) ↔ u=X (ε_ ω)) ∧
    ¬ R 1 (Y (ε_ ω)) (Y (ε_ ω)+1) :=
  ⟨fun _ hu => roof_rowTwo_pred_exact hR (blockData_eps_omega hR) hu,
    roof_no_rowOne_succ hR (blockData_eps_omega hR)⟩

end LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof

open LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof
#print axioms rowOne_block_roof_iff
#print axioms rowTwo_block_roof_iff
#print axioms rowTwo_root_no_interior
#print axioms roof_no_rowOne_succ
#print axioms roof_rowTwo_pred_exact
#print axioms epsOmega_native_roof
#print axioms roof_succ_no_rowTwo_pred
