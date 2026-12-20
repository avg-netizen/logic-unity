import LogicUnity.CrossRepo.ConeDownJointStackCompare

/-!
# Each original cut is strictly below the plain nested stack

Use N = n+1, so all subscripts below the level n cut are strictly
below N. The top comparison uses Ω_N·N. Moving from that argument to
capN N gives the strict upper bound used for the height comparison.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}
open DotBuchholzReferenceSource
open DotBuchholzReference
variable {t : Term} {p : PTerm}

theorem reading_bound {n : ℕ} {a : Cut} (ha : CutLt a (level n)) :
    reading (n+1) a.val < lower (n+1) 0 (baseN (n+1)) := by
  have h42 := lemma_4_2_2 a.2.1 ha
  have h := Nat.zero_lt_succ n
  apply reading_lt (bound h _).2.2
  intro x hx
  have hx_sub : x.SubscriptsLt (.fin (n + 1)) := Term.subscriptsLt_mem h42.2.2 hx
  have ox := isOT_mem a.2.1 hx
  have hx_ord : x.ord = .fin 0 := by
    cases hval : a.val with
    | nil => simp [hval] at hx
    | cons y ys =>
      rw [hval] at h42 hx
      have hy0 : y.ord = .fin 0 := h42.1
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hy0
      · have ha_ot : IsOT (y :: ys) := by rw [← hval]; exact a.2.1
        have hle : x.ord ≤ y.ord := ord_le_of_PLE (ha_ot.2.2 x hxs)
        rw [hy0] at hle
        rcases hle with hlt | heq
        · cases x with | D w _ => cases w <;> simp [PTerm.ord] at hlt
        · exact heq
  cases x with | D u d =>
  simp only [PTerm.ord] at hx_ord
  subst hx_ord
  have v := (visible h (baseN (n+1)) (Term.wt d)).2 d le_rfl ⟨ox.1,hx_sub.2⟩
    (fun _ _ _ hsub => below h hsub.2)
  exact v.strict (below h hx_sub.2)

theorem index_le_reading (N : ℕ) : ∀ a : Cut, CutLt a (level N) → index a ≤ reading (N+1) a.val := by
  intro a
  induction a using WellFounded.induction cut_wf with
  | h a ih =>
    intro ha
    have h42a := lemma_4_2_2 a.2.1 ha
    refine not_lt.mp fun hlt => ?_
    obtain ⟨b, hb⟩ := Ordinal.typein_surj CutLt (hlt.trans (Ordinal.typein_lt_type CutLt a))
    have hba : CutLt b a := (Ordinal.typein_lt_typein CutLt).1 (hb.symm ▸ hlt)
    have hbN : CutLt b (level N) := CutLt.trans hba ha
    have h42b := lemma_4_2_2 b.2.1 hbN
    have hcontra : index b < reading (N+1) a.val :=
      (ih b hba hbN).trans_lt (compare_terms (N+1) h42b.2 h42a.2 hba)
    exact hcontra.ne hb


theorem index_le_block (n : ℕ) :
    index (level n) ≤ nestN (n+1) 0 (baseN (n+1) * ((n+1 : ℕ) : O)) := by
  rw [←top_eq (Nat.zero_lt_succ _)]
  refine not_lt.mp fun l => ?_
  obtain ⟨a,ha⟩ := Ordinal.typein_surj CutLt (l.trans (Ordinal.typein_lt_type CutLt (level n)))
  have e : CutLt a (level n) := (Ordinal.typein_lt_typein CutLt).1 (ha.symm ▸ l)
  exact ((index_le_reading n a e).trans_lt (reading_bound e)).ne ha

theorem index_lt_nestN (n : ℕ) :
    index (level n) < nestN (n+1) 0 (capN (n+1)) :=
  (index_le_block n).trans_lt (nestN_lt_of_hull (bound_cap _ _) fun _ _ h =>
    genHull_natMul_baseN (ep (nestN_bounds h _).2.2) _)


end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.reading_bound
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.index_le_reading
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.index_le_block
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.index_lt_nestN

