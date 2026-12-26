-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenUpperBound; 56 of 94 lines, cut by cut.py.
-- Author: Codex (note A-R1804, which presents the file).
import LogicUnity.CrossRepo.ConeWilkenUpperCompare
import LogicUnity.CrossRepo.DotBuchholzReferenceCut

/-! # ConeWilkenUpperBound

6 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenUpper:
`cut_le_oneInf`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenUpper

open Ordinal Wilken2021

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {Ω : ℕ → O} {N m k j i : ℕ} {a b u v x y : O}

variable (L : Ladder Ω)

include L

open DotBuchholzReferenceSource

open DotBuchholzReference (Cut CutLt cut_wf index level)

variable {t : Term} {p : PTerm}

theorem reading_bound {n : ℕ} {a : Cut} (ha : CutLt a (level n)) :
    reading Ω (n+1) a.val < lower Ω (n+1) 0 (Ω (n+1)) := by
  have h42 := lemma_4_2_2 a.2.1 ha
  have h := Nat.zero_lt_succ n
  apply reading_lt (nest_principal L h _) ((L.pos _).trans_le (nest_base L h _))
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
  have v := (visible L h (top_good L h) (Term.wt d)).2 d le_rfl ⟨ox.1,hx_sub.2⟩
    (fun _ _ _ hsub => below L hsub.2)
  exact strict L h (good L hx_sub.2) (top_good L h) v (below L hx_sub.2)

theorem index_le_reading (N : ℕ) : ∀ a : Cut, CutLt a (level N) → index a ≤ reading Ω (N+1) a.val := by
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
    have hcontra : index b < reading Ω (N+1) a.val :=
      (ih b hba hbN).trans_lt (compare_terms L (N+1) h42b.2 h42a.2 hba)
    exact hcontra.ne hb

theorem index_le_window (n : ℕ) :
    index (level n) ≤ lower Ω (n+1) 0 (Ω (n+1)) := by
  refine not_lt.mp fun l => ?_
  obtain ⟨a,ha⟩ := Ordinal.typein_surj CutLt (l.trans (Ordinal.typein_lt_type CutLt (level n)))
  have e : CutLt a (level n) := (Ordinal.typein_lt_typein CutLt).1 (ha.symm ▸ l)
  exact ((index_le_reading L n a e).trans_lt (reading_bound L e)).ne ha

theorem index_lt_thetaSup (n : ℕ) :
    index (level n) < thetaSup Ω (n+2) 0 :=
  (index_le_window L n).trans_lt (top_lt L (Nat.zero_lt_succ n))

theorem cut_le_oneInf : DotBuchholzReference.O ≤ oneInf Ω := by
  rw [DotBuchholzReference.level_sup]
  exact Ordinal.iSup_le fun n => (index_lt_thetaSup L n).le.trans
    (Ordinal.le_iSup (fun i => thetaSup Ω (i+1) 0) (n+1))

end LogicUnity.CrossRepo.ConeWilkenUpper
