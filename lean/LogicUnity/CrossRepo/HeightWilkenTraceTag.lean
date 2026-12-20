import LogicUnity.CrossRepo.HeightWilkenTraceScale
import LogicUnity.CrossRepo.HeightWilkenTraceDescriptor

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# A finite tuple describing a complete portion of a path

Use one coordinate for the entire trace and one for each rank. At
rank j keep the greatest exposed atom. If the upper tuple dominates
and ends inside all anchor reaches, those atoms will supply readiness.
-/

theorem max_entry (N j : ℕ) (t : Trace) (ne : ∃ a, Exposed j a t) :
    ∃ a, Exposed j a t ∧ ∀ s, Exposed j s t → call N j s ≤ call N j a := by
  obtain ⟨a, ⟨h,g⟩⟩ := ne
  have H : 0 < max (peak N j false t) (peak N j true t) := by
    have p := (call_pos ..).trans_le (g.le_peak N)
    cases h
    · exact p.trans_le (le_max_left ..)
    · exact p.trans_le (le_max_right ..)
  have pick : ∃ b, Exposed j b t ∧ call N j b = max (peak N j false t) (peak N j true t) := by
    rcases le_total (peak N j false t) (peak N j true t) with l|l
    · rw [max_eq_right l] at H ⊢
      rcases peak_mem N j true t with e|⟨b, p, e⟩
      · exact (H.ne' e).elim
      · exact ⟨b,p.exposed,e.symm⟩
    · rw [max_eq_left l] at H ⊢
      rcases peak_mem N j false t with e|⟨b, p, e⟩
      · exact (H.ne' e).elim
      · exact ⟨b,p.exposed,e.symm⟩
  obtain ⟨b, p, e⟩ := pick
  refine ⟨b, p, ?_⟩
  rintro s ⟨h, q⟩
  rw [e]
  cases h
  · exact (q.le_peak _).trans (le_max_left ..)
  · exact (q.le_peak _).trans (le_max_right ..)

open Classical in
noncomputable def capacity (N j : ℕ) (t : Trace) : O :=
  if h : ∃ a, Exposed j a t then measured N (single j (max_entry N j t h).choose) else 0

abbrev Tag (N : ℕ) := Fin (N+1) → O

noncomputable def tag (N : ℕ) (t : Trace) : Tag N :=
  Fin.cases (measured N t) (fun j => capacity N j t)

noncomputable def tags (N : ℕ) : Set (Tag N) := {p | ∀ i, p i < bound N}

theorem tag_zero (N : ℕ) (s : Trace) : tag N s 0 = measured N s := by simp [tag]

theorem tag_succ (N : ℕ) (s : Trace) (j : Fin N) :
    tag N s j.succ = capacity N j s := by simp [tag]

theorem tag_mem (v : Legal N i t) (hi : i ≤ N) : tag N t ∈ tags N := by
  intro k
  cases k using Fin.cases with
  | zero => rw [tag_zero]; exact measured_lt v hi
  | succ j =>
    rw [tag_succ, capacity]
    split
    · rename_i h
      obtain ⟨p, q⟩ := (max_entry N j t h).choose_spec.1.legal v
      exact measured_lt (q.single p) p.le
    · exact O6Gain2.ep (ceiling_E (Nat.zero_le N) _)

theorem tag_le_sum (v : Legal N i s) (w : Legal N k t) (h : tag N s ≤ tag N t) :
    mass N s ≤ mass N t := by
  have q := h 0
  rw [tag_zero, tag_zero] at q
  exact mass_le_of_measured v w q

theorem tag_le_entry (v : Legal N i s) (w : Legal N k t) (h : tag N s ≤ tag N t)
    (g : Exposed j a s) : ∃ b, Exposed j b t ∧ mass N (single j a) ≤ mass N (single j b) := by
  obtain ⟨hj, va⟩ := g.legal v
  have q := h (Fin.succ ⟨j,hj⟩)
  rw [tag_succ, tag_succ, capacity, capacity, dif_pos (show ∃ a, Exposed j a s from ⟨_,g⟩)] at q
  have max := (max_entry N j s ⟨a,g⟩).choose_spec
  have ms := mass_le_single (max.2 _ g)
  have vm := (max.1.legal v).2.single hj
  split at q
  · rename_i ne
    have p := (max_entry N j t ne).choose_spec.1
    exact ⟨_, p, ms.trans (mass_le_of_measured vm ((p.legal w).2.single hj) q)⟩
  · have m : 0 < measured N (single j (max_entry N j s ⟨a,g⟩).choose) :=
      weigh_positive _ vm (by simp [single])
    exact (m.not_ge q).elim

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.tag_mem
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.tag_le_sum
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.tag_le_entry

