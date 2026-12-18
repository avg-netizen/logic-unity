import LogicUnity.CrossRepo.JointPinsShift

/-! Consequences of Łoś's theorem and of invariance.

* `const_row`: the ultrapower map `a ↦ [a]` keeps and reflects rows of `E`.
* `cert_of_rows`: a sequence with all comparable rows certifies every valid Qi pattern.
* `chart_everywhere`, `cert_everywhere`: if some well-order carries a normal measure, every
  uncountable well-order has such a sequence. No measure is needed on that order. -/
namespace LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **The ultrapower map is elementary for rows.** -/
theorem const_row (M : NormalMeasure Ω) (n : ℕ) (x y : ℕ → Ω) :
    E n x y ↔ E n (fun i => cls M 0 fun _ => x i) (fun i => cls M 0 fun _ => y i) :=
  (los_cls (M := M) (N := 0) (f := fun i _ => x i) (g := fun i _ => y i)).symm

/-- All comparable rows along a sequence. -/
def Full {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (X : ℕ → Λ) : Prop :=
  StrictMono X ∧ ∀ (n : ℕ) (I K : ℕ → ℕ), (∀ i j, i < j → j ≤ n → I i < I j) →
    (∀ i j, i < j → j ≤ n → K i < K j) → (∀ i ≤ n, I i ≤ K i) →
    E n (fun i => X (I i)) (fun i => X (K i))

theorem seed_full (M : NormalMeasure Ω) : Full (seed (M := M)) :=
  ⟨seed_strictMono M, fun _ _ _ hI hK le => seed_rows M hI hK le⟩

section
variable {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ]

/-- **A full sequence certifies every valid Qi pattern.** -/
theorem cert_of_rows {X : ℕ → Λ} (F : Full X) {P : Pat} (v : Valid P) :
    ReflectionCertificates.CleanRows.Cert (system Λ) P X := by
  have act {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (l0 : 0 < l) (fit : l < L.length) :
      Act (L.map X) l := by
    obtain ⟨n, hn⟩ : ∃ n, L.length = n + l + 1 := ⟨L.length - l - 1, by omega⟩
    have get (i) (hi : i < L.length) : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
    have mono (i j) (ij : i < j) (hj : j < L.length) : L.getD i 0 < L.getD j 0 := by
      rw [get i (by omega), get j hj]
      exact List.pairwise_iff_getElem.mp inc _ _ _ hj ij
    refine ⟨l0, n, fun i => X (L.getD i 0), ?_, ?_⟩
    · apply List.ext_getElem (by simp [hn])
      intro i h1 h2
      simp only [List.length_map] at h1
      simp [List.getElem?_eq_getElem h1]
    · exact F.2 n (fun i => L.getD i 0) (fun i => L.getD (i + l) 0)
        (fun i j ij jn => mono i j ij (by omega)) (fun i j ij jn => mono _ _ (by omega) (by omega))
        fun i hi => (mono i (i + l) (by omega) (by omega)).le
  refine ⟨fun i j ij _ => F.1 ij, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  refine ⟨fun _ => act row.increasing row.step_pos (by have := row.step_fits; omega), ?_⟩
  intro p a b eq
  have inc := row.increasing
  rw [eq] at inc
  exact act (L := [p, a, b]) (inc.sublist (List.sublist_append_right [0, 1, 2] [p, a, b]))
    (by omega) (by simp)

/-- **A normal measure anywhere gives a full sequence in every uncountable well-order.** -/
theorem chart_everywhere [Uncountable Λ] (M : NormalMeasure Ω) : ∃ X : ℕ → Λ, Full X := by
  obtain ⟨w, ord, rows⟩ := copy_everywhere (Λ := Λ) (seed (M := M))
  refine ⟨w, fun i j ij => (ord i j).mp (seed_strictMono M ij), fun n I K hI hK le => ?_⟩
  exact (rows n I K).mp (seed_rows M hI hK le)

/-- So every valid Qi pattern is certified there. -/
theorem cert_everywhere [Uncountable Λ] (M : NormalMeasure Ω) :
    ∃ X : ℕ → Λ, ∀ P : Pat, Valid P → ReflectionCertificates.CleanRows.Cert (system Λ) P X := by
  obtain ⟨X, F⟩ := chart_everywhere (Λ := Λ) M
  exact ⟨X, fun _ v => cert_of_rows F v⟩
end

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.const_row
#print axioms LogicUnity.CrossRepo.JointPins.chart_everywhere
#print axioms LogicUnity.CrossRepo.JointPins.cert_everywhere
