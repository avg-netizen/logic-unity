import LogicUnity.CrossRepo.ReflectionCertificatesClean
import LogicUnity.CrossRepo.ReflectionOrbitIndex

/-! A reflection system with all increasing arithmetic triples along one orbit
certifies every depth-first forest. This is only the finite coding bridge;
it does not construct the reflector or a virtual embedding in Lean. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.ForestOrbit

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo.ReflectionOrbitIndex

private theorem enc_at : ∀ (f : F) {p i : ℕ}, p < i → (p = 0 ∨ 3 ≤ p) → 3 ≤ i →
    ∀ (k : ℕ) (h : k < (enc f p i).length), ∃ q, q < i + k ∧ (q = 0 ∨ 3 ≤ q) ∧
      (enc f p i)[k] = nodeRow q (i + k)
  | .nil, _, _, _, _, _, _, h => by simp [enc] at h
  | .snoc f kids, p, i, pi, pp, ii, k, h => by
    simp only [enc] at h ⊢
    by_cases front : k < (enc f p i).length
    · rw [List.getElem_append_left front]
      exact enc_at f pi pp ii k front
    · rw [List.getElem_append_right (Nat.le_of_not_gt front)]
      have lf := length_enc f p i
      by_cases mid : k = size f
      · have eh : k - (enc f p i).length = 0 := by omega
        refine ⟨p, by omega, pp, ?_⟩
        simpa [eh, mid, lf]
      · have eq : k - (enc f p i).length = (k - size f - 1) + 1 := by omega
        have inner : k - size f - 1 < (enc kids (i + size f) (i + size f + 1)).length := by
          simp [length_enc] at h ⊢
          omega
        obtain ⟨q, qj, qp, he⟩ := enc_at kids (p := i + size f) (i := i + size f + 1)
          (by omega) (Or.inr (by omega)) (by omega) _ inner
        rw [show i + size f + 1 + (k - size f - 1) = i + k by omega] at qj he
        refine ⟨q, qj, qp, ?_⟩
        simpa [List.getElem_cons_succ, eq] using he

variable {Ω : Type*} [LinearOrder Ω]

private theorem holds_root {S : CleanRows.Sys Ω} {θ : ℕ → Ω} (j : ℕ) :
    CleanRows.Holds S θ (nodeRow 0 j) := by
  constructor
  · simp [nodeRow, hd]
  · intro p i k eq
    have len := congrArg (fun r : Row × ℕ => r.1.length) eq
    simp [nodeRow] at len

private theorem holds_pointer {S : CleanRows.Sys Ω} {θ : ℕ → Ω} {p j : ℕ} (hp : p ≠ 0)
    (h : S.Act [θ p, θ j, θ (j + 1)] 1) : CleanRows.Holds S θ (nodeRow p j) := by
  constructor
  · simp [nodeRow, hd, hp]
  · intro a b c eq
    simp [nodeRow, hp] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact h

/-- Ordinary orbit triples are sufficient for a Clean certificate of any finite
forest; no interpolation or facts on its padded base rows are used. -/
theorem cert_of_orbit (S : CleanRows.Sys Ω) (X : ℕ → Ω) (ord : StrictMono X)
    (tri : ∀ a d : ℕ, 0 < d → S.Act [X a, X (a+d), X (a+2*d)] 1)
    (f : F) : ∃ θ, CleanRows.Cert S (pat f) θ := by
  let parent (j : ℕ) := (((pat f).getD (j-1) ([],0)).1).getD 3 0
  let θ := X ∘ orbitIndex parent
  refine ⟨θ, ⟨fun i j h _ => ord (orbitIndex_mono parent h), ?_⟩⟩
  intro r hr
  rw [pat] at hr
  rcases List.mem_append.mp hr with hb | he
  · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp [CleanRows.Holds, hd]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨q, less, _, row⟩ := enc_at f (p := 0) (i := 3) (by decide)
      (Or.inl rfl) le_rfl k hk
    rw [row]
    by_cases nq : q = 0
    · subst q
      exact holds_root _
    · apply holds_pointer nq
      have d : parent (3 + k) = q := by
        unfold parent
        have ka : 3 + k - 1 = base.length + k := by simp [base]
        have ek : base.length + k < (base ++ enc f 0 3).length := by simp; exact hk
        rw [ka, pat, List.getD_eq_getElem _ _ ek,
          List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left, row, nodeRow, nq, if_false]
        rfl
      obtain ⟨v, vp, e1, e2⟩ := orbitIndex_edge parent (j := 3 + k) (by rwa [d])
      rw [d] at e1 e2
      simpa only [θ, Function.comp_apply, e1, e2] using tri (orbitIndex parent q) v vp

/-- A finite chart carrying all ordered triples certifies an arbitrary
forest, without the often much longer equal-jump orbit expansion. -/
theorem cert_of_triangles (S : CleanRows.Sys Ω) (f : F) (θ : ℕ → Ω)
    (inc : ∀ i j, i < j → j ≤ (pat f).length + 1 → θ i < θ j)
    (tri : ∀ i j k, i < j → j < k → k ≤ (pat f).length + 1 →
      S.Act [θ i, θ j, θ k] 1) : CleanRows.Cert S (pat f) θ := by
  refine ⟨inc,?_⟩
  intro r hr
  rw [pat] at hr
  rcases List.mem_append.mp hr with hb | he
  · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp [CleanRows.Holds, hd]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨q, less, _, row⟩ := enc_at f (p := 0) (i := 3) (by decide)
      (Or.inl rfl) le_rfl k hk
    rw [row]
    by_cases nq : q = 0
    · subst q
      exact holds_root _
    · apply holds_pointer nq
      apply tri
      · exact less
      · omega
      · simp only [pat, base, List.length_append, List.length_cons, List.length_nil]
        omega

end LogicUnity.CrossRepo.ReflectionCertificates.ForestOrbit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestOrbit.cert_of_orbit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.ForestOrbit.cert_of_triangles
