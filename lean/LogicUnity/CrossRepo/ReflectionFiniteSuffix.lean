import LogicUnity.CrossRepo.ReflectionSuffixTransport

/-! The suffix argument uses only indices at most the final seed bound.
The ambient reflection system remains unrestricted during later raw calls. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.ReflectionCertificates
open RawBLPWellFormed RawMacroLeaves

theorem prefix_range_bounded (B : ℕ) (F : List ℕ → ℕ → Prop)
    (rangeFact : ∀ a n l, a+n ≤ B → 0 < l → l < n+1 → F (List.range' a (n+1)) l)
    (transport : ∀ xs l a d, 0 < d → (∀ y ∈ xs.map (push a d), y ≤ B) →
      F xs l → F (xs.map (push a d)) l) :
    ∀ (pre : List ℕ) (a n l : ℕ), (pre ++ [a]).Pairwise (· < ·) →
      a+n ≤ B → 0 < l → l < pre.length + (n+1) → F (pre ++ List.range' a (n+1)) l := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro a n l _ bd h p
    exact rangeFact a n l bd h (by simpa using p)
  | append_singleton pre b ih =>
    intro a n l ord bd lpos len
    have z := List.pairwise_append.mp ord
    have pab : (pre ++ [b]).Pairwise (· < ·) := z.1
    have ba : b < a := z.2.2 b (by simp) a (by simp)
    have cut : ∀ x ∈ pre ++ [b], x < b+1 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have xb := (List.pairwise_append.mp pab).2.2 x hx b (by simp)
        omega
      · obtain rfl := List.mem_singleton.mp hx
        omega
    have old := ih b (n+1) l pab (by omega) lpos (by simp at len; omega)
    have step : pre ++ List.range' b (n+1+1) =
        (pre ++ [b]) ++ List.range' (b+1) (n+1) := by simp [List.range'_succ, List.append_assoc]
    rw [step] at old
    by_cases h : b+1 = a
    · simpa [h] using old
    · have d : 0 < a-(b+1) := by omega
      have same : (((pre ++ [b]) ++ List.range' (b+1) (n+1)).map (push (b+1) (a-(b+1)))) =
          (pre ++ [b]) ++ List.range' a (n+1) := by
        rw [List.map_append, map_push_below cut, map_push_range,
          show (b+1)+(a-(b+1)) = a by omega]
      have bounded : ∀ y ∈ (pre ++ [b]) ++ List.range' a (n+1), y ≤ B := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · have := cut y hy
          omega
        · obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hy
          omega
      simpa only [same] using transport _ _ (b+1) (a-(b+1)) d (by rwa [same]) old

theorem all_lists_bounded (B : ℕ) (F : List ℕ → ℕ → Prop)
    (rangeFact : ∀ a n l, a+n ≤ B → 0 < l → l < n+1 → F (List.range' a (n+1)) l)
    (transport : ∀ xs l a d, 0 < d → (∀ y ∈ xs.map (push a d), y ≤ B) →
      F xs l → F (xs.map (push a d)) l)
    {xs : List ℕ} (ord : xs.Pairwise (· < ·)) (bounded : ∀ y ∈ xs, y ≤ B)
    {l : ℕ} (pos : 0 < l) (fit : l < xs.length) : F xs l := by
  have nonempty : xs ≠ [] := by intro h; simp [h] at fit
  have e := List.dropLast_concat_getLast nonempty
  have hl : l < xs.dropLast.length + (0+1) := by
    simpa only [List.length_append, List.length_singleton, Nat.zero_add] using
      (show l < (xs.dropLast ++ [xs.getLast nonempty]).length by rw [e]; exact fit)
  have lst : xs.getLast nonempty ∈ xs := List.getLast_mem nonempty
  have proof := prefix_range_bounded B F rangeFact transport xs.dropLast (xs.getLast nonempty) 0 l
    (by rwa [e]) (by simpa using bounded _ lst) pos hl
  simpa only [Nat.zero_add, List.range'_one, e] using proof

variable {Ω : Type*} [LinearOrder Ω]

theorem seed_cert_bounded (S : Sys Ω) (X : ℕ → Ω) {P : Pat} (v : Valid P)
    (ord : ∀ i j, i < j → j ≤ P.length+1 → X i < X j)
    (rangeFact : ∀ a n l, a+n ≤ P.length+1 → 0 < l → l < n+1 →
      S.Fact ((List.range' a (n+1)).map X) l)
    (transport : ∀ (xs : List ℕ) l a d, 0 < d → (∀ y ∈ xs.map (push a d), y ≤ P.length+1) →
      S.Fact (xs.map X) l → S.Fact ((xs.map (push a d)).map X) l) :
    Cert S P X := by
  refine ⟨ord, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  have bounded (x : ℕ) (hx : x ∈ P[i].1) : x ≤ P.length+1 := by
    have e := row.entry_le hx
    omega
  exact all_lists_bounded (P.length+1) _ rangeFact transport row.increasing
    bounded row.step_pos (by have := row.step_fits; omega)

/-- Choose a system and finite orbit separately for each input pattern.
The subsequent rank proof uses the same system for *all* its calls. -/
theorem ranked_of_bounded_suffix [WellFoundedLT Ω] (S : Sys Ω) (J : ChainSingleInterp S)
    (X : ℕ → Ω) {P : Pat} (v : Valid P)
    (ord : ∀ i j, i < j → j ≤ P.length+1 → X i < X j)
    (rangeFact : ∀ a n l, a+n ≤ P.length+1 → 0 < l → l < n+1 →
      S.Fact ((List.range' a (n+1)).map X) l)
    (transport : ∀ (xs : List ℕ) l a d, 0 < d → (∀ y ∈ xs.map (push a d), y ≤ P.length+1) →
      S.Fact (xs.map X) l → S.Fact ((xs.map (push a d)).map X) l) : Ranked P :=
  ranked_of_chainSingleInterp S J v (seed_cert_bounded S X v ord rangeFact transport)

end LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport.all_lists_bounded
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport.seed_cert_bounded
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport.ranked_of_bounded_suffix
