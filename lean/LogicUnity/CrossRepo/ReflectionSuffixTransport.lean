import LogicUnity.CrossRepo.ReflectionInterpolation

/-! Abstract finite-index half of the virtually-I3 certificate argument.
The upward transport hypothesis is semantic; no virtual forcing or
elementary embedding theorem is assumed as a Lean axiom. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport

open LogicUnity.TrackA.Raw ReflectionCertificates
open RawBLPWellFormed RawMacroLeaves

/-- An upward shift after an arbitrary threshold, fixing all older indices. -/
def push (a d i : ℕ) : ℕ := if i < a then i else i + d

theorem map_push_below {a d : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, x < a) :
    xs.map (push a d) = xs := by
  calc
    xs.map (push a d) = xs.map id := List.map_congr_left (fun x hx => by simp [push, h x hx])
    _ = xs := List.map_id xs

theorem map_push_range (a d n : ℕ) :
    (List.range' a n).map (push a d) = List.range' (a+d) n := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [push, if_neg (by omega)]
    omega

variable (F : List ℕ → ℕ → Prop)

/-- For a fixed left prefix, build a consecutive right part. Strengthening
the induction to maintain this right part makes the next gap explicit. -/
theorem prefix_range
    (rangeFact : ∀ a n l, 0 < l → l < n+1 → F (List.range' a (n+1)) l)
    (transport : ∀ xs l a d, 0 < d → F xs l → F (xs.map (push a d)) l) :
    ∀ (pre : List ℕ) (a n l : ℕ), (pre ++ [a]).Pairwise (· < ·) →
      0 < l → l < pre.length + (n+1) → F (pre ++ List.range' a (n+1)) l := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro a n l _ h p
    exact rangeFact a n l h (by simpa using p)
  | append_singleton pre b ih =>
    intro a n l ord lpos len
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
    have old := ih b (n+1) l pab lpos (by simp at len; omega)
    have step : pre ++ List.range' b (n+1+1) =
        (pre ++ [b]) ++ List.range' (b+1) (n+1) := by simp [List.range'_succ, List.append_assoc]
    rw [step] at old
    by_cases h : b+1 = a
    · simpa [h] using old
    · have d : 0 < a-(b+1) := by omega
      have moved := transport _ _ (b+1) (a-(b+1)) d old
      rw [List.map_append, map_push_below cut, map_push_range,
        show (b+1)+(a-(b+1)) = a by omega] at moved
      exact moved

theorem all_lists
    (rangeFact : ∀ a n l, 0 < l → l < n+1 → F (List.range' a (n+1)) l)
    (transport : ∀ xs l a d, 0 < d → F xs l → F (xs.map (push a d)) l)
    {xs : List ℕ} (ord : xs.Pairwise (· < ·)) {l : ℕ} (pos : 0 < l) (fit : l < xs.length) :
    F xs l := by
  have nonempty : xs ≠ [] := by intro h; simp [h] at fit
  have e := List.dropLast_concat_getLast nonempty
  have hl : l < xs.dropLast.length + (0+1) := by
    simpa only [List.length_append, List.length_singleton, Nat.zero_add] using
      (show l < (xs.dropLast ++ [xs.getLast nonempty]).length by rw [e]; exact fit)
  have proof := prefix_range F rangeFact transport xs.dropLast (xs.getLast nonempty) 0 l
    (by rwa [e]) pos hl
  simpa only [Nat.zero_add, List.range'_one, e] using proof

variable {Ω : Type*} [LinearOrder Ω]

/-- A semantic interval orbit and suffix transport give an every-row
certificate, not merely the Clean version. -/
theorem all_cert (S : Sys Ω) (X : ℕ → Ω) (ord : StrictMono X)
    (rangeFact : ∀ a n l, 0 < l → l < n+1 → S.Fact ((List.range' a (n+1)).map X) l)
    (transport : ∀ (xs : List ℕ) l a d, 0 < d → S.Fact (xs.map X) l →
      S.Fact ((xs.map (push a d)).map X) l)
    {P : Pat} (v : Valid P) : Cert S P X := by
  refine ⟨fun _ _ h _ => ord h, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  exact all_lists (fun xs l => S.Fact (xs.map X) l) rangeFact transport
    row.increasing row.step_pos (by have := row.step_fits; omega)

theorem general_i1_of_suffix [WellFoundedLT Ω] (S : Sys Ω) (J : ChainSingleInterp S)
    (X : ℕ → Ω) (ord : StrictMono X)
    (rangeFact : ∀ a n l, 0 < l → l < n+1 → S.Fact ((List.range' a (n+1)).map X) l)
    (transport : ∀ (xs : List ℕ) l a d, 0 < d → S.Fact (xs.map X) l →
      S.Fact ((xs.map (push a d)).map X) l) :
    ∀ P : Pat, Valid P → Ranked P := by
  intro P v
  exact ranked_of_chainSingleInterp S J v (all_cert S X ord rangeFact transport v)

end LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport.all_lists
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport.all_cert
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.SuffixTransport.general_i1_of_suffix
