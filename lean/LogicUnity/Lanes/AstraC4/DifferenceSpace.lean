import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Marked difference spaces

The finite-dimensional core of C-R24. The space `wordSpace F E r k` is spanned by
words containing at least `k` copies of `E`. Its one-step recurrence implies that
the descending chain is stationary by the ambient dimension. Consequently every
finite marked degree is already bounded by one less than that dimension.
-/

namespace LogicUnity.Lanes.AstraC4.DifferenceSpace

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def word (F E : Module.End K V) (w : List Bool) : Module.End K V :=
  (w.map (fun b => if b then E else F)).prod

@[simp] theorem word_nil (F E : Module.End K V) : word F E [] = 1 := rfl

@[simp] theorem word_cons (F E : Module.End K V) (b : Bool) (w : List Bool) :
    word F E (b :: w) = (if b then E else F) * word F E w := by
  simp [word]

@[simp] theorem word_append (F E : Module.End K V) (u v : List Bool) :
    word F E (u ++ v) = word F E u * word F E v := by
  simp [word, List.prod_append]

@[simp] theorem word_false (F E : Module.End K V) (a : ℕ) :
    word F E (List.replicate a false) = F ^ a := by
  simp [word]

def wordSpace (F E : Module.End K V) (r : V) (k : ℕ) : Submodule K V :=
  Submodule.span K {x | ∃ w : List Bool, k ≤ w.count true ∧ x = word F E w r}

theorem word_mem (F E : Module.End K V) (r : V) (k : ℕ) (w : List Bool)
    (h : k ≤ w.count true) : word F E w r ∈ wordSpace F E r k :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem wordSpace_anti (F E : Module.End K V) (r : V) :
    Antitone (wordSpace F E r) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hij.trans hw, rfl⟩

/-- Apply one difference, followed by an arbitrary run of `F`, and take the span. -/
def next (F E : Module.End K V) (S : Submodule K V) : Submodule K V :=
  Submodule.span K {x | ∃ a : ℕ, ∃ v ∈ S, x = (F ^ a) (E v)}

theorem next_mem (F E : Module.End K V) (S : Submodule K V)
    (a : ℕ) (v : V) (hv : v ∈ S) : (F ^ a) (E v) ∈ next F E S :=
  Submodule.subset_span ⟨a, v, hv, rfl⟩

theorem next_F (F E : Module.End K V) (S : Submodule K V)
    (v : V) (hv : v ∈ next F E S) : F v ∈ next F E S := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, v, hv, rfl⟩ := hx
    simpa [pow_succ', Module.End.mul_apply] using next_mem F E S (a+1) v hv
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (next F E S).add_mem ihx ihy
  | smul a x hx ih => simpa using (next F E S).smul_mem a ih

theorem wordSpace_succ (F E : Module.End K V) (r : V) (k : ℕ) :
    wordSpace F E r (k+1) = next F E (wordSpace F E r k) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    induction w with
    | nil => simp at hw
    | cons b w ih =>
      cases b with
      | false =>
        have h : k+1 ≤ w.count true := by simpa using hw
        simpa [Module.End.mul_apply] using next_F F E (wordSpace F E r k) _ (ih h)
      | true =>
        have h : k ≤ w.count true := by simpa using hw
        simpa [Module.End.mul_apply] using next_mem F E (wordSpace F E r k) 0
          (word F E w r) (word_mem F E r k w h)
  · apply Submodule.span_le.mpr
    rintro x ⟨a, v, hv, rfl⟩
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have h : k+1 ≤ (List.replicate a false ++ true :: w).count true := by
        simp only [List.count_append, List.count_cons_self]
        omega
      simpa [Module.End.mul_apply] using
        word_mem F E r (k+1) (List.replicate a false ++ true :: w) h
    | zero => simp
    | add x y hx hy ihx ihy => simpa using (wordSpace F E r (k+1)).add_mem ihx ihy
    | smul b x hx ih => simpa using (wordSpace F E r (k+1)).smul_mem b ih

theorem stable_after (F E : Module.End K V) (r : V) {i : ℕ}
    (h : wordSpace F E r (i+1) = wordSpace F E r i) (a : ℕ) :
    wordSpace F E r (i+a) = wordSpace F E r i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_succ, wordSpace_succ, ih, ← wordSpace_succ, h]

variable [FiniteDimensional K V]

theorem exists_stable (F E : Module.End K V) (r : V) :
    ∃ i ≤ Module.finrank K V, wordSpace F E r (i+1) = wordSpace F E r i := by
  by_contra! bad
  have drop (i : ℕ) (hi : i ≤ Module.finrank K V) :
      Module.finrank K (wordSpace F E r (i+1)) <
        Module.finrank K (wordSpace F E r i) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (wordSpace_anti F E r (Nat.le_succ i)) (bad i hi))
  have bound (i : ℕ) (hi : i ≤ Module.finrank K V + 1) :
      Module.finrank K (wordSpace F E r i) + i ≤ Module.finrank K V := by
    induction i with
    | zero => simpa using (wordSpace F E r 0).finrank_le
    | succ i ih =>
      have ih' := ih (by omega)
      have hd := drop i (by omega)
      omega
  have := bound (Module.finrank K V + 1) (by omega)
  omega

theorem stable_at_dimension (F E : Module.End K V) (r : V) :
    wordSpace F E r (Module.finrank K V + 1) =
      wordSpace F E r (Module.finrank K V) := by
  obtain ⟨i, hi, hs⟩ := exists_stable F E r
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hi
  rw [ha]
  calc
    wordSpace F E r (i+a+1) = wordSpace F E r i := by
      simpa [Nat.add_assoc] using stable_after F E r hs (a+1)
    _ = wordSpace F E r (i+a) := (stable_after F E r hs a).symm

theorem stable_from_dimension (F E : Module.End K V) (r : V) (a : ℕ) :
    wordSpace F E r (Module.finrank K V + a) =
      wordSpace F E r (Module.finrank K V) :=
  stable_after F E r (stable_at_dimension F E r) a

def DegreeLE (F E : Module.End K V) (l : V →ₗ[K] K) (r : V) (D : ℕ) : Prop :=
  ∀ w : List Bool, D < w.count true → l (word F E w r) = 0

omit [FiniteDimensional K V] in
theorem degreeLE_iff (F E : Module.End K V) (l : V →ₗ[K] K) (r : V) (D : ℕ) :
    DegreeLE F E l r D ↔ wordSpace F E r (D+1) ≤ LinearMap.ker l := by
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    exact h w (by omega)
  · intro h w hw
    exact h (word_mem F E r (D+1) w (by omega))

/-- The exact dimension bound for every finite marked degree. -/
theorem finite_degree_iff (F E : Module.End K V) (l : V →ₗ[K] K) (r : V)
    (hn : 0 < Module.finrank K V) :
    (∃ D, DegreeLE F E l r D) ↔ DegreeLE F E l r (Module.finrank K V - 1) := by
  constructor
  · rintro ⟨D, hD⟩
    apply (degreeLE_iff F E l r _).mpr
    have hd := (degreeLE_iff F E l r D).mp hD
    have hn' : Module.finrank K V - 1 + 1 = Module.finrank K V := by omega
    rw [hn']
    by_cases h : D+1 ≤ Module.finrank K V
    · exact (wordSpace_anti F E r h).trans hd
    · have hle : Module.finrank K V ≤ D+1 := by omega
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hle
      rw [ha, stable_from_dimension] at hd
      exact hd
  · intro h
    exact ⟨_, h⟩

theorem infinite_degree_iff (F E : Module.End K V) (l : V →ₗ[K] K) (r : V)
    (hn : 0 < Module.finrank K V) :
    (¬ ∃ D, DegreeLE F E l r D) ↔
      ¬ wordSpace F E r (Module.finrank K V) ≤ LinearMap.ker l := by
  rw [finite_degree_iff F E l r hn, degreeLE_iff]
  rw [show Module.finrank K V - 1 + 1 = Module.finrank K V by omega]

#print axioms wordSpace_succ
#print axioms stable_at_dimension
#print axioms finite_degree_iff
#print axioms infinite_degree_iff

end LogicUnity.Lanes.AstraC4.DifferenceSpace
