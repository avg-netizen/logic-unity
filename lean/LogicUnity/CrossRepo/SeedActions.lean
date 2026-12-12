import LogicUnity.CrossRepo.SeedComplete
import LogicUnity.CrossRepo.SeedTuple

/-!
Unit shifts on seed indices. A test for the difference between agreement on
a finite diagram and coherence of a family closed under application.
-/
namespace LogicUnity.CrossRepo.Seed

def shiftAt (c x : ℕ) := if x < c then x else x+1

theorem shift_critical (c : ℕ) :
    StrictMono (shiftAt c) ∧ (∀ x<c, shiftAt c x=x) ∧ shiftAt c c=c+1 := by
  refine ⟨?_,fun x h=>if_pos h,if_neg (lt_irrefl _)⟩
  intro x y h
  unfold shiftAt
  split <;> split <;> omega

variable {ι : Type} {k c : ℕ} {v : ι → ℕ}

theorem shift_match_iff :
    Match k v (shiftAt c ∘ v) ↔
      (∀ i, c ≤ v i → k-1 ≤ v i) ∧
      ∀ i j, v i < c → c ≤ v j → k ≤ v j - v i := by
  constructor
  · intro h
    constructor
    · intro i hi
      have e := (h i i).2.2.1
      simp only [Function.comp_apply,shiftAt,if_neg (not_lt.mpr hi)] at e
      omega
    · intro i j hi hj
      have e := (h i j).2.2.2
      simp only [Function.comp_apply,shiftAt,if_pos hi,if_neg (not_lt.mpr hj)] at e
      omega
  · rintro ⟨left,gap⟩ i j
    have a := left i
    have b := left j
    have r := gap i j
    have s := gap j i
    simp only [Same,Function.comp_apply,shiftAt]
    split <;> split <;> omega

theorem pair_tests_iff_game [Fintype ι] (n : ℕ) (v w : ι → ℕ) :
    (∀ i j, Agree n (v i) (v j) (w i) (w j)) ↔ BackAndForth n v w := by
  simp only [← match_iff_backAndForth,Match,agree_iff_same]

/-- The candidate for j_c[j_d] in the unit family is forced by the
critical-index equation. Its intertwining law has just one possible hole. -/
theorem shift_intertwine_iff (c d x : ℕ) :
    shiftAt (shiftAt c d) (shiftAt c x) = shiftAt c (shiftAt d x) ↔
    ¬ (d ≤ x ∧ x+1=c) := by
  simp only [shiftAt]
  split_ifs <;> omega

theorem shift_sample_law (large : 2≤k) (h : Match k v (shiftAt c ∘ v))
    (j : ι) (hj : v j=c) (d : ℕ) (i : ι) :
    shiftAt (shiftAt c d) (shiftAt c (v i)) = shiftAt c (shiftAt d (v i)) := by
  rw [shift_intertwine_iff]
  rintro ⟨_,e⟩
  have := (shift_match_iff.mp h).2 i j (by omega) (by omega)
  omega

def sample (k : ℕ) (i : Bool) := if i then k else 0

theorem strict_depth (n : ℕ) :
    BackAndForth n (sample (2^n)) (shiftAt (2^n) ∘ sample (2^n)) ∧
    ¬ BackAndForth (n+1) (sample (2^n)) (shiftAt (2^n) ∘ sample (2^n)) := by
  have pos := Nat.two_pow_pos n
  rw [← match_iff_backAndForth,← match_iff_backAndForth,shift_match_iff,
    shift_match_iff,pow_succ]
  refine ⟨⟨fun _ h=>by omega,?_⟩,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [sample]
  · intro h
    have := h.2 false true pos le_rfl
    simp [sample] at this
    omega

/-- Even the closure of a single generator forces a failure of LD on
critical indices. No assumptions about gaps in an ambient tuple are needed. -/
theorem no_closed_shifts (D : ℕ → Prop) (member : ∃ c, D c)
    (closed : ∀ c d, D c → D d → D (shiftAt c d)) :
    ¬ ∀ c d x, D c → D d → D x →
      shiftAt (shiftAt c d) (shiftAt c x) = shiftAt c (shiftAt d x) := by
  obtain ⟨c,h⟩ := member
  intro law
  have bad := (shift_intertwine_iff _ _ _).mp (law _ c c (closed c c h h) h h)
  exact bad ⟨le_rfl,(shift_critical c).2.2.symm⟩

theorem global_rigidity (f : ℕ → ℕ) (h : Match 2 id f) : f = id := by
  funext x
  induction x with
  | zero =>
    have e := (h 0 0).2.2.1
    simp only [id_eq] at *
    omega
  | succ x ih =>
    have e := h x (x+1)
    simp only [Same,id_eq] at *
    omega

end LogicUnity.CrossRepo.Seed
