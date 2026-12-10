import LogicUnity.Lanes.OpusC3.KindA

/-!
# LogicUnity.Lanes.OpusC3.Restrict

**Kinds (A) and (C) cannot be live alone, in every dimension.**

`restrict3 I i` is the dimension-2 interpretation on the three states `0, i, last` of `I`
(principal submatrix). If every other intermediate state is dead (not reachable or not
co-reachable) and `i` is live, the restriction is multiplicative (`restrict3_eval`: every
word is evaluated as the corresponding submatrix), hence weakly orienting, upper
triangular, with the same first entries and the same diagonal at `i`, and its middle state
is live. The dimension-2 theorems `kindA_dim2_dead_of` / `kindC_dim2_dead_of` then apply.

* `kindAC_not_alone` — in an upper triangular weakly orienting interpretation of any
  dimension with first entries `≥ 1`, if a state `i` with `f_i ≠ t_i` is live after
  `normMarkers` and is of kind (A) or (C), then some other intermediate state is live too.
* `live_unequal_alone_is_kindB` — equivalently: a live unequal state that is the only live
  intermediate state is of kind (B).
-/

namespace LogicUnity.Lanes.OpusC3

open LogicUnity.TrackC LogicUnity.Lanes.OpusC Matrix

variable {d : ℕ}

/-- The three kept states. -/
def emb3 (i : Fin (d + 1)) : Fin 3 → Fin (d + 1) := ![0, i, Fin.last d]

@[simp] theorem emb3_0 (i : Fin (d + 1)) : emb3 i 0 = 0 := rfl
@[simp] theorem emb3_1 (i : Fin (d + 1)) : emb3 i 1 = i := rfl
@[simp] theorem emb3_2 (i : Fin (d + 1)) : emb3 i 2 = Fin.last d := rfl

theorem emb3_strictMono (i : Fin (d + 1)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) :
    StrictMono (emb3 i) := by
  have h1 : (0 : Fin (d + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
  have h2 : i < Fin.last d := lt_of_le_of_ne (Fin.le_last i) hil
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> first | exact h1 | exact h2 | exact h1.trans h2

theorem emb3_injective (i : Fin (d + 1)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) :
    Function.Injective (emb3 i) := (emb3_strictMono i hi0 hil).injective

noncomputable def restrict3 (I : MatrixInterp d) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last d) : MatrixInterp 2 where
  mat σ a b := I.mat σ (emb3 i a) (emb3 i b)
  nonneg σ a b := I.nonneg _ _ _
  bottom_row σ b := by
    have e : emb3 i (Fin.last 2) = Fin.last d := rfl
    rw [e, I.bottom_row σ (emb3 i b)]
    have : (emb3 i b = Fin.last d) ↔ b = Fin.last 2 := by
      rw [← e]; exact (emb3_injective i hi0 hil).eq_iff
    by_cases hb : b = Fin.last 2
    · rw [if_pos (this.2 hb), if_pos hb]
    · rw [if_neg (fun h => hb (this.1 h)), if_neg hb]

/-- The vanishing of the terms through a dead state. -/
theorem dead_term_zero (I : MatrixInterp d) (hT : I.IsUpperTriangular) (i : Fin (d + 1))
    (hlive : Reach I i ∧ CoReach I i) (m : Fin (d + 1))
    (hm : ¬ Reach I m ∨ ¬ CoReach I m) (hml : m ≠ Fin.last d) (hm0 : m ≠ 0)
    (σ : Sym) (w : List Sym) (a b : Fin 3) :
    I.mat σ (emb3 i a) m * I.eval w m (emb3 i b) = 0 := by
  rcases hm with hm | hm
  · -- the left factor vanishes
    have : I.mat σ (emb3 i a) m = 0 := by
      fin_cases a
      · exact mat_eq_zero_of_reach I (reach_zero I) hm σ
      · exact mat_eq_zero_of_reach I hlive.1 hm σ
      · show I.mat σ (Fin.last d) m = 0
        rw [I.bottom_row, if_neg hml]
    rw [this, zero_mul]
  · have : I.eval w m (emb3 i b) = 0 := by
      fin_cases b
      · exact eval_colZero I (fun τ k hk => hT τ k 0 (Fin.pos_iff_ne_zero.mpr hk)) w m hm0
      · exact eval_eq_zero_of_coReach I hm hlive.2 w
      · exact eval_eq_zero_of_coReach I hm (coReach_last I) w
    rw [this, mul_zero]

/-- **The restriction is multiplicative** when every other intermediate state is dead. -/
theorem restrict3_eval (I : MatrixInterp d) (hT : I.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) (hlive : Reach I i ∧ CoReach I i)
    (hdead : ∀ m : Fin (d + 1), m ≠ 0 → m ≠ i → m ≠ Fin.last d → ¬ Reach I m ∨ ¬ CoReach I m) :
    ∀ (w : List Sym) (a b : Fin 3),
      (restrict3 I i hi0 hil).eval w a b = I.eval w (emb3 i a) (emb3 i b)
  | [], a, b => by
    simp only [MatrixInterp.eval, Matrix.one_apply, (emb3_injective i hi0 hil).eq_iff]
  | σ :: w, a, b => by
    show ∑ c, (restrict3 I i hi0 hil).mat σ a c * (restrict3 I i hi0 hil).eval w c b =
      ∑ m, I.mat σ (emb3 i a) m * I.eval w m (emb3 i b)
    have ih := restrict3_eval I hT i hi0 hil hlive hdead w
    simp only [ih]
    show ∑ c, I.mat σ (emb3 i a) (emb3 i c) * I.eval w (emb3 i c) (emb3 i b) = _
    rw [← Finset.sum_image (f := fun m => I.mat σ (emb3 i a) m * I.eval w m (emb3 i b))
      (fun x _ y _ h => emb3_injective i hi0 hil h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    have hm' : ∀ c, emb3 i c ≠ m := fun c hc => hm (Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩)
    have h0 : m ≠ 0 := fun h => hm' 0 h.symm
    have h1 : m ≠ i := fun h => hm' 1 h.symm
    have h2 : m ≠ Fin.last d := fun h => hm' 2 h.symm
    exact dead_term_zero I hT i hlive m (hdead m h0 h1 h2) h2 h0 σ w a b

theorem restrict3_weak (I : MatrixInterp d) (hT : I.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) (hlive : Reach I i ∧ CoReach I i)
    (hdead : ∀ m : Fin (d + 1), m ≠ 0 → m ≠ i → m ≠ Fin.last d → ¬ Reach I m ∨ ¬ CoReach I m)
    (hw : I.WeaklyOrients) : (restrict3 I i hi0 hil).WeaklyOrients := by
  intro r a b
  rw [restrict3_eval I hT i hi0 hil hlive hdead, restrict3_eval I hT i hi0 hil hlive hdead]
  exact hw r _ _

theorem restrict3_triangular (I : MatrixInterp d) (hT : I.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) : (restrict3 I i hi0 hil).IsUpperTriangular :=
  fun σ a b hab => hT σ _ _ (emb3_strictMono i hi0 hil hab)

theorem restrict3_reach (I : MatrixInterp d) (hT : I.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last d) (hlive : Reach I i ∧ CoReach I i)
    (hdead : ∀ m : Fin (d + 1), m ≠ 0 → m ≠ i → m ≠ Fin.last d → ¬ Reach I m ∨ ¬ CoReach I m) :
    Reach (restrict3 I i hi0 hil) 1 ∧ CoReach (restrict3 I i hi0 hil) 1 := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hlive
  refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
  · rw [restrict3_eval I hT i hi0 hil ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hdead]; exact hu
  · have := restrict3_eval I hT i hi0 hil ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hdead v 1 (Fin.last 2)
    rw [this]; exact hv

/-- **Kinds (A) and (C) cannot be live alone, any dimension.** -/
theorem kindAC_not_alone (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hne : I.mat .f i i ≠ I.mat .t i i)
    (hkind : (I.mat .f i i = 0 ∧ I.mat .d0 i i = 0 ∧ I.mat .d1 i i = 0) ∨
      (0 < I.mat .f i i ∧ 0 < I.mat .t i i ∧
        I.mat .d0 i i = 0 ∧ I.mat .d1 i i = 0 ∧ I.mat .d2 i i = 0))
    (hlive : Reach (normMarkers I) i ∧ CoReach (normMarkers I) i) :
    ∃ m : Fin (d + 1), m ≠ 0 ∧ m ≠ i ∧ m ≠ Fin.last d ∧
      Reach (normMarkers I) m ∧ CoReach (normMarkers I) m := by
  by_contra hno
  push Not at hno
  set J := normMarkers I with hJ
  have hdead : ∀ m : Fin (d + 1), m ≠ 0 → m ≠ i → m ≠ Fin.last d → ¬ Reach J m ∨ ¬ CoReach J m := by
    intro m h0 h1 h2
    by_cases hr : Reach J m
    · exact Or.inr (hno m h0 h1 h2 hr)
    · exact Or.inl hr
  have hTJ := normMarkers_triangular I hT
  have h00J := normMarkers_first I h00
  have hwJ := normMarkers_weak I hw
  have ef : J.mat .f = I.mat .f := normMarkers_digit I .f (by simp)
  have et : J.mat .t = I.mat .t := normMarkers_digit I .t (by simp)
  have e0 : J.mat .d0 = I.mat .d0 := normMarkers_digit I .d0 (by simp)
  have e1 : J.mat .d1 = I.mat .d1 := normMarkers_digit I .d1 (by simp)
  have e2 : J.mat .d2 = I.mat .d2 := normMarkers_digit I .d2 (by simp)
  -- i is neither the first nor the last state
  have hi0 : i ≠ 0 := by
    intro h
    obtain ⟨af, at', -⟩ := first_entries_one I (colZero_of_tri I hT) h00 hw
    exact hne (by rw [h, af, at'])
  have hil : i ≠ Fin.last d := by
    intro h
    apply hne
    rw [h, I.bottom_row, I.bottom_row]
  have hk : ¬ Kept i := fun h => h.elim hi0 hil
  set K := restrict3 J i hi0 hil with hK
  have hwK := restrict3_weak J hTJ i hi0 hil hlive hdead hwJ
  have hTK := restrict3_triangular J hTJ i hi0 hil
  have hlK := restrict3_reach J hTJ i hi0 hil hlive hdead
  have h00K : ∀ σ, 1 ≤ K.mat σ 0 0 := fun σ => h00J σ
  have zL : ∀ j, K.mat .lmark 1 j = 0 := by
    intro j
    show J.mat .lmark i (emb3 i j) = 0
    simp [hJ, normMarkers, normMat, hk]
  have zR : ∀ a, K.mat .rmark a 1 = 0 := by
    intro a
    show J.mat .rmark (emb3 i a) i = 0
    simp [hJ, normMarkers, normMat, hk]
  have kf : K.mat .f 1 1 = I.mat .f i i := by show J.mat .f i i = _; rw [ef]
  have kt : K.mat .t 1 1 = I.mat .t i i := by show J.mat .t i i = _; rw [et]
  have k0 : K.mat .d0 1 1 = I.mat .d0 i i := by show J.mat .d0 i i = _; rw [e0]
  have k1 : K.mat .d1 1 1 = I.mat .d1 i i := by show J.mat .d1 i i = _; rw [e1]
  have k2 : K.mat .d2 1 1 = I.mat .d2 i i := by show J.mat .d2 i i = _; rw [e2]
  rcases hkind with hA | hC
  · exact kindA_dim2_dead_of K hTK h00K hwK zL zR (by rw [kf]; exact hA.1)
      (by rw [kf, kt]; exact hne) (by rw [k0]; exact hA.2.1) (by rw [k1]; exact hA.2.2) hlK
  · exact kindC_dim2_dead_of K hTK h00K hwK zL zR (by rw [kf]; exact hC.1) (by rw [kt]; exact hC.2.1)
      (by rw [kf, kt]; exact hne) (by rw [k0]; exact hC.2.2.1) (by rw [k1]; exact hC.2.2.2.1)
      (by rw [k2]; exact hC.2.2.2.2) hlK

/-- **A live unequal state that is the only live intermediate state is of kind (B)**
(any dimension). -/
theorem live_unequal_alone_is_kindB (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hne : I.mat .f i i ≠ I.mat .t i i)
    (hlive : Reach (normMarkers I) i ∧ CoReach (normMarkers I) i)
    (halone : ∀ m : Fin (d + 1), m ≠ 0 → m ≠ i → m ≠ Fin.last d →
      ¬ (Reach (normMarkers I) m ∧ CoReach (normMarkers I) m)) :
    I.mat .t i i = 0 ∧ I.mat .d1 i i = 0 ∧ I.mat .d2 i i = 0 := by
  rcases unequal_diag_cases I hT hw i hne with hA | hB | hC
  · obtain ⟨m, h0, h1, h2, h3⟩ := kindAC_not_alone I hT h00 hw i hne (Or.inl hA) hlive
    exact absurd h3 (halone m h0 h1 h2)
  · exact hB
  · obtain ⟨m, h0, h1, h2, h3⟩ := kindAC_not_alone I hT h00 hw i hne (Or.inr hC) hlive
    exact absurd h3 (halone m h0 h1 h2)

end LogicUnity.Lanes.OpusC3

#print axioms LogicUnity.Lanes.OpusC3.restrict3_eval
#print axioms LogicUnity.Lanes.OpusC3.kindAC_not_alone
#print axioms LogicUnity.Lanes.OpusC3.live_unequal_alone_is_kindB
