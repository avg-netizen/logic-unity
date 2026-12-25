import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrVal

/-!
# One named map on names over an arbitrary linear order, and two well-orders

Names over a linear order X are the nonincreasing lists of elements of X in the lexicographic order: ω^X. Nothing in this file needs ordinals.

* `plus B`: the map ξ ↦ β + ξ, β the name B. It needs no more than X and B. `plus_strict`; `plus_back`: **a preimage different from the point is a shorter list**, so finite sets of names have finite closed supersets along every linear order.
* `shift_ini`: the map ξ ↦ ω·ξ needs the map H = 1 + e on X. From H one gets the sequence of the first elements of X. `rng_shift`: **along `Rng f` it gives the range of f.**
* `Gap c`: for a colouring c : ℕ → Fin n a sum of n blocks; block t begins with `Gap.b t`, then the numbers of colour t, larger ones first, then a last element. `gap_wf`: it is a well-order if every colour is used finitely often.
  `gap_none`: **there is no family of immediate successors of all the b t**, whatever c is.
-/

namespace LogicUnity.CrossRepo.MainBenchNst
open Set
open LogicUnity.CrossRepo.MainMeasStr

set_option autoImplicit false

section
variable {X : Type*} [LinearOrder X]

/-- ξ ↦ β + ξ on lists. -/
def plus : List X → List X → List X
  | [], l => l
  | b :: B, [] => b :: B
  | b :: B, a :: l => if b < a then a :: l else b :: plus B (a :: l)

theorem plus_nil (B : List X) : plus B [] = B := by cases B <;> rfl

theorem plus_strict (B : List X) : StrictMono (plus B) := by
  induction B with
  | nil => exact fun _ _ h => h
  | cons b B ih =>
    intro l l' h
    cases l' with
    | nil => exact absurd h (List.not_lt_nil l)
    | cons a' l' =>
      cases l with
      | nil =>
        rw [plus, plus]
        split_ifs with q
        · exact List.cons_lt_cons_iff.mpr (.inl q)
        · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, by have := ih (List.nil_lt_cons a' l'); rwa [plus_nil] at this⟩)
      | cons a l =>
        have le : a ≤ a' := by
          rcases List.cons_lt_cons_iff.mp h with q | q
          exacts [q.le, q.1.le]
        rw [plus, plus]
        split_ifs with q q' q'
        · exact h
        · exact absurd (q.trans_le le) q'
        · exact List.cons_lt_cons_iff.mpr (.inl q')
        · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih h⟩)

/-- **Preimages are shorter.** -/
theorem plus_back (B : List X) (x : List X) : plus B x = x ∨ x.length < (plus B x).length := by
  induction B with
  | nil => exact .inl rfl
  | cons b B ih =>
    cases x with
    | nil => exact .inr (by simp [plus])
    | cons a l =>
      rw [plus]
      split_ifs with q
      · exact .inl rfl
      · right
        rcases ih with h | h
        · rw [h]; simp
        · simp only [List.length_cons] at h ⊢; omega

/-- Names go to names. -/
theorem plus_pw {B x : List X} (hB : B.Pairwise (· ≥ ·)) (hx : x.Pairwise (· ≥ ·)) : (plus B x).Pairwise (· ≥ ·) := by
  induction B with
  | nil => exact hx
  | cons b B ih =>
    cases x with
    | nil => exact hB
    | cons a l =>
      rw [plus]
      split_ifs with q
      · exact hx
      · refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ih hB.of_cons⟩
        have mem : ∀ (B : List X), c ∈ plus B (a :: l) → c ∈ B ∨ c ∈ a :: l := by
          intro B
          induction B with
          | nil => exact .inr
          | cons b' B ih' =>
            rw [plus]
            split_ifs
            · exact .inr
            · intro h
              rcases List.mem_cons.mp h with rfl | h
              · exact .inl (by simp)
              · exact (ih' h).imp_left fun h => List.mem_cons_of_mem _ h
        rcases mem B hc with h | h
        · exact List.rel_of_pairwise_cons hB h
        · rcases List.mem_cons.mp h with rfl | h
          · exact not_lt.mp q
          · exact (List.rel_of_pairwise_cons hx h : a ≥ c).trans (not_lt.mp q)

/-! ### ξ ↦ ω·ξ -/

/-- **From e ↦ 1 + e to the first elements.** m is the least element, H is increasing, and its values are all elements except m. -/
theorem shift_ini {H : X → X} (hH : StrictMono H) {m : X} (hm : ∀ x, m ≤ x) (h0 : ∀ x, H x ≠ m) (h1 : ∀ x, x ≠ m → ∃ y, H y = x) : Ini fun k => H^[k] m := by
  constructor
  · refine strictMono_nat_of_lt_succ fun k => ?_
    rw [Function.iterate_succ_apply]
    exact hH.iterate k ((hm _).lt_of_ne (h0 m).symm)
  · intro x k
    induction k generalizing x with
    | zero => intro l; exact absurd l (hm x).not_gt
    | succ k ih =>
      intro l
      dsimp only at l
      by_cases e : x = m
      · exact ⟨0, e.symm⟩
      · obtain ⟨y, rfl⟩ := h1 x e
        rw [Function.iterate_succ_apply'] at l
        obtain ⟨i, rfl⟩ := ih y (hH.lt_iff_lt.mp l)
        exact ⟨i+1, Function.iterate_succ_apply' _ _ _⟩

end

/-- **ω·ξ on the names over `Rng f` gives the range of f.** -/
theorem rng_shift {f : ℕ → ℕ} (hf : Function.Injective f) {H : Rng f → Rng f} (hH : StrictMono H) {m : Rng f} (hm : ∀ x, m ≤ x) (h0 : ∀ x, H x ≠ m) (h1 : ∀ x, x ≠ m → ∃ y, H y = x) (n : ℕ) :
    (∃ s, f s = n) ↔ (ofLex (H (Rng.b f n)).1).1 = n := by
  have I := shift_ini hH hm h0 h1
  obtain ⟨k, hk⟩ := rng_all hf I (Rng.b f n)
  have := rng_read I hk
  rwa [Function.iterate_succ_apply', hk] at this

/-! ### Immediate successors of n points -/

variable {n : ℕ} (c : ℕ → Fin n)

/-- n blocks, each with a first element, numbers in the inverse order, and a last element. -/
abbrev Gap : Type := Blk (C := Fin n ×ₗ Bool) fun k => toLex (c k, true)

/-- The first element of a block. -/
def Gap.b (t : Fin n) : Gap c := ⟨toLex (toLex (t, false), ⊤), fun _ e => absurd e (by simp)⟩

/-- The last element of a block. -/
def Gap.d (t : Fin n) : Gap c := ⟨toLex (toLex (t, true), ⊤), fun _ e => absurd e (by simp)⟩

/-- A number. -/
def Gap.k (k : ℕ) : Gap c := ⟨toLex (toLex (c k, true), ((OrderDual.toDual k : ℕᵒᵈ) : WithTop ℕᵒᵈ)), fun j e => by
  have : k = j := by simpa using e
  subst this; rfl⟩

theorem gap_wf (H : ∀ t, {k | c k = t}.Finite) : WellFoundedLT (Gap c) := blk_wf _ fun i => (H (ofLex i).1).subset fun k (e : toLex (c k, true) = i) => by
  rw [← e]; rfl

theorem Gap.b_d (t : Fin n) : Gap.b c t < Gap.d c t := (Prod.Lex.lt_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩))) : (Gap.b c t).1 < (Gap.d c t).1)

theorem Gap.d_b {t u : Fin n} (l : t < u) : Gap.d c t < Gap.b c u := (Prod.Lex.lt_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inl l))) : (Gap.d c t).1 < (Gap.b c u).1)

theorem Gap.b_k (k : ℕ) : Gap.b c (c k) < Gap.k c k := (Prod.Lex.lt_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩))) : (Gap.b c (c k)).1 < (Gap.k c k).1)

/-- **No family of immediate successors**: each number k would be at most the number that follows b (c k). -/
theorem gap_none : ¬ ∃ e : Fin n → Gap c, ∀ t, IsLeast {x | Gap.b c t < x} (e t) := by
  rintro ⟨e, he⟩
  have key (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ (ofLex (e (c k)).1).2 = ((OrderDual.toDual j : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
    have h1 : (Gap.b c (c k)).1 < (e (c k)).1 := (he (c k)).1
    have h2 : (e (c k)).1 ≤ (Gap.k c k).1 := (he (c k)).2 (Gap.b_k c k)
    have h2' : (ofLex (e (c k)).1).2 ≤ ((OrderDual.toDual k : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
      rcases Prod.Lex.le_iff.mp h2 with q | q
      · exfalso
        rcases Prod.Lex.lt_iff.mp h1 with r | r
        · -- strictly between (t, false) and (t, true)
          have q : (ofLex (e (c k)).1).1 < toLex (c k, true) := q
          have r : toLex (c k, false) < (ofLex (e (c k)).1).1 := r
          rcases Prod.Lex.lt_iff.mp q with q | ⟨q1, q2⟩
          · rcases Prod.Lex.lt_iff.mp r with r | ⟨r1, r2⟩
            · exact lt_asymm q r
            · exact absurd r1 q.ne'
          · rcases Prod.Lex.lt_iff.mp r with r | ⟨r1, r2⟩
            · exact absurd q1 r.ne'
            · revert q2 r2
              rcases (ofLex (ofLex (e (c k)).1).1).2 <;> simp
        · exact absurd r.2 not_top_lt
      · exact q.2
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) h2')
    refine ⟨OrderDual.ofDual j, ?_, hj.symm⟩
    rw [← hj] at h2'
    exact OrderDual.toDual_le_toDual.mp (WithTop.coe_le_coe.mp h2' : j ≤ OrderDual.toDual k)
  choose j hj ej using key
  have fin : (Set.range j).Finite := by
    refine ((Set.finite_range fun t : Fin n => (ofLex (e t).1).2).preimage (f := fun i : ℕ => ((OrderDual.toDual i : ℕᵒᵈ) : WithTop ℕᵒᵈ)) ?_).subset ?_
    · intro a _ b _ h; simpa using h
    · rintro _ ⟨k, rfl⟩; exact ⟨c k, ej k⟩
  obtain ⟨M, hM⟩ := fin.bddAbove
  exact absurd ((hj (M+1)).trans (hM ⟨M+1, rfl⟩)) (by omega)

end LogicUnity.CrossRepo.MainBenchNst
