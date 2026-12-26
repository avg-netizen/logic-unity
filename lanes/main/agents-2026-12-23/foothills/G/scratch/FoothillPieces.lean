import LogicUnity.CrossRepo.RoadCrossRootFoothillStack
import LogicUnity.CrossRepo.RoadCrossRootFoothillStates

/-!
# Ranks bounded by the number of kinds of pieces

One principle behind the bounds of `FoothillStack`, `FoothillStates`, `FoothillTerms` and
`FoothillCounter`. There are configurations `c` with an ordinal `rk c`, kinds of pieces `x` with
an ordinal `r x`, and thresholds `θ m`, strictly increasing in the ordinal `m`. Two hypotheses:

* `Pass`: a whole of size at least `θ m` contains a piece of size at least `θ m`, and no piece is
  larger than the whole. (So `θ m` is closed under the operation that builds wholes from pieces.)
* `Supp`: a piece is as large as what it leads to: below `r x` there are configurations of sizes
  cofinal in `r x`.

Then no level between two thresholds is empty (`level`). So with `N` kinds everything lies below
`θ N` (`lt_of_finite`), and if the kinds are `N` increasing sequences with limits, everything lies
below `θ (ω * (N + 1))` (`lt_of_chains`).
-/

namespace LogicUnity.FoothillPieces

open Ordinal

universe u
variable {C K : Type*} (rk : C → Ordinal.{u}) (r : K → Ordinal.{u}) (θ : Ordinal.{u} → Ordinal.{u})

/-- A large whole contains a large piece, and no piece is larger than the whole. -/
def Pass : Prop := ∀ c m, θ m ≤ rk c → ∃ x, θ m ≤ r x ∧ r x ≤ rk c

/-- A piece is as large as what it leads to. -/
def Supp : Prop := ∀ x, ∀ α < r x, ∃ c, α ≤ rk c ∧ rk c < r x

variable {rk r θ}

/-- **No level is empty.** -/
theorem level (hθ : StrictMono θ) (hP : Pass rk r θ) (hS : Supp rk r) {m n : Ordinal.{u}}
    (hmn : m < n) {c : C} (h : θ n ≤ rk c) : ∃ x, θ m ≤ r x ∧ r x < θ (m + 1) := by
  by_contra hc
  push Not at hc
  set B : Set Ordinal := {α | θ (m + 1) ≤ α ∧ ∃ x, r x = α} with hB
  have hne : B.Nonempty := by
    obtain ⟨x, hx, -⟩ := hP c n h
    exact ⟨_, (hθ.monotone (Order.add_one_le_of_lt hmn)).trans hx, x, rfl⟩
  obtain ⟨h1, x, h2⟩ := csInf_mem hne
  rw [← h2] at h1
  obtain ⟨d, h3, h4⟩ := hS x (θ m) ((hθ (Order.lt_add_one_iff.2 le_rfl)).trans_le h1)
  obtain ⟨y, h5, h6⟩ := hP d m h3
  have h7 : sInf B ≤ r y := csInf_le' ⟨hc y h5, y, rfl⟩
  rw [← h2] at h7
  exact absurd (h6.trans_lt h4) (not_lt.2 h7)

/-- Kinds of different levels are different; more exactly, a larger level has a larger piece. -/
theorem lt_of_level (hθ : StrictMono θ) {m n : Ordinal.{u}} (hmn : m < n) {x y : K}
    (hx : r x < θ (m + 1)) (hy : θ n ≤ r y) : r x < r y :=
  hx.trans_le ((hθ.monotone (Order.add_one_le_of_lt hmn)).trans hy)

/-- **Finitely many kinds: all sizes are below the threshold with their number.** -/
theorem lt_of_finite [Finite K] (hθ : StrictMono θ) (hP : Pass rk r θ) (hS : Supp rk r) (c : C) :
    rk c < θ (Nat.card K : ℕ) := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨x, hx, -⟩ := hP c _ h
  have hex : ∀ m : Fin (Nat.card K), _ := fun m =>
    level hθ hP hS (m := ((m : ℕ) : Ordinal)) (by exact_mod_cast m.2) h
  choose f hf1 hf2 using hex
  let g : Option (Fin (Nat.card K)) → K := fun o => o.elim x f
  have hg : Function.Injective g := by
    have h1 : ∀ m, r (f m) < r x := fun m =>
      lt_of_level hθ (by exact_mod_cast m.2) (hf2 m) hx
    have h2 : ∀ m n, m < n → r (f m) < r (f n) := fun m n hmn =>
      lt_of_level hθ (by exact_mod_cast hmn) (hf2 m) (hf1 n)
    rintro (_ | m) (_ | n) he
    · rfl
    · exact absurd (congrArg r he) (h1 n).ne'
    · exact absurd (congrArg r he) (h1 m).ne
    · rcases lt_trichotomy m n with hlt | rfl | hlt
      · exact absurd (congrArg r he) (h2 m n hlt).ne
      · rfl
      · exact absurd (congrArg r he) (h2 n m hlt).ne'
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at this
  omega

/-- **Kinds in finitely many increasing sequences with limits.** `F` is the finite set of
sequences, `r (f, n)` increases with `n`, and `n = ⊤` is allowed. -/
theorem lt_of_chains {F : Type*} [Finite F] {r : F × WithTop ℕ → Ordinal.{u}}
    (hr : ∀ f, Monotone fun n => r (f, n)) (hθ : StrictMono θ) (hP : Pass rk r θ)
    (hS : Supp rk r) (c : C) : rk c < θ (ω * ((Nat.card F : ℕ) + 1)) := by
  by_contra h
  rw [not_lt] at h
  have hlt : ∀ (i : Fin (Nat.card F + 1)) (j : ℕ),
      ω * ((i : ℕ) : Ordinal.{u}) + j < ω * ((Nat.card F : ℕ) + 1) := by
    intro i j
    calc ω * ((i : ℕ) : Ordinal.{u}) + j < ω * ((i : ℕ) : Ordinal.{u}) + ω := by
          gcongr; exact natCast_lt_omega0 j
      _ = ω * (((i : ℕ) : Ordinal.{u}) + 1) := (mul_add_one _ _).symm
      _ ≤ _ := by gcongr; exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hex : ∀ (i : Fin (Nat.card F + 1)) (j : ℕ), _ := fun i j => level hθ hP hS (hlt i j) h
  choose g hg1 hg2 using hex
  -- for each block, one sequence is met infinitely often
  have hpig : ∀ i, ∃ f, Set.Infinite {j | (g i j).1 = f} := by
    intro i
    obtain ⟨f, hf⟩ := Finite.exists_infinite_fiber fun j => (g i j).1
    exact ⟨f, Set.infinite_coe_iff.1 hf⟩
  choose f hf using hpig
  have hinj2 : ∀ i, Set.InjOn (fun j => (g i j).2) {j | (g i j).1 = f i} := by
    intro i j hj k hk hjk
    have e : g i j = g i k := Prod.ext (hj.trans hk.symm) hjk
    rcases lt_trichotomy j k with hlt | rfl | hlt
    · exact absurd (congrArg r e) (lt_of_level hθ (by gcongr) (hg2 i j) (hg1 i k)).ne
    · rfl
    · exact absurd (congrArg r e) (lt_of_level hθ (by gcongr) (hg2 i k) (hg1 i j)).ne'
  have hinj : ∀ i i' : Fin (Nat.card F + 1), i < i' → f i ≠ f i' := by
    intro i i' hii he
    obtain ⟨j', hj', hj2⟩ : ∃ j', (g i' j').1 = f i' ∧ (g i' j').2 ≠ ⊤ := by
      by_contra hc
      push Not at hc
      refine hf i' (Set.Subsingleton.finite fun j hj k hk => hinj2 i' hj hk ?_)
      exact (hc j hj).trans (hc k hk).symm
    have hsmall : ∀ j, r (g i j) < r (g i' j') := fun j => by
      refine lt_of_level hθ ?_ (hg2 i j) (hg1 i' j')
      calc ω * ((i : ℕ) : Ordinal.{u}) + j < ω * ((i : ℕ) : Ordinal.{u}) + ω := by
            gcongr; exact natCast_lt_omega0 j
        _ = ω * (((i : ℕ) : Ordinal.{u}) + 1) := (mul_add_one _ _).symm
        _ ≤ ω * ((i' : ℕ) : Ordinal.{u}) := by gcongr; exact_mod_cast hii
        _ ≤ _ := le_add_right le_rfl
    -- so all second components stay below that of `g i' j'`
    have hsnd : ∀ j ∈ {j | (g i j).1 = f i}, (g i j).2 < (g i' j').2 := by
      intro j hj
      by_contra hle
      rw [not_lt] at hle
      have h1 := hr (f i) hle
      have e1 : ((f i, (g i j).2) : F × WithTop ℕ) = g i j := Prod.ext hj.symm rfl
      have e2 : ((f i, (g i' j').2) : F × WithTop ℕ) = g i' j' := Prod.ext (he.trans hj'.symm) rfl
      simp only [e1, e2] at h1
      exact absurd (hsmall j) (not_lt.2 h1)
    refine (hf i) (Set.Finite.of_injOn (t := Set.Iio (g i' j').2) hsnd (hinj2 i) ?_)
    obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 hj2
    rw [← hN]
    refine ((Set.finite_Iio N).image (fun n : ℕ => (n : WithTop ℕ))).subset fun x hx => ?_
    have hx' : x ≠ ⊤ := by rintro rfl; exact not_top_lt (Set.mem_Iio.1 hx)
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.1 hx'
    exact ⟨y, by simpa using hx, rfl⟩
  have hfi : Function.Injective f := by
    intro i i' he
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · exact absurd he (hinj i i' hlt)
    · rfl
    · exact absurd he.symm (hinj i' i hlt)
  have := Nat.card_le_card_of_injective f hfi
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem strictMono_opow : StrictMono fun m : Ordinal.{u} => ω ^ m := fun _ _ h =>
  (opow_lt_opow_iff_right one_lt_omega0).2 h

theorem strictMono_opow_opow : StrictMono fun m : Ordinal.{u} => ω ^ ω ^ m := fun _ _ h =>
  strictMono_opow (strictMono_opow h)

/-! ### The two earlier bounds -/

/-- The bound for one stack, `FoothillStack.rank_lt`, from the principle. -/
theorem stack_rank_lt {Q A : Type*} [Finite Q] [Finite A] {R : Q → A → Q → List A → Prop}
    [IsWellFounded (Q × List A) (FoothillStack.Step R)] (c : Q × List A) :
    IsWellFounded.rank (FoothillStack.Step R) c < ω ^ ((Nat.card (Q × A) : ℕ) : Ordinal) := by
  refine lt_of_finite (K := Q × A) (θ := fun m => ω ^ m)
    (r := fun x => IsWellFounded.rank (FoothillStack.Step R) (x.1, [x.2])) strictMono_opow ?_ ?_ c
  · intro c m h
    obtain ⟨p, a, h1, h2⟩ := FoothillStack.exists_head m c.1 c.2 h
    exact ⟨(p, a), h1, h2⟩
  · intro x α hα
    beta_reduce at hα ⊢
    rw [IsWellFounded.rank_eq, Ordinal.lt_iSup_iff] at hα
    obtain ⟨⟨d, hd⟩, hα⟩ := hα
    exact ⟨d, Order.lt_succ_iff.1 hα, IsWellFounded.rank_lt_of_rel hd⟩

/-- The bound for copying, `FoothillStates.rank_lt`, from the principle. -/
theorem states_rank_lt {Q A : Type*} [Finite Q] [Finite A] {R : Q → A → Q → List (List A) → Prop}
    (E : Q → Q → Prop) (c : Q × List (List A)) :
    FoothillStates.rk R E c < ω ^ ω ^ ((Nat.card (Q × A × (Q → Q → Prop)) : ℕ) : Ordinal) := by
  have wf_of : ∀ {F : Q → Q → Prop} {c α}, α < FoothillStates.rk R F c →
      WellFounded (FoothillStates.Step R F) := by
    intro F c α h
    by_contra hF
    simp only [FoothillStates.rk, hF, dif_neg, not_false_eq_true] at h
    exact absurd h (not_lt.2 zero_le)
  refine lt_of_finite (C := (Q → Q → Prop) × Q × List (List A)) (K := Q × A × (Q → Q → Prop))
    (rk := fun c => FoothillStates.rk R c.1 c.2) (θ := fun m => ω ^ ω ^ m)
    (r := FoothillStates.lrk R) strictMono_opow_opow ?_ ?_ (E, c)
  · intro c m h
    have hF := wf_of ((opow_pos _ omega0_pos).trans_le h)
    obtain ⟨p, s, h1, h2⟩ := FoothillStates.exists_word hF _ c.2.2 c.2.1 h
    obtain ⟨r, a, u, h3, h4⟩ := FoothillStates.exists_letter hF m s p h1
    exact ⟨(r, a, _), h3, h4.trans h2⟩
  · intro x α hα
    have hF := wf_of hα
    by_contra hc
    push Not at hc
    refine absurd hα (not_lt.2 (FoothillStates.rk_le fun d hd => ?_))
    by_contra hd'
    exact absurd (FoothillStates.rk_lt hF hd) (not_lt.2 (hc (x.2.2, d) (not_lt.1 hd')))

end LogicUnity.FoothillPieces

