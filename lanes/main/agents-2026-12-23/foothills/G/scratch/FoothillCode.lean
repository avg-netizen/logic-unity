import LogicUnity.CrossRepo.RoadCrossRootFoothillStack

/-!
# One stack: states as inner nodes of a code

`FoothillStack.rank_lt` bounds the ranks of a terminating system with one stack, `q` states and
`k` letters by `ω ^ (q * k)`. Here is a system with `q = N + 1` states and `k = K + 1` letters in
which rank `ω ^ (q * (k - 1))` is reached (`le_rank`), so that `ω ^ (q * (k - 1) + 1)` is the least
bound one can hope for.

The states are the inner nodes of a tree of code words. In the state `j < N` the letter `0` leads
to `j + 1`; every other letter ends a code word and leads back to the state `0`. In the state `N`
all letters end a code word. There are `q * (k - 1) + 1` code words, one for each level.
-/

namespace LogicUnity.FoothillCode

open Ordinal LogicUnity.FoothillStack

variable {N K : ℕ}

/-- The code word that ends with the letter `a` in the state `j` has the level `j * K + a - 1`,
and `q * K` for `j = N`, `a = 0`. The first component says whether a code word ends here. -/
def ends (j : Fin (N + 1)) (a : Fin (K + 1)) : Prop := a ≠ 0 ∨ (j : ℕ) = N

instance (j : Fin (N + 1)) (a : Fin (K + 1)) : Decidable (ends j a) := by unfold ends; infer_instance

def level (j : Fin (N + 1)) (a : Fin (K + 1)) : ℕ :=
  if (a : ℕ) = 0 then (N + 1) * K else j * K + (a - 1)

/-- The levels of the code words that are met when `w` is read from the state `j`. -/
def parse : Fin (N + 1) → List (Fin (K + 1)) → List ℕ
  | _, [] => []
  | j, a :: w => if ends j a then level j a :: parse (0 : Fin (N + 1)) w else parse (j + 1) w

/-- `w` is a sequence of whole code words of levels below `i`. -/
def Below (i : ℕ) (w : List (Fin (K + 1))) : Prop :=
  ∃ l : List ℕ, (∀ x ∈ l, x < i) ∧ ∀ u, parse (0 : Fin (N + 1)) (w ++ u) = l ++ parse (0 : Fin (N + 1)) u

inductive Rule : Fin (N + 1) → Fin (K + 1) → Fin (N + 1) → List (Fin (K + 1)) → Prop
  | next (j a) (h : ¬ ends j a) : Rule j a (j + 1) []
  | code (j a w) (h : ends j a) (hw : Below (N := N) (level j a) w) : Rule j a 0 w

theorem wf : WellFounded (Step (Rule (N := N) (K := K))) := by
  let r := Prod.Lex (Relation.CutExpand (· < · : ℕ → ℕ → Prop)) (· < · : ℕ → ℕ → Prop)
  have hr : WellFounded r := (WellFounded.cutExpand wellFounded_lt).prod_lex wellFounded_lt
  let g : Fin (N + 1) × List (Fin (K + 1)) → Multiset ℕ × ℕ :=
    fun c => (Multiset.ofList (parse c.1 c.2), c.2.length)
  refine Subrelation.wf (r := InvImage r g) ?_ (InvImage.wf g hr)
  rintro d ⟨j, _⟩ ⟨a, u, p, w, rfl, h, rfl⟩
  change r (g _) (g _)
  change Rule j a p w at h
  cases h with
  | next h =>
    have : g (j, a :: u) = (Multiset.ofList (parse (j + 1) u), u.length + 1) := by
      simp [g, parse, h]
    rw [this]
    exact .right _ (by simp)
  | code _ h hw =>
    obtain ⟨l, hl, h1⟩ := hw
    refine .left _ _ ⟨Multiset.ofList l, level j a, fun x hx => hl x (Multiset.mem_coe.1 hx), ?_⟩
    simp only [parse, h, if_true, h1, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    abel

instance : IsWellFounded _ (Step (Rule (N := N) (K := K))) := ⟨wf⟩

local notation "rk" => IsWellFounded.rank (Step (Rule (N := N) (K := K)))

/-- In the state `j`, `j` times the letter `0` have been read. -/
theorem run_zeros (j : Fin (N + 1)) (u : List (Fin (K + 1))) :
    Relation.ReflTransGen (fun c d => Step (Rule (N := N) (K := K)) d c)
      (0, List.replicate j 0 ++ u) (j, u) ∧
    parse (0 : Fin (N + 1)) (List.replicate j (0 : Fin (K + 1)) ++ u) = parse j u := by
  obtain ⟨j, hj⟩ := j
  induction j generalizing u with
  | zero => exact ⟨.refl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (0 :: u) (by omega)
    have h3 : ¬ ends (⟨j, by omega⟩ : Fin (N + 1)) (0 : Fin (K + 1)) := by
      simp only [ends, ne_eq, not_true_eq_false, false_or]; omega
    have h4 : (⟨j, by omega⟩ : Fin (N + 1)) + 1 = ⟨j + 1, hj⟩ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (by simpa using hj)]
    have h5 : List.replicate (j + 1) (0 : Fin (K + 1)) ++ u = List.replicate j 0 ++ 0 :: u := by
      rw [List.replicate_succ']; simp
    simp only [h5]
    refine ⟨h1.tail ⟨0, u, ⟨j + 1, hj⟩, [], rfl, h4 ▸ .next _ _ h3, rfl⟩, ?_⟩
    rw [h2, parse, if_neg h3, h4]

/-- For each level up to `(N + 1) * K` there is a code word. -/
theorem exists_code {i : ℕ} (hi : i ≤ (N + 1) * K) :
    ∃ (j : Fin (N + 1)) (a : Fin (K + 1)), ends j a ∧ level j a = i := by
  rcases hi.eq_or_lt with rfl | hi
  · exact ⟨Fin.last N, 0, .inr rfl, by simp [level]⟩
  · have hK : 0 < K := by rcases Nat.eq_zero_or_pos K with rfl | h <;> simp_all
    refine ⟨⟨i / K, (Nat.div_lt_iff_lt_mul hK).2 hi⟩,
      ⟨i % K + 1, by have := Nat.mod_lt i hK; omega⟩, .inl (by simp [Fin.ext_iff]), ?_⟩
    simp [level, Nat.div_add_mod' i K]

/-- The word `w` read in the state `0` ends there and adds at least `α`. -/
def Adds (w : List (Fin (K + 1))) (α : Ordinal) : Prop := ∀ u, rk (0, u) + α ≤ rk (0, w ++ u)

theorem Adds.pow {w : List (Fin (K + 1))} {α : Ordinal} (h : Adds (N := N) w α) (n : ℕ) :
    Adds (N := N) (List.replicate n w).flatten (α * n) := by
  intro u
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one, ← add_assoc, List.replicate_succ, List.flatten_cons,
      List.append_assoc]
    exact (by gcongr : _ ≤ _).trans (h _)

theorem add_limit_le {x l y : Ordinal} (hl : Order.IsSuccLimit l)
    (h : ∀ β < l, x + β ≤ y) : x + l ≤ y := by
  have h0 : x ≤ y := by simpa using h 0 hl.bot_lt
  rw [← Ordinal.le_sub_of_le h0]
  exact hl.le_iff_forall_le.2 fun β hβ => (Ordinal.le_sub_of_le h0).2 (h β hβ)

/-- For each level `i` there is a word that adds `ω ^ i` and is read as one code word. -/
theorem adds_code (i : ℕ) (hi : i ≤ (N + 1) * K) : ∃ w : List (Fin (K + 1)),
    Adds (N := N) w (ω ^ (i : Ordinal)) ∧ ∀ u, parse (0 : Fin (N + 1)) (w ++ u) = i :: parse (0 : Fin (N + 1)) u := by
  induction i with
  | zero =>
    obtain ⟨j, a, he, hl⟩ := exists_code (N := N) hi
    refine ⟨List.replicate j 0 ++ [a], fun u => ?_, fun u => ?_⟩
    · rw [Nat.cast_zero, opow_zero, List.append_assoc]
      refine Order.add_one_le_of_lt (lt_of_lt_of_le ?_
        (rk_exit_le (R := Rule) (c := (0, List.replicate j 0)) (r := j) ?_ ([a] ++ u)))
      · exact IsWellFounded.rank_lt_of_rel
          ⟨a, u, 0, [], rfl, .code _ _ _ he ⟨[], by simp, fun _ => rfl⟩, rfl⟩
      · simpa [Exits] using (run_zeros j []).1
    · rw [List.append_assoc, (run_zeros j _).2, List.singleton_append, parse, if_pos he, hl]
  | succ i ih =>
    obtain ⟨w, hw, hp⟩ := ih (by omega)
    obtain ⟨j, a, he, hl⟩ := exists_code (N := N) hi
    refine ⟨List.replicate j 0 ++ [a], fun u => ?_, fun u => ?_⟩
    · rw [List.append_assoc]
      refine le_trans ?_
        (rk_exit_le (R := Rule) (c := (0, List.replicate j 0)) (r := j) ?_ ([a] ++ u))
      · rw [Nat.cast_succ, opow_add_one]
        refine add_limit_le (isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0)
          fun β hβ => ?_
        obtain ⟨γ, hγ, hβ⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hβ
        obtain ⟨n, rfl⟩ := lt_omega0.1 hγ
        refine (by gcongr : _ ≤ rk (0, u) + ω ^ (i : Ordinal) * n).trans ((hw.pow n u).trans ?_)
        refine (IsWellFounded.rank_lt_of_rel (r := Step Rule)
          ⟨a, u, 0, _, rfl, .code _ _ (List.replicate n w).flatten he ?_, rfl⟩).le
        clear hβ hγ
        refine ⟨List.replicate n i, fun x hx => ?_, fun v => ?_⟩
        · rw [List.eq_of_mem_replicate hx, hl]; exact Nat.lt_succ_self i
        · induction n with
          | zero => rfl
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, List.append_assoc, hp, ihn]
            rfl
      · simpa [Exits] using (run_zeros j []).1
    · rw [List.append_assoc, (run_zeros j _).2, List.singleton_append, parse, if_pos he, hl]

/-- **A terminating system with one stack, `N + 1` states and `K + 1` letters, in which rank
`ω ^ ((N + 1) * K)` is reached.** -/
theorem le_rank (N K : ℕ) : ∃ w : List (Fin (K + 1)),
    ω ^ (((N + 1) * K : ℕ) : Ordinal) ≤ IsWellFounded.rank (Step (Rule (N := N) (K := K))) (0, w) := by
  obtain ⟨w, hw, -⟩ := adds_code (N := N) (K := K) _ le_rfl
  have := hw []
  rw [rk_nil, zero_add, List.append_nil] at this
  exact ⟨w, this⟩

end LogicUnity.FoothillCode

