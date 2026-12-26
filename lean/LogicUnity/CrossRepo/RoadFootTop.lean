import LogicUnity.CrossRepo.RoadFootBack

/-!
# Foothills B: infinitely many letters below one letter

On `RoadFootBack`: the last letter `a` becomes `b < a`, and an end part with at most `k` letters `≤ b` is copied with it.
* `acc_mono`: greater letters are no easier. So with a greatest letter `m` all runs end iff they end from the words `m m … m`
  (`enough_top`).
* `fan_not_wf`: a greatest letter above infinitely many letters that are pairwise incomparable: there are runs without end, already
  for `k = 0`. So `back_wf` needs its hypothesis, that each letter has finitely many letters below it, for partial orders. The case
  of one letter above the natural numbers in their order is open.
-/
namespace LogicUnity.CrossRepo.RoadFootBack
open Set
theorem fa_append {A : Type*} {R : A → A → Prop} {a b c d : List A} (h1 : List.Forall₂ R a c) (h2 : List.Forall₂ R b d) :
    List.Forall₂ R (a ++ b) (c ++ d) := List.rel_append h1 h2
theorem fa_cp {A : Type*} {R : A → A → Prop} {v w : List A} (h : List.Forall₂ R v w) (n : ℕ) : List.Forall₂ R (cp v n) (cp w n) := by
  induction n with
  | zero => simp [cp]
  | succ n ih => rw [cp_succ, cp_succ]; exact fa_append ih h
theorem fa_split {A : Type*} {R : A → A → Prop} {a b w : List A} (h : List.Forall₂ R (a ++ b) w) :
    ∃ c d, w = c ++ d ∧ List.Forall₂ R a c ∧ List.Forall₂ R b d := by
  refine ⟨w.take a.length, w.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · simpa using List.forall₂_take a.length h
  · simpa using List.forall₂_drop a.length h
variable {A : Type*} [PartialOrder A] [DecidableLE A] {k : ℕ}
theorem fa_count {b : A} {t t' : List A} (h : List.Forall₂ (· ≤ ·) t t') : t'.countP (· ≤ b) ≤ t.countP (· ≤ b) := by
  induction h with
  | nil => simp
  | @cons x y t t' hxy _ ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases c : y ≤ b
    · simp only [c, hxy.trans c, decide_true, if_true]; omega
    · simp only [c, decide_false]; simp only [Bool.false_eq_true, if_false]; omega

/-- **Greater letters are no easier**: if all runs from `w'` end, and `w` has the same length and nowhere a greater letter, then all
runs from `w` end. -/
theorem acc_mono {w w' : List A} (h : Acc (Bk (A := A) k) w') (le : List.Forall₂ (· ≤ ·) w w') : Acc (Bk (A := A) k) w := by
  induction h generalizing w with
  | intro w' _ ih =>
    refine ⟨w, fun y hy => ?_⟩
    cases hy with
    | del _ a =>
      obtain ⟨c, d, rfl, h1, h2⟩ := fa_split le
      obtain ⟨a', rfl⟩ : ∃ a', d = [a'] := List.length_eq_one_iff.1 h2.length_eq.symm
      exact ih c (.del _ _) h1
    | cp h t a b n ba few =>
      obtain ⟨c, d, rfl, h1, h2⟩ := fa_split le
      obtain ⟨a', rfl⟩ : ∃ a', d = [a'] := List.length_eq_one_iff.1 h2.length_eq.symm
      obtain ⟨h', t', rfl, h3, h4⟩ := fa_split h1
      have aa : a ≤ a' := by cases h2; assumption
      exact ih _ (.cp h' t' a' b n (ba.trans_le aa) ((fa_count h4).trans few))
        (fa_append h3 (fa_cp (fa_append h4 (.cons le_rfl .nil)) _))

/-- With a greatest letter `m` it is enough to look at the words `m m … m`. -/
theorem enough_top {m : A} (top : ∀ a, a ≤ m) : WellFounded (Bk (A := A) k) ↔ ∀ n, Acc (Bk (A := A) k) (List.replicate n m) := by
  refine ⟨fun h n => h.apply _, fun h => ⟨fun w => acc_mono (h w.length) ?_⟩⟩
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .cons (top a) ih

/-- The letters `1, 2, 3, …`, pairwise incomparable, below the greatest letter `0`. -/
def Fan : Type := ℕ
instance : DecidableEq Fan := inferInstanceAs (DecidableEq ℕ)
def Fan.of (n : ℕ) : Fan := n
instance : PartialOrder Fan where
  le a b := a = b ∨ b = Fan.of 0
  le_refl a := .inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · rcases h2 with rfl | rfl
      · exact .inr rfl
      · exact .inr rfl
  le_antisymm a b h1 h2 := by
    rcases h1 with h | h
    · exact h
    · rcases h2 with h' | h'
      · exact h'.symm
      · rw [h, h']
instance : DecidableLE Fan := fun a b => inferInstanceAs (Decidable (a = b ∨ b = Fan.of 0))
theorem Fan.le_iff (a b : ℕ) : Fan.of a ≤ Fan.of b ↔ a = b ∨ b = 0 := Iff.rfl

/-- **Infinitely many incomparable letters below one letter: runs without end, already for `k = 0`.** The run goes through the words
`0 1 2 … n 0`. -/
theorem fan_not_wf : ¬ WellFounded (Bk (A := Fan) 0) := by
  intro h
  let u : ℕ → List Fan := fun n => (List.range (n + 1)).map Fan.of
  have us : ∀ n, u (n + 1) = u n ++ [Fan.of (n + 1)] := fun n => by simp [u, List.range_succ (n := n + 1)]
  have u0 : ∀ n, u n = Fan.of 0 :: (List.range n).map (fun i => Fan.of (i + 1)) := fun n => by
    simp [u, List.range_succ_eq_map, Function.comp_def]
  have drop : ∀ (v w : List Fan), Relation.ReflTransGen (Bk (A := Fan) 0) w (w ++ v) := by
    intro v w
    induction v using List.reverseRecOn with
    | nil => simpa using Relation.ReflTransGen.refl
    | append_singleton v a ih => rw [← List.append_assoc]; exact ih.tail (.del _ _)
  have st : ∀ n, Relation.TransGen (Bk (A := Fan) 0) (u (n + 1) ++ [Fan.of 0]) (u n ++ [Fan.of 0]) := by
    intro n
    have a : Bk (A := Fan) 0 ([] ++ cp (u n ++ [Fan.of (n + 1)]) (1 + 1)) ([] ++ u n ++ [Fan.of 0]) := by
      refine .cp [] (u n) _ _ 1 (lt_of_le_of_ne ((Fan.le_iff _ _).2 (.inr rfl)) fun q => Nat.succ_ne_zero n q) ?_
      refine le_of_eq (List.countP_eq_zero.2 fun c hc => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      have := List.mem_range.1 hi
      simp only [decide_eq_true_eq, Fan.le_iff]; omega
    have e : ([] : List Fan) ++ cp (u n ++ [Fan.of (n + 1)]) (1 + 1) =
        (u (n + 1) ++ [Fan.of 0]) ++ (List.range (n + 1)).map (fun i => Fan.of (i + 1)) := by
      rw [← us]; conv_lhs => rw [cp_succ, cp_succ']
      simp only [cp, List.replicate_zero, List.flatten_nil, List.append_nil, List.nil_append]
      conv_lhs => rw [u0 (n + 1)]
      conv_rhs => rw [u0 (n + 1)]
      simp
    rw [e] at a
    exact Relation.TransGen.tail' (drop _ _) (by simpa using a)
  exact (wellFounded_iff_isEmpty_descending_chain.1 h.transGen).false ⟨fun n => u n ++ [Fan.of 0], st⟩
end LogicUnity.CrossRepo.RoadFootBack
