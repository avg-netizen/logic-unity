import LogicUnity.CrossRepo.RoadCrossRootFoothillLimit
import Mathlib.SetTheory.Ordinal.Rank

/-!
# The method of limits of copies has no ceiling

For every well-founded relation `T` on the natural numbers there is a system over the three letters
`0 < 1 < 2` to which `FoothillLimit.wf_of_rare` applies and in which the ranks are at least those
of `T` (`rank_le`). With `1` nothing is copied. With `0` one may copy the parts of the words

    2 0 1…1 0 1…1 0 … 0 1…1 0

in which the lengths of the blocks of `1` fall in the sense of `T`.

A chain of `T` is kept in the word `2 0 1^m₁ 0 … 0 1^mⱼ 0 2`. The last `2` becomes any number of
letters `1`. Then the last `1` becomes `0`, and everything is copied once. After taking letters
away, the chain is longer by one number, and the `2` is back at the end.
-/

namespace LogicUnity.FoothillLimitRanks
open Set LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit

variable (T : ℕ → ℕ → Prop)

/-- The numbers of `ms` fall in the sense of `T`. -/
def Falls (ms : List ℕ) : Prop := ∀ u a b w, ms = u ++ a :: b :: w → T b a

/-- `1^m₁ 0 1^m₂ 0 … 1^mⱼ 0`. -/
def P : List ℕ → List (Fin 3)
  | [] => []
  | m :: ms => List.replicate m 1 ++ 0 :: P ms

/-- What may be copied with `b`. -/
def F (b : Fin 3) (t : List (Fin 3)) : Prop :=
  t = [] ∨ (b = 0 ∧ ∃ ms u w, Falls T ms ∧ u ++ t ++ w = 2 :: 0 :: P ms)

variable {T}

theorem P_append (ms : List ℕ) (m : ℕ) : P (ms ++ [m]) = P ms ++ (List.replicate m 1 ++ [0]) := by
  induction ms with
  | nil => rfl
  | cons a ms ih => simp only [List.cons_append, P, ih, List.append_assoc]

theorem Falls.tail {m : ℕ} {ms : List ℕ} (h : Falls T (m :: ms)) : Falls T ms :=
  fun u a b w e => h (m :: u) a b w (by rw [e]; rfl)

theorem Falls.snoc {ms : List ℕ} {y m : ℕ} (h : Falls T (ms ++ [y])) (hm : T m y) :
    Falls T (ms ++ [y] ++ [m]) := by
  intro u a b w e
  rcases w.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
  · have e' : ms ++ [y, m] = u ++ [a, b] := by simpa using e
    obtain ⟨-, h2⟩ := List.append_inj' e' rfl
    simp only [List.cons.injEq, and_true] at h2
    rw [← h2.1, ← h2.2]; exact hm
  · have e' : ms ++ [y] ++ [m] = (u ++ a :: b :: w) ++ [c] := by simpa using e
    exact h u a b w (List.append_inj' e' rfl).1

/-- The first `0` of a word can be found in one way only. -/
theorem first_zero {v v' r r' : List (Fin 3)} (h : v ++ 0 :: r = v' ++ 0 :: r') (hv : 0 ∉ v)
    (hv' : 0 ∉ v') : v = v' ∧ r = r' := by
  induction v generalizing v' with
  | nil =>
    cases v' with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons c v' => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                   exact absurd (h.1 ▸ List.mem_cons_self) hv'
  | cons c v ih =>
    cases v' with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
             exact absurd (h.1 ▸ List.mem_cons_self) hv
    | cons c' v' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2 (fun q => hv (.tail _ q)) (fun q => hv' (.tail _ q))
      exact ⟨by rw [h.1, h1], h2⟩

theorem ones (m : ℕ) : (0 : Fin 3) ∉ List.replicate m 1 := fun h => by
  have := List.eq_of_mem_replicate h
  exact absurd this (by decide)

/-- Two neighbouring blocks have lengths that fall in the sense of `T`. -/
theorem blocks {ms : List ℕ} (hms : Falls T ms) {v v' w : List (Fin 3)} (hv : 0 ∉ v)
    (hv' : 0 ∉ v') (h : v ++ 0 :: (v' ++ 0 :: w) = P ms) : T v'.length v.length := by
  rcases ms with _ | ⟨a, _ | ⟨b, ms⟩⟩
  · simp [P] at h
  · obtain ⟨-, h2⟩ := first_zero h hv (ones a)
    simp [P] at h2
  · obtain ⟨rfl, h2⟩ := first_zero h hv (ones a)
    obtain ⟨rfl, -⟩ := first_zero h2 hv' (ones b)
    simpa using hms [] a b ms rfl

theorem blocks_in {ms : List ℕ} (hms : Falls T ms) {u v v' w : List (Fin 3)} (hv : 0 ∉ v)
    (hv' : 0 ∉ v') (h : u ++ 0 :: (v ++ 0 :: (v' ++ 0 :: w)) = P ms) : T v'.length v.length := by
  induction ms generalizing u with
  | nil => simp [P] at h
  | cons a ms ih =>
    by_cases hu : 0 ∈ u
    · obtain ⟨u1, u2, rfl, hu1⟩ := List.eq_append_cons_of_mem hu
      rw [List.append_assoc, List.cons_append] at h
      exact ih hms.tail (first_zero h hu1 (ones a)).2
    · exact blocks hms.tail hv hv' (first_zero h hu (ones a)).2

theorem F_blocks {u v v' w : List (Fin 3)} (hv : 0 ∉ v) (hv' : 0 ∉ v')
    (h : F T 0 (u ++ 0 :: (v ++ 0 :: (v' ++ 0 :: w)))) : T v'.length v.length := by
  rcases h with h | ⟨-, ms, u', w', hms, h⟩
  · simp at h
  · have h' : (u' ++ u) ++ 0 :: (v ++ 0 :: (v' ++ 0 :: (w ++ w'))) = [2] ++ 0 :: P ms := by
      simpa using h
    by_cases hu : 0 ∈ u' ++ u
    · obtain ⟨u1, u2, e, hu1⟩ := List.eq_append_cons_of_mem hu
      rw [e, List.append_assoc, List.cons_append] at h'
      exact blocks_in hms hv hv' (first_zero h' hu1 (by decide)).2
    · exact blocks hms hv hv' (first_zero h' hu (by decide)).2

theorem rare (hT : WellFounded T) : Rare (F T) := by
  refine ⟨?_, ?_⟩
  · rintro b u v w (h | ⟨hb, ms, u', w', hms, h⟩)
    · simp only [List.append_eq_nil_iff] at h; exact .inl h.1.2
    · exact .inr ⟨hb, ms, u' ++ u, w ++ w', hms, by simpa using h⟩
  · intro x b _ h
    by_contra inf
    have hb : b = 0 := by
      rcases h 1 with h | ⟨h, -⟩
      · simp [fac] at h
      · exact h
    subst hb
    have nxt : ∀ q, ∃ j, q < j ∧ x j = 0 := fun q => by
      obtain ⟨j, h1, h2⟩ := Set.Infinite.exists_gt inf q; exact ⟨j, h2, h1⟩
    classical
    let s : ℕ → ℕ := fun q => Nat.find (nxt q)
    have s1 : ∀ q, q < s q := fun q => (Nat.find_spec (nxt q)).1
    have s2 : ∀ q, x (s q) = 0 := fun q => (Nat.find_spec (nxt q)).2
    have s3 : ∀ q, (0 : Fin 3) ∉ fac x (q + 1) (s q) := by
      intro q hq
      simp only [fac, List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, h0⟩ := hq
      exact Nat.find_min (nxt q) (show q + 1 + i < s q by omega) ⟨by omega, h0⟩
    let z : ℕ → ℕ := fun i => s^[i] (s 0)
    have z1 : ∀ i, z (i + 1) = s (z i) := fun i => Function.iterate_succ_apply' s i _
    have z2 : ∀ i, x (z i) = 0 := fun i => by
      cases i with
      | zero => exact s2 _
      | succ i => rw [z1]; exact s2 _
    have one : ∀ j, x j = 0 → fac x j (j + 1) = [0] := fun j hj => by simp [fac, hj]
    have key : ∀ i, T (z (i + 2) - (z (i + 1) + 1)) (z (i + 1) - (z i + 1)) := by
      intro i
      have a1 := s1 (z i); rw [← z1] at a1
      have a2 : z (i + 1) < z (i + 2) := by
        have := s1 (z (i + 1)); rw [← z1] at this; exact this
      have e : fac x 0 (z (i + 2) + 1) = fac x 0 (z i) ++ 0 :: (fac x (z i + 1) (z (i + 1)) ++
          0 :: (fac x (z (i + 1) + 1) (z (i + 2)) ++ 0 :: [])) := by
        rw [fac_split x (Nat.zero_le (z i)) (Nat.le_succ _) (by omega : z i + 1 ≤ z (i + 2) + 1),
          fac_split x (by omega : z i + 1 ≤ z (i + 1)) (Nat.le_succ _)
            (by omega : z (i + 1) + 1 ≤ z (i + 2) + 1),
          fac_split x (by omega : z (i + 1) + 1 ≤ z (i + 2)) (Nat.le_succ _) le_rfl,
          one _ (z2 _), one _ (z2 _), one _ (z2 _)]
        simp [fac]
      have h1 := h (z (i + 2) + 1)
      rw [e] at h1
      have := F_blocks (by rw [z1]; exact s3 _) (by rw [z1 (i + 1)]; exact s3 _) h1
      simpa [fac] using this
    exact (wellFounded_iff_isEmpty_descending_chain.1 hT).false
      ⟨fun i => z (i + 1) - (z i + 1), key⟩

/-- The system terminates, by the method of limits. -/
theorem wf (hT : WellFounded T) : WellFounded (Cp (F T)) :=
  wf_of_rare (fun _ => Set.toFinite _) (rare hT)

/-- The word that keeps the chain `ms`. -/
def W (ms : List ℕ) : List (Fin 3) := 2 :: 0 :: P ms ++ [2]

theorem dels (u v : List (Fin 3)) : Relation.ReflTransGen (Cp (F T)) u (u ++ v) := by
  induction v using List.reverseRecOn with
  | nil => simpa using Relation.ReflTransGen.refl
  | append_singleton v _ ih => rw [← List.append_assoc]; exact .tail ih (.del _ _)

theorem longer {ms : List ℕ} {m : ℕ} (h : Falls T (ms ++ [m])) :
    Relation.TransGen (Cp (F T)) (W (ms ++ [m])) (W ms) := by
  set t : List (Fin 3) := 2 :: 0 :: P ms ++ List.replicate m 1 with ht
  have h1 : Cp (F T) (t ++ [1]) (W ms) := by
    have := Cp.cp (F := F T) (2 :: 0 :: P ms) [] 2 1 m (by decide) (.inl rfl)
    simpa [W, ht, cp, ← List.replicate_succ'] using this
  have h2 : Cp (F T) (t ++ [0] ++ (t ++ [0])) (t ++ [1]) := by
    have := Cp.cp (F := F T) [] t 1 0 1 (by decide)
      (.inr ⟨rfl, ms ++ [m], [], [0], h, by simp [ht, P_append]⟩)
    simpa [cp] using this
  have h3 : t ++ [0] ++ (t ++ [0]) = W (ms ++ [m]) ++ (0 :: P ms ++ List.replicate m 1 ++ [0]) := by
    simp [W, ht, P_append]
  rw [h3] at h2
  exact Relation.TransGen.tail (Relation.TransGen.tail' (dels _ _) h2) h1

/-- **The ranks are at least those of `T`.** So the method of limits proves termination of systems
over three letters with ranks above every given countable ordinal. -/
theorem rank_le (hT : WellFounded T) (y : ℕ) :
    (hT.apply y).rank ≤ ((wf hT).apply (W [y])).rank := by
  haveI : IsWellFounded _ (Cp (F T)) := ⟨wf hT⟩
  have h3 : ∀ {a b}, Relation.TransGen (Cp (F T)) a b →
      IsWellFounded.rank (Cp (F T)) a < IsWellFounded.rank (Cp (F T)) b := by
    intro a b h
    induction h with
    | single h => exact IsWellFounded.rank_lt_of_rel h
    | tail _ h ih => exact ih.trans (IsWellFounded.rank_lt_of_rel h)
  have key : ∀ y ms, Falls T (ms ++ [y]) →
      (hT.apply y).rank ≤ IsWellFounded.rank (Cp (F T)) (W (ms ++ [y])) := by
    intro y
    induction y using hT.induction with
    | _ y ih =>
      intro ms h
      rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun m => Order.succ_le_of_lt ?_
      have h1 := h.snoc m.2
      exact (ih m.1 m.2 _ h1).trans_lt (h3 (longer h1))
  refine key y [] fun u _ b w e => ?_
  have := congrArg List.length e
  simp at this
  omega

end LogicUnity.FoothillLimitRanks

