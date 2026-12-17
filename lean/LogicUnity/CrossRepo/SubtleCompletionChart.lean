import LogicUnity.CrossRepo.SubtleCompletionSingle

/-! One level of completion on a homogeneous chart.

`chartAssign` attaches to a tuple `z` of length `2l+1`: its configurations (tag 0); for
each length `u`, a flag when no request of length `u` at `z` is unanswered (tag 1); and,
when one is, the configurations of the prefixes of a chosen unanswered request (tags 2
and 3).  On a chart homogeneous for this one assignment:

* `image_chart`: every request at a chart list of step `l ≥ 2` is answered, in the
  reflection system `SubtleReflection.system`, provided the chart has `l` more points
  above the list.  Proof: if the request at `s` is unanswered, the flag shows that `t`,
  the list shifted up by `l` chart places, also has one; by homogeneity the
  configurations of the chosen request at `t` are configurations of the chosen request
  at `s`, so the request at `t` answers the one at `s` (`image_of_incl`).

The answer points are the request chosen at `t`; they are not chart points.  So this
answers one level of completion only: a request at one of the new lists is not covered. -/

namespace LogicUnity.CrossRepo.SubtleCompletion

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- An unanswered request of length `u` at `z` (step `z.length / 2`). -/
def Bad (z : List Ω) (u : ℕ) : Prop :=
  ∃ us : List Ω, us.length = u ∧ Req z (z.length / 2) us ∧ ¬ ImageAt (system Ω) z (z.length / 2) us

open Classical in
noncomputable def badReq (z : List Ω) (u : ℕ) : List Ω :=
  if h : Bad z u then Classical.choose h else []

theorem badReq_spec {z : List Ω} {u : ℕ} (h : Bad z u) :
    (badReq z u).length = u ∧ Req z (z.length / 2) (badReq z u) ∧
      ¬ ImageAt (system Ω) z (z.length / 2) (badReq z u) := by
  unfold badReq
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The merged assignment. -/
def chartAssign (z : List Ω) : Set (List Ω × ℕ) :=
  {q | ∃ n, q.2 = Nat.pair 0 n ∧ (q.1, n) ∈ types z} ∪
  {q | ∃ u, q.1 = [] ∧ q.2 = Nat.pair 1 u ∧ ¬ Bad z u} ∪
  {q | ∃ u k n, q.2 = Nat.pair (Nat.pair 2 (Nat.pair u k)) n ∧ Bad z u ∧
      (q.1, n) ∈ types (low z (badReq z u) (z.length / 2) k)} ∪
  {q | ∃ u n, q.2 = Nat.pair (Nat.pair 3 u) n ∧ Bad z u ∧
      (q.1, n) ∈ types (lowFull z (badReq z u) (z.length / 2))}

theorem tag_ne (a x b y : ℕ) (h : Nat.pair a x = Nat.pair b y) (ab : a ≠ b) : False :=
  ab (Nat.pair_eq_pair.mp h).1

theorem big2 {a x : ℕ} (h : a = Nat.pair 2 x) : 2 ≤ a := h ▸ Nat.left_le_pair 2 x
theorem big3 {a x : ℕ} (h : a = Nat.pair 3 x) : 3 ≤ a := h ▸ Nat.left_le_pair 3 x

theorem mem0 {z : List Ω} {p : List Ω} {n : ℕ} :
    (p, Nat.pair 0 n) ∈ chartAssign z ↔ (p, n) ∈ types z := by
  constructor
  · rintro (((⟨n', e, h⟩ | ⟨u, _, e, _⟩) | ⟨u, k, n', e, _, _⟩) | ⟨u, n', e, _, _⟩)
    · obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.mp e; exact h
    · exact (tag_ne _ _ _ _ e (by omega)).elim
    · have := big2 (Nat.pair_eq_pair.mp e).1; omega
    · have := big3 (Nat.pair_eq_pair.mp e).1; omega
  · intro h; exact Or.inl (Or.inl (Or.inl ⟨n, rfl, h⟩))

theorem mem1 {z : List Ω} {u : ℕ} :
    (([] : List Ω), Nat.pair 1 u) ∈ chartAssign z ↔ ¬ Bad z u := by
  constructor
  · rintro (((⟨n', e, _⟩ | ⟨u', _, e, h⟩) | ⟨u', k, n', e, _, _⟩) | ⟨u', n', e, _, _⟩)
    · exact (tag_ne _ _ _ _ e (by omega)).elim
    · obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.mp e; exact h
    · have := big2 (Nat.pair_eq_pair.mp e).1; omega
    · have := big3 (Nat.pair_eq_pair.mp e).1; omega
  · intro h; exact Or.inl (Or.inl (Or.inr ⟨u, rfl, rfl, h⟩))

theorem mem2 {z : List Ω} {p : List Ω} {u k n : ℕ} (b : Bad z u) :
    (p, Nat.pair (Nat.pair 2 (Nat.pair u k)) n) ∈ chartAssign z ↔
      (p, n) ∈ types (low z (badReq z u) (z.length / 2) k) := by
  constructor
  · rintro (((⟨n', e, _⟩ | ⟨u', _, e, _⟩) | ⟨u', k', n', e, _, h⟩) | ⟨u', n', e, _, _⟩)
    · have := big2 (Nat.pair_eq_pair.mp e).1.symm; omega
    · have := big2 (Nat.pair_eq_pair.mp e).1.symm; omega
    · obtain ⟨e1, rfl⟩ := Nat.pair_eq_pair.mp e
      obtain ⟨-, e2⟩ := Nat.pair_eq_pair.mp e1
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e2
      exact h
    · have := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).1).1
      omega
  · intro h; exact Or.inl (Or.inr ⟨u, k, n, rfl, b, h⟩)

theorem mem3 {z : List Ω} {p : List Ω} {u n : ℕ} (b : Bad z u) :
    (p, Nat.pair (Nat.pair 3 u) n) ∈ chartAssign z ↔
      (p, n) ∈ types (lowFull z (badReq z u) (z.length / 2)) := by
  constructor
  · rintro (((⟨n', e, _⟩ | ⟨u', _, e, _⟩) | ⟨u', k', n', e, _, _⟩) | ⟨u', n', e, _, h⟩)
    · have := big3 (Nat.pair_eq_pair.mp e).1.symm; omega
    · have := big3 (Nat.pair_eq_pair.mp e).1.symm; omega
    · have := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).1).1
      omega
    · obtain ⟨e1, rfl⟩ := Nat.pair_eq_pair.mp e
      obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.mp e1
      exact h
  · intro h; exact Or.inr ⟨u, n, rfl, b, h⟩

/-- The chart is homogeneous for the configurations alone. -/
theorem homog_types {N : ℕ} {X : ℕ → Ω} (H : HomogFor chartAssign N X) : HomogFor types N X :=
  ⟨H.1, fun I J hI hJ IJ bd i₀ h p n low m => mem0.mp (H.2 I J hI hJ IJ bd i₀ h p _ low (mem0.mpr m))⟩

/-- **One level of completion on a homogeneous chart.**  Every request at a chart list of
step `l ≥ 2` with `l` further chart points above it is answered. -/
theorem image_chart {N : ℕ} {X : ℕ → Ω} (H : HomogFor chartAssign N X) {I M : List ℕ} {l : ℕ}
    (l2 : 2 ≤ l) (lenI : I.length = 2 * l + 1) (lenM : M.length = l)
    (inc : (I ++ M).Pairwise (· < ·)) (bd : ∀ i ∈ I ++ M, i ≤ N) {us : List Ω}
    (r : Req (I.map X) l us) : ImageAt (system Ω) (I.map X) l us := by
  classical
  set s := I.map X with hs
  set J := I.drop l ++ M with hJ
  set t := J.map X with ht
  have ls : s.length = 2 * l + 1 := by simp [s, lenI]
  have lt : t.length = 2 * l + 1 := by simp [t, J, lenI, lenM]; omega
  have hs2 : s.length / 2 = l := by omega
  have ht2 : t.length / 2 = l := by omega
  have incI : I.Pairwise (· < ·) := inc.sublist (List.sublist_append_left I M)
  have incJ : J.Pairwise (· < ·) :=
    inc.sublist ((List.drop_sublist l I).append (List.Sublist.refl M))
  have bdJ : ∀ j ∈ J, j ≤ N := fun j hj =>
    bd j ((((List.drop_sublist l I).append (List.Sublist.refl M))).subset hj)
  have lJ : J.length = 2 * l + 1 := by simp [J, lenI, lenM]; omega
  have Iat (i : ℕ) (hi : i < 2 * l + 1) : (I ++ M)[i]'(by simp; omega) = I[i]'(by omega) :=
    List.getElem_append_left _
  have mono (i j : ℕ) (ij : i < j) (hj : j < 3 * l + 1) :
      (I ++ M)[i]'(by simp; omega) < (I ++ M)[j]'(by simp; omega) :=
    List.pairwise_iff_getElem.mp inc _ _ _ _ ij
  have IJ : List.Forall₂ (· ≤ ·) I J := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by omega, fun m h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    have eJ : J[m] = (I ++ M)[m + l]'(by simp; omega) := by
      simp only [J]
      by_cases hm : m ≤ l
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
          List.getElem_drop]
        congr 1; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by omega)]
        congr 1; simp; omega
    rw [eJ, ← Iat m (by omega)]
    exact (mono m (m + l) (by omega) (by omega)).le
  have hd : I.head? = some (I[0]'(by omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have s0 : s[0]'(by omega) = X (I[0]'(by omega)) := by simp [s]
  have key : ∀ p n, (∀ x ∈ p, x < s[0]'(by omega)) → (p, n) ∈ chartAssign t →
      (p, n) ∈ chartAssign s := fun p n lo m =>
    H.2 I J incI incJ IJ bdJ _ hd p n (s0 ▸ lo) m
  by_contra hn
  have bs : Bad s us.length := ⟨us, rfl, hs2 ▸ r, hs2 ▸ hn⟩
  have bt : Bad t us.length := by
    by_contra h
    exact (mem1.mp (key [] _ (by simp) (mem1.mpr h))) bs
  obtain ⟨lus, rus, nus⟩ := badReq_spec bs
  obtain ⟨lys, rys, -⟩ := badReq_spec bt
  rw [hs2] at rus nus
  rw [ht2] at rys
  apply nus
  have st : t.take (l + 1) = s.drop l := by
    have l1 : ((I.drop l).map X).length = l + 1 := by simp [lenI]; omega
    rw [ht, hJ, List.map_append, List.take_left' l1, hs, List.map_drop]
  have incS : s.Pairwise (· < ·) := by
    rw [hs, List.pairwise_map]
    exact incI.imp_of_mem (fun {a b} _ hb ab => H.1 a b ab (bd b (List.mem_append_left _ hb)))
  refine image_of_incl l2 ls incS st rus rys (by rw [lus, lys]) ?_ ?_ ?_
  · intro k hk p n lo m
    have := key p _ lo ((mem2 bt).mpr (by rw [ht2]; exact m))
    have := (mem2 bs).mp this
    rwa [hs2] at this
  · intro p n lo m
    have := key p _ lo ((mem3 bt).mpr (by rw [ht2]; exact m))
    have := (mem3 bs).mp this
    rwa [hs2] at this
  · intro hl c c3 c4
    subst hl
    have HT := homog_types H
    have e2 : s[2]'(by omega) = X (I[2]'(by omega)) := by simp [s]
    have e3 : s[3]'(by omega) = X (I[3]'(by omega)) := by simp [s]
    have e4 : s[4]'(by omega) = X (I[4]'(by omega)) := by simp [s]
    have m23 := mono 2 3 (by omega) (by omega)
    have m34 := mono 3 4 (by omega) (by omega)
    rw [Iat 2 (by omega), Iat 3 (by omega)] at m23
    rw [Iat 3 (by omega), Iat 4 (by omega)] at m34
    have incl : Incl (s[2]'(by omega)) [s[3]'(by omega), s[4]'(by omega)]
        [s[2]'(by omega), s[3]'(by omega)] := by
      intro p n lo m
      have := HT.2 [I[2]'(by omega), I[3]'(by omega)] [I[3]'(by omega), I[4]'(by omega)]
        (by simp [m23]) (by simp [m34])
        (by simp [m23.le, m34.le])
        (by
          intro j hj
          simp at hj
          rcases hj with rfl | rfl
          · exact bd _ (List.mem_append_left _ (List.getElem_mem _))
          · exact bd _ (List.mem_append_left _ (List.getElem_mem _)))
        _ rfl p n (by rw [← e2]; exact lo) (by simpa [e3, e4] using m)
      simpa [e2, e3] using this
    have R := refl_of_incl (zs := [s[2]'(by omega), s[3]'(by omega), s[4]'(by omega)]) (l := 1)
      (by omega) (by simp) (c := c) (d := s[4]'(by omega)) rfl c4 c3 incl
    simpa using R

end LogicUnity.CrossRepo.SubtleCompletion

#print axioms LogicUnity.CrossRepo.SubtleCompletion.image_chart
#print axioms LogicUnity.CrossRepo.SubtleCompletion.homog_types
