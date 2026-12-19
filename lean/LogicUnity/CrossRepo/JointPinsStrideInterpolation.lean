import LogicUnity.CrossRepo.JointPinsEqualStride

/-!
# One widely spaced sample suffices for every forward map

A layout is interpolated inside the same arithmetic progression
of sampled indices for every row on a fixed finite domain.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

variable {ι : Type*} {I J : ι → ℕ} {k : ℕ} {v : ℕ → ℕ}

theorem Layout.spread (h : Layout I J k v) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∀ i, w (v i) = i * 2^k := by
  classical
  have p (y : ℕ) : ∃ j, v j ≤ y ∧ y < v (j+1) := by
    have b : ∃ j, y < v (j+1) := ⟨y,(Nat.lt_succ_self y).trans_le (h.mono.id_le _)⟩
    refine ⟨Nat.find b,?_,Nat.find_spec b⟩
    by_contra! u
    cases e : Nat.find b with
    | zero => rw [e,h.zero] at u; omega
    | succ i =>
      rw [e] at u
      have r := Nat.find_min' b (m:=i) u
      omega
  choose j m t using p
  have u (y : ℕ) : y - v (j y) < 2^k := by
    have := t y
    have := h.gap (j y)
    have := m y
    omega
  let w (y : ℕ) := j y * 2^k + (y - v (j y))
  refine ⟨w,?_,?_⟩
  · intro x y l
    have s : j x ≤ j y := Nat.le_of_lt_succ (h.mono.lt_iff_lt.mp
      (((m x).trans_lt l).trans (t y)))
    rcases s.eq_or_lt with e|e
    · unfold w
      rw [e]
      have := m x
      rw [e] at this
      omega
    have r := Nat.mul_le_mul_right (2^k) (show j x + 1 ≤ j y from e)
    rw [Nat.add_mul,Nat.one_mul] at r
    unfold w
    have := u x
    omega
  intro i
  have s : j (v i) = i := le_antisymm (h.mono.le_iff_le.mp (m _))
    (Nat.le_of_lt_succ (h.mono.lt_iff_lt.mp (t _)))
  simp [w,s]

theorem unit_stride {I J : Fin (k+1) → ℕ} (u : StrictMono I) (w : StrictMono J)
    (r : ∀ i, I i < J i) {m : ℕ} (b : J (Fin.last k) ≤ m) :
    ∃ v s : ℕ → ℕ, StrictMono v ∧ StrictMono s ∧
      (∀ i, s (v i) = i * 2^m) ∧ (∀ i, v (J i) = v (I i) + 2^m) := by
  obtain ⟨v,h⟩ := layout r (fun _ _ z => u.monotone (w.le_iff_le.mp z))
    (fun _ _ z => u (w.lt_iff_lt.mp z)) m
  obtain ⟨s,y,a⟩ := h.spread
  exact ⟨v,s,h.mono,y,a,fun i => h.hit i ((w.monotone (Fin.le_last _)).trans b)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Layout.spread
#print axioms LogicUnity.CrossRepo.JointPinsRoom.unit_stride
