import LogicUnity.CrossRepo.JointPinsQiCut

/-!
# Putting a finite increasing partial forward map at one common stride

Insert the positions in their ambient order. At the next target there
is exactly one prescribed new value. At any other position double the
old coordinates and take the next integer. Each old gap stays at most
the new stride. The bound depends only on the support size.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

variable {ι : Type*} {I J : ι → ℕ} {k : ℕ} {v : ℕ → ℕ}

structure Layout (I J : ι → ℕ) (k : ℕ) (v : ℕ → ℕ) : Prop where
  zero : v 0 = 0
  mono : StrictMono v
  gap : ∀ i, v (i+1) ≤ v i + 2^k
  hit : ∀ i, J i ≤ k → v (J i) = v (I i) + 2^k
  next : ∀ i, k < J i → v k < v (I i) + 2^k

theorem Layout.extend (u : Layout I J k v) (h : ∀ i, I i < J i)
    (o : ∀ i j, J i ≤ J j → I i ≤ I j) (s : ∀ i j, J i < J j → I i < I j) :
    ∃ w, Layout I J (k+1) w := by
  classical
  have ep : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨b,l,r,g,t⟩ : ∃ b : ℕ, 2*v k < b ∧ b ≤ 2*v k + 2*2^k ∧
      (∀ i, J i = k+1 → b = 2*v (I i) + 2*2^k) ∧
      (∀ i, k+1 < J i → b < 2*v (I i) + 2*2^k) := by
    by_cases e : ∃ i, J i = k+1
    · obtain ⟨i,y⟩ := e
      have a := u.next i (by omega)
      have d := u.mono.monotone (show I i ≤ k by have := h i; omega)
      refine ⟨2*v (I i) + 2*2^k,by omega,by omega,?_,?_⟩
      · intro j w
        rw [le_antisymm (o i j (by omega)) (o j i (by omega))]
      intro j w
      have z := u.mono (s i j (by omega))
      omega
    refine ⟨2*v k + 1,by omega,by omega,fun i z => (e ⟨i,z⟩).elim,?_⟩
    intro i w
    have z := u.next i (by omega)
    omega
  let w (j : ℕ) := if j ≤ k then 2*v j else b+(j-(k+1))
  have z (i) (d : i ≤ k) : w i = 2*v i := if_pos d
  have y : w (k+1) = b := by simp [w]
  have next (i) : w i < w (i+1) ∧ w (i+1) ≤ w i + 2^(k+1) := by
    rw [pow_succ]
    rcases lt_trichotomy i k with e|e|e
    · rw [z i e.le,z (i+1) e]
      have p : v i < v (i+1) := u.mono (Nat.lt_succ_self i)
      have m := u.gap i
      omega
    · subst i
      rw [y,z _ le_rfl]
      omega
    simp only [w,if_neg e.not_ge,if_neg (show ¬ i+1 ≤ k by omega)]
    omega
  have m := strictMono_nat_of_lt_succ fun i => (next i).1
  refine ⟨w,by rw [z _ (Nat.zero_le _),u.zero],m,fun i => (next i).2,?_,?_⟩
  · intro i q
    have a : I i ≤ k := by have := h i; omega
    rw [z _ a,pow_succ]
    rcases q.eq_or_lt with d|d
    · rw [d,y,g _ d]
      omega
    rw [z _ (Nat.le_of_lt_succ d),u.hit i (Nat.le_of_lt_succ d)]
    omega
  intro i q
  rcases lt_or_ge k (I i) with d|d
  · have p : w (k+1) ≤ w (I i) := m.monotone d
    rw [pow_succ]
    omega
  rw [y,z _ d,pow_succ]
  have := t i q
  omega

theorem layout (h : ∀ i, I i < J i)
    (o : ∀ i j, J i ≤ J j → I i ≤ I j) (s : ∀ i j, J i < J j → I i < I j)
    (k : ℕ) : ∃ v, Layout I J k v := by
  induction k with
  | zero =>
    refine ⟨id,rfl,strictMono_id,fun i => le_rfl,?_,?_⟩
    · intro i q
      have := h i
      omega
    intro i _
    exact Nat.zero_lt_succ _
  | succ k ih =>
    obtain ⟨v,u⟩ := ih
    exact u.extend h o s


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Layout.extend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.layout
