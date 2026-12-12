import LogicUnity.CrossRepo.WindowDescent

/-! A coherent family of finite chain embeddings admits ranks at
every valid slot exactly when it admits simultaneous ordinal labels. -/
namespace LogicUnity.CrossRepo.Window.Machine
open Ordinal
private abbrev O := Ordinal.{0}

structure Coherent (D : Machine) (size : ℕ → ℕ) : Prop where
  valid : ∀ n i m, i < size n → D.lift n i m < size (n+m)
  mono : ∀ n i j m, j < size n → i < j → D.lift n i m < D.lift n j m
  self : ∀ n i, i < size n → D.lift n i 0 = i
  comp : ∀ n i m k, i < size n → D.lift (n+m) (D.lift n i m) k = D.lift n i (m+k)

def Ranked (D : Machine) (size : ℕ → ℕ) : Prop :=
  ∀ n i, i < size n → ∃ a, D.Rank (.cut n i) a

structure Labels (D : Machine) (size : ℕ → ℕ) (v : ℕ → ℕ → O) : Prop where
  mono : ∀ n i j, j < size n → i < j → v n i < v n j
  agree : ∀ n i m, i < size n → v (n+m) (D.lift n i m) = v n i

variable {D : Machine} {size : ℕ → ℕ} {v : ℕ → ℕ → O}

/-- An ordinal realization need not have interval range for sufficiency. -/
theorem Labels.ranked (L : D.Labels size v) (C : D.Coherent size) : D.Ranked size := by
  suffices all : ∀ a : O, ∀ n i, i < size n → v n i = a → Acc D.Jump (n,i) from
    fun n i h => rank_of_acc (all _ n i h rfl)
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro n i h e
    refine .intro _ ?_
    intro y p
    cases p with
    | @move _ _ j m eq =>
      have big := C.valid n i (m+1) h
      have lt : j < D.lift n i (m+1) := eq.symm ▸ Nat.lt_succ_self _
      exact ih _ ((L.mono _ _ _ big lt).trans_eq ((L.agree _ _ _ h).trans e))
        _ _ (lt.trans big) rfl

/-- The ranks themselves give simultaneous labels, even if new points
are inserted arbitrarily far below an old slot. -/
theorem rank_labels (C : D.Coherent size)
    (r : ∀ n i, i < size n → D.Rank (.cut n i) (v n i)) : D.Labels size v := by
  have smaller (n i m j : ℕ) (hi : i < size n) (eq : D.lift n i (m+1) = j+1) :
      v (n+(m+1)) j < v n i := by
    have valid := C.valid n i (m+1) hi
    rw [eq] at valid
    obtain ⟨b,lt,h⟩ := jump_rank (.move m eq) (r n i hi)
    exact (rank_unique (r _ _ (Nat.lt_of_succ_lt valid)) h).trans_lt lt
  have least (n i : ℕ) (hi : i < size n) (b : O)
      (hl : ∀ m j, D.lift n i (m+1) = j+1 → v (n+(m+1)) j < b) : v n i ≤ b := by
    apply le_of_jumps (r n i hi)
    intro w j e c h
    cases e with
    | move m eq =>
      have valid := C.valid n i (m+1) hi
      rw [eq] at valid
      exact (rank_unique h (r _ _ (Nat.lt_of_succ_lt valid))).trans_lt (hl _ _ eq)
  -- Compare a slot to every slot above its image. A branch in the
  -- old window and one in the new window meet at width n+p+1+m.
  have forward : ∀ a : O, ∀ n i, i < size n → v n i = a →
      ∀ m j, j < size (n+m) → D.lift n i m ≤ j → a ≤ v (n+m) j := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rintro n i hi rfl m j hj le
      apply least n i hi
      intro p l hl
      have lsmall : l < D.lift n i (p+1) := hl.symm ▸ Nat.lt_succ_self _
      have vl := C.valid n i (p+1) hi
      have cross : D.lift (n+(p+1)) l m < D.lift (n+m) j (p+1) := by
        have h := C.mono _ _ _ m vl lsmall
        rw [C.comp _ _ _ _ hi,Nat.add_comm (p+1),← C.comp n i m (p+1) hi] at h
        rcases le.eq_or_lt with e | lt
        · rwa [e] at h
        exact h.trans (C.mono _ _ _ _ hj lt)
      cases eq : D.lift (n+m) j (p+1) with
      | zero => rw [eq] at cross; omega
      | succ k =>
        have vk := C.valid (n+m) j (p+1) hj
        rw [eq] at vk cross
        have e : n+(p+1)+m = n+m+(p+1) := by omega
        have vk' : k < size (n+(p+1)+m) := by rw [e]; exact Nat.lt_of_succ_lt vk
        have low := ih _ (smaller n i p l hi hl) _ _ (lsmall.trans vl) rfl
          m k vk' (Nat.le_of_lt_succ cross)
        rw [e] at low
        exact low.trans_lt (smaller _ _ _ _ hj eq)
  refine ⟨?_,?_⟩
  · intro n i j hj ij
    have lt := C.mono n i j 1 hj ij
    cases eq : D.lift n j 1 with
    | zero => rw [eq] at lt; omega
    | succ k =>
      rw [eq] at lt
      have valid := C.valid n j 1 hj
      rw [eq] at valid
      exact (forward _ _ _ (ij.trans hj) rfl 1 k (Nat.lt_of_succ_lt valid)
        (Nat.le_of_lt_succ lt)).trans_lt (smaller n j 0 k hj eq)
  · intro n i m hi
    have hm := C.valid n i m hi
    refine le_antisymm (least _ _ hm _ ?_) (forward _ _ _ hi rfl m _ hm le_rfl)
    intro p j eq
    rw [C.comp _ _ _ _ hi,←Nat.add_assoc] at eq
    rw [Nat.add_assoc n m (p+1),←Nat.add_assoc m p 1]
    exact smaller n i (m+p) j hi eq

theorem ranked_iff_labels (C : D.Coherent size) :
    D.Ranked size ↔ ∃ v, D.Labels size v := by
  refine ⟨fun h => ?_,fun ⟨_,l⟩ => l.ranked C⟩
  classical
  let v (n i : ℕ) := if g : i < size n then (h n i g).choose else (0:O)
  refine ⟨v,rank_labels C ?_⟩
  intro n i hi
  unfold v
  rw [dif_pos hi]
  exact (h n i hi).choose_spec

end LogicUnity.CrossRepo.Window.Machine
