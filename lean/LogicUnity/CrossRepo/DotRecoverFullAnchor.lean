import LogicUnity.CrossRepo.DotRecoverFullRefine
namespace LogicUnity.CrossRepo.DotRecoverFullAnchor
open Function DotRecoverFullWindowTypes DotRecoverFullRefine
variable {n : ℕ}

/-- Window k is split at the primary anchor. Its lower half has
number 2k and its upper half 2k+1; the other windows use even IDs. -/
def field (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (j : Fin n) : ℕ :=
  if w (p.succAbove j)=w p ∧ p<p.succAbove j then 2*w p+1
  else 2*w (p.succAbove j)

theorem field_eq {w : Fin (n+1)→ℕ} {p : Fin (n+1)} {i j : Fin n}
    (E : field w p i=field w p j) :
    w (p.succAbove i)=w (p.succAbove j) ∧
    (w (p.succAbove i)=w p → (p<p.succAbove i ↔ p<p.succAbove j)) := by
  unfold field at E
  split at E <;> split at E
  · rename_i A B
    exact ⟨A.1.trans B.1.symm,fun _=>iff_of_true A.2 B.2⟩
  · omega
  · omega
  · rename_i A B
    have W : w (p.succAbove i)=w (p.succAbove j) := by omega
    exact ⟨W,fun H=>iff_of_false (fun L=>A ⟨H,L⟩) (fun L=>B ⟨W.symm.trans H,L⟩)⟩

noncomputable def coordinate (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (j : Fin n) (x : ℚ) : ℚ :=
  if w (p.succAbove j) ≠ w p then x
  else if p.succAbove j < p then (below r x).val
  else (above r x).val

theorem coordinate_mono (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ) (j : Fin n) :
    StrictMono (coordinate w p r j) := by
  intro x y H
  unfold coordinate
  split
  · exact H
  · split
    · exact (below r).strictMono H
    · exact (above r).strictMono H

theorem coordinate_lower {w : Fin (n+1)→ℕ} {p : Fin (n+1)} (r : ℚ) (j : Fin n)
    (W : w (p.succAbove j)=w p) (L : p.succAbove j<p) (x : ℚ) :
    coordinate w p r j x<r := by
  simp only [coordinate,if_neg (not_not.mpr W),if_pos L]
  exact (below r x).2

theorem coordinate_upper {w : Fin (n+1)→ℕ} {p : Fin (n+1)} (r : ℚ) (j : Fin n)
    (W : w (p.succAbove j)=w p) (L : p<p.succAbove j) (x : ℚ) :
    r<coordinate w p r j x := by
  simp only [coordinate,if_neg (not_not.mpr W),if_neg (not_lt.mpr L.le)]
  exact (above r x).2

theorem coordinate_same {w : Fin (n+1)→ℕ} {p : Fin (n+1)} {i j : Fin n}
    (E : field w p i=field w p j) (r : ℚ) : coordinate w p r i=coordinate w p r j := by
  obtain ⟨W,S⟩:=field_eq E
  unfold coordinate
  rw [W]
  by_cases K : w (p.succAbove j)=w p
  · simp only [K]
    have N (a : Fin n) : p.succAbove a<p ↔ ¬p<p.succAbove a := by
      constructor
      · exact fun L=>L.not_gt
      · intro L;exact lt_of_le_of_ne (le_of_not_gt L) (Fin.succAbove_ne _ _)
    have T : p.succAbove i<p ↔ p.succAbove j<p :=
      (N i).trans ((not_congr (S (W.trans K))).trans (N j).symm)
    by_cases L : p.succAbove i<p
    · simp [L,T.mp L]
    · have R : ¬p.succAbove j<p := fun R=>L (T.mpr R)
      simp [L,R]
  · simp [K]

noncomputable def insert (p : Fin (n+1)) (r : ℚ) (b : Fin n→ℚ) : Fin (n+1)→ℚ :=
  fun j=>if E : j=p then r else b (Classical.choose (Fin.exists_succAbove_eq E))

theorem insert_self (p : Fin (n+1)) (r : ℚ) (b : Fin n→ℚ) : insert p r b p=r := by
  simp [insert]

theorem insert_other (p : Fin (n+1)) (r : ℚ) (b : Fin n→ℚ) (j : Fin n) :
    insert p r b (p.succAbove j)=b j := by
  unfold insert
  rw [dif_neg (Fin.succAbove_ne p j)]
  congr 1
  apply Fin.succAbove_right_injective (p:=p)
  exact Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne p j))

noncomputable def expand (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (b : Fin n→ℚ) : Fin (n+1)→ℚ :=
  insert p r (fun j=>coordinate w p r j (b j))

theorem expand_self (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ) (b : Fin n→ℚ) :
    expand w p r b p=r := insert_self .. 

theorem expand_other (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ) (b : Fin n→ℚ) (j : Fin n) :
    expand w p r b (p.succAbove j)=coordinate w p r j (b j) := insert_other ..

theorem expand_valid {w : Fin (n+1)→ℕ} {p : Fin (n+1)} {b : Fin n→ℚ}
    (B : Valid (field w p) b) (r : ℚ) : Valid w (expand w p r b) := by
  intro i j L W
  rcases eq_or_ne i p with rfl|I
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt L)
    rw [expand_self,expand_other]
    exact coordinate_upper r k W.symm L _
  · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq I
    rcases eq_or_ne j p with rfl|J
    · rw [expand_self,expand_other]
      exact coordinate_lower r a W L _
    · obtain ⟨b',rfl⟩ := Fin.exists_succAbove_eq J
      rw [expand_other,expand_other]
      have AB := Fin.succAbove_lt_succAbove_iff.mp L
      by_cases E : field w p a=field w p b'
      · rw [coordinate_same E r]
        exact coordinate_mono _ _ _ _ (B a b' AB E)
      · have K : w (p.succAbove a)=w p := by
          by_contra N
          apply E
          simp [field,N,show w (p.succAbove b')≠w p from W▸N,W]
        have AL : p.succAbove a<p := by
          by_contra! N
          have Q : p<p.succAbove a := lt_of_le_of_ne N (Fin.succAbove_ne p a).symm
          apply E
          simp [field,K,W.symm.trans K,Q,Q.trans L]
        have BR : p<p.succAbove b' := by
          by_contra! N
          apply E
          simp [field,K,W.symm.trans K,AL.not_gt,N.not_gt]
        exact (coordinate_lower r a K AL _).trans (coordinate_upper r b' (W.symm.trans K) BR _)

#print axioms field_eq
#print axioms coordinate_same
#print axioms expand_valid
end LogicUnity.CrossRepo.DotRecoverFullAnchor
