import LogicUnity.CrossRepo.DotCrossRootJunkCompactSafe
namespace LogicUnity.CrossRepo.DotCrossRootJunkCompactCore
theorem safe_prefix {H B : W} (S : Safe (H++B)) (D : Bound H) : Safe H := by
  intro p M P
  obtain ⟨q,E,Q⟩:=S p (by simp [M]) P
  rw [List.getElem?_append_left (D p M P)] at E
  exact ⟨q,E,Q⟩

def blocks (a : ℕ) (B : W) : ℕ→W
  | 0 => []
  | k+1 => blocks a B k++B.map (shift a (B.length*k))

theorem blocks_len (a : ℕ) (B : W) (k : ℕ) : (blocks a B k).length=B.length*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks,ih,Nat.mul_succ]

theorem blocks_lc (a : ℕ) (A : 3≤a) (B : W) (k : ℕ) : lc (blocks a B k)=lc B*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks,lc_append,ih,lc_shift _ _ A,Nat.mul_succ]

theorem safe_blocks (H B : W) (S : Safe (H++B)) (D : Bound H) (k : ℕ) :
    Safe (H++blocks (H.length+3) B k) := by
  induction k with
  | zero => simpa [blocks] using safe_prefix S D
  | succ k ih =>
    have h:=safe_copy H B (blocks (H.length+3) B k) S ih
    rw [blocks_len] at h
    simpa only [blocks,List.append_assoc] using h

theorem compact_blocks (H B : W) (S : Safe (H++B)) (D : Bound H) (k : ℕ) :
    compact (H++blocks (H.length+3) B k)=
    compact H++blocks (lc H+3) ((clean B).map (ren (H++B))) k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    have h:=compact_copy H B (blocks (H.length+3) B k) S (safe_bound (safe_blocks H B S D k))
    rw [blocks_len,blocks_lc _ (by omega),ih] at h
    simp only [blocks,List.append_assoc,List.length_map] at h ⊢
    change _ = _ at h
    simp only [lc] at h ⊢
    exact h

#print axioms safe_blocks
#print axioms compact_blocks
end LogicUnity.CrossRepo.DotCrossRootJunkCompactCore

