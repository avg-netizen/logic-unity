import LogicUnity.CrossRepo.RealizeTapePointwiseRowCut

/-!
# A small positive predecessor forces a crossing

The earlier cut occupies a whole source interval and its
predecessor has to be at least 8. This estimate is uniform in
the chart length and the width of its producing row.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}
variable {D n : ℕ}

theorem EarlierCut.lower (h : EarlierCut xs p j D) (a : Admitted P xs)
    (z : read xs 0 = 0) (v : p < xs.length) : 8 ≤ read xs p ∧ 3 ≤ p := by
  obtain ⟨i,u,t,s,l,b,c,d,_,e,f,_⟩ := h
  have t' := zero_gap a z (l.trans b) c (d.trans_lt v)
  have q := read_weaken a d v
  have w := f.lower
  omega

theorem EarlierCut.room (h : EarlierCut xs p j D) (a : Admitted P xs)
    (z : read xs 0 = 0) (v : p < xs.length) :
    ∃ u t n, 1 < u ∧ u < t ∧ t ≤ p ∧ t-u < 2^(n+1) ∧ 2^(2^(n+1)) ≤ read xs u := by
  obtain ⟨i,u,t,s,l,b,c,d,_,e,f,_⟩ := h
  have w := factor (n:=t-u) a (l.trans b) (by omega)
  rw [Nat.add_sub_of_le c.le,z,Nat.sub_zero,Nat.sub_zero] at w
  obtain ⟨n,q,r⟩ := f.room ((Nat.mul_le_mul_left _ e).trans w)
  exact ⟨u,t,n,by omega,c,d,q,r.trans e⟩

theorem predecessor_trace (a : Admitted P xs) (l : 0 < j) (v : j ≤ P.length)
    (z : 0 < read xs (predecessor P j)) (d : read xs (predecessor P j) < D)
    (b : D ≤ read xs j) (h : ¬PosCross D (read xs (j+1))) :
    read xs 0 = 0 ∧ 2 ≤ (P[j-1]'(by omega)).2 ∧
    Window D (read xs (j+1)) ∧ EarlierCut xs (predecessor P j) j D := by
  have fit : j-1 < P.length := by omega
  have R : RowAt j P[j-1] := by simpa only [Nat.sub_add_cancel l] using a.valid.rows (j-1) fit
  exact cut_trace a R (List.getElem_mem fit) (by rw [a.length];omega)
    (by unfold predecessor;rw [List.getD_eq_getElem _ _ fit]) z d b h

theorem small_cross (a : Admitted P xs) (l : 0 < j) (v : j ≤ P.length)
    (z : 0 < read xs (predecessor P j)) (d : read xs (predecessor P j) < D)
    (b : D ≤ read xs j)
    (m : read xs (predecessor P j) < 8 ∨ (P[j-1]'(by omega)).2 = 1 ∨ 0 < read xs 0) :
    PosCross D (read xs (j+1)) := by
  by_contra e
  obtain ⟨h,w,_,r⟩ := predecessor_trace a l v z d b e
  have g := predecessor_lt a.valid l v
  have t := r.lower a h (by rw [a.length];omega)
  omega

theorem small_band (a : Admitted P xs) (l : 0 < j) (v : j ≤ P.length)
    (z : 0 < read xs (predecessor P j)) (d : read xs (predecessor P j) < 2^(p+n))
    (b : 2^(p+n) ≤ read xs j) (r : Returns (2^(p+n)) (2^p))
    (m : read xs (predecessor P j) < 8 ∨ (P[j-1]'(by omega)).2 = 1 ∨ 0 < read xs 0) :
    2^(p+n+n) ≤ read xs (j+1) := (small_cross a l v z d b m).band r

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.EarlierCut.lower
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.small_band
