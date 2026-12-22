import LogicUnity.CrossRepo.RealizeTapePointwiseOriginBounds

/-!
# The last three targets and their sources in a producing row

The only row without three targets is a triple. At stride one the
last source is the owner. At any larger stride it is at or below
the predecessor, even if the row skips addresses.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}

theorem read_weaken (a : Admitted P xs) (l : i ≤ j) (v : j < xs.length) :
    read xs i ≤ read xs j := by
  rcases l.eq_or_lt with rfl|d
  · exact le_rfl
  exact (read_lt a.sorted d v).le

theorem tail_pins (a : Admitted P xs) (R : RowAt j r) (m : r ∈ P) (v : j+1 < xs.length)
    (g : fromEnd r.1 3 = p) :
    Triple (read xs p) (read xs j) (read xs (j+1)) ∨
    ∃ i u t N w, i < u ∧ u < t ∧ t ≤ j ∧
      (r.2 = 1 ∧ t = j ∨ 2 ≤ r.2 ∧ t ≤ p) ∧
      sigN N w ≤ read xs i ∧ actN N w (read xs i) = read xs p ∧
      actN N w (read xs u) = read xs j ∧ actN N w (read xs t) = read xs (j+1) ∧
      read xs (j+1) < N := by
  let N := read xs (j+1)+1
  have top : read xs (j+1) < N := Nat.lt_succ_self _
  have cap : ∀ x ∈ r.1.map (read xs), x < N := by
    intro x h
    obtain ⟨k,q,rfl⟩ := List.mem_map.mp h
    exact (read_weaken a (R.entry_le q) v).trans_lt top
  obtain ⟨w,⟨d,c⟩,f⟩ := (witness_at cap r.2).mp (a.rows r m)
  have b := R.nontrivial
  have h := R.step_pos
  have k := R.step_fits
  have first : sigN N w = read xs r.1[0] := by
    change sigN N w = (r.1.map (read xs))[0]'d at c
    rwa [List.getElem_map] at c
  have pin (i) (l : i+r.2 < r.1.length) :
      actN N w (read xs r.1[i]) = read xs r.1[i+r.2] := by
    have q := f i (by simp [l])
    rw [List.getElem_map,List.getElem_map] at q
    exact q
  have z := R.own
  have y := R.next
  have inc := List.pairwise_iff_getElem.mp R.increasing
  have pj := fromEnd_strict R.increasing (by decide : (0:ℕ)<2) (by decide : (2:ℕ)<3) b
  rw [g,z] at pj
  unfold fromEnd at g z y
  rw [List.getD_eq_getElem _ _ (by omega)] at g z y
  rcases (show r.1.length = 3 ∨ 3 < r.1.length by omega) with e|e
  · left
    simp only [show r.1.length - 3 = 0 by omega] at g
    simp only [show r.1.length - 2 = 1 by omega] at z
    simp only [show r.1.length - 1 = 2 by omega] at y
    have q := pin 0 (by omega)
    have l := pin 1 (by omega)
    simp only [show 0+r.2 = 1 by omega,g,z] at q
    simp only [show 1+r.2 = 2 by omega,z,y] at l
    exact (triple_iff ((read_lt a.sorted pj (by omega)).trans
      ((read_lt a.sorted (Nat.lt_succ_self j) v).trans top))
      ((read_lt a.sorted (Nat.lt_succ_self j) v).trans top) top).mpr
      ⟨w,by rw [first,g],q,l⟩
  right
  have m' : r.2+3 ≤ r.1.length := by
    rcases R.step with o|o|o
    · omega
    · omega
    · rcases o.2.2 with o|o <;> omega
  let L := r.1.length-r.2-3
  have l : L+2+r.2 = r.1.length-1 := by unfold L;omega
  have q := pin L (by omega)
  have u := pin (L+1) (by omega)
  have t := pin (L+2) (by omega)
  simp only [show L+r.2 = r.1.length-3 by omega,g] at q
  simp only [show L+1+r.2 = r.1.length-2 by omega,z] at u
  simp only [l,y] at t
  have d₀ : r.1[L+2] = j ∧ r.2 = 1 ∨ r.1[L+2] ≤ p ∧ 2 ≤ r.2 := by
    rcases (show r.2 = 1 ∨ 2 ≤ r.2 by omega) with r₀|r₀
    · exact .inl ⟨by simp only [show L+2 = r.1.length-2 by omega,z],r₀⟩
    right
    refine ⟨?_,r₀⟩
    rcases (show L+2 ≤ r.1.length-3 by omega).eq_or_lt with a'|a'
    · simp only [a',g,le_refl]
    exact (inc _ _ _ (by omega) a').le.trans_eq g
  have T : r.1[L+2] ≤ j := by omega
  have D : r.1[L] < r.1[L+1] := inc _ _ _ _ (by omega)
  have E : r.1[L+1] < r.1[L+2] := inc _ _ _ _ (by omega)
  refine ⟨_,_,_,N,w,D,E,T,by omega,?_,q,u,t,top⟩
  rw [first]
  apply read_weaken a _ (by omega)
  rcases Nat.eq_zero_or_pos L with e'|e'
  · simp only [e',le_refl]
  exact (inc _ _ _ _ e').le

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.tail_pins
