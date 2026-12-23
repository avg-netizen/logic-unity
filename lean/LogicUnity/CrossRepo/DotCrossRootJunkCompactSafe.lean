import LogicUnity.CrossRepo.DotCrossRootJunkCompactCore
namespace LogicUnity.CrossRepo.DotCrossRootJunkCompactCore
theorem safe_bound {w : W} (S : Safe w) : Bound w := by
  intro p M P
  obtain ⟨q,E,_⟩:=S p M P
  exact (List.getElem?_eq_some_iff.mp E).choose

theorem safe_copy (H B Z : W) (S : Safe (H++B)) (T : Safe (H++Z)) :
    Safe (H++Z++B.map (shift (H.length+3) Z.length)) := by
  intro p M P
  rcases List.mem_append.mp M with M|M
  · obtain ⟨q,E,Q⟩:=T p M P
    have L := (List.getElem?_eq_some_iff.mp E).choose
    exact ⟨q,by rw [List.getElem?_append_left L,E],Q⟩
  · obtain ⟨r,R,rfl⟩:=List.mem_map.mp M
    have R3 : 3≤r := by unfold shift at P;split at P <;> omega
    obtain ⟨q,E,Q⟩:=S r (by simp [R]) R3
    by_cases L : r<H.length+3
    · have E' : H[r-3]?=some q := by rwa [List.getElem?_append_left (by omega)] at E
      refine ⟨q,?_,Q⟩
      rw [shift,if_pos L,List.append_assoc,List.getElem?_append_left (by omega),E']
    · have L' : H.length≤r-3 := by omega
      have E' : B[r-3-H.length]?=some q := by rwa [List.getElem?_append_right L'] at E
      refine ⟨shift (H.length+3) Z.length q,?_,?_⟩
      · rw [shift,if_neg L,List.getElem?_append_right (by simp;omega),List.getElem?_map]
        rw [show r+Z.length-3-(H++Z).length=r-3-H.length by simp;omega,E',Option.map_some]
      · unfold shift;split <;> omega

theorem compact_snoc (w : W) (p : ℕ) (B : Bound w) (P : p≤w.length+3) :
    compact (w++[p])=compact w++(if p=1 then [] else [ren w p]) := by
  rw [compact_append _ _ B]
  by_cases E : p=1
  · simp [clean,E]
  · simp [clean,E,ren_append w [p] p P]

theorem safe_snoc_prefix (w : W) (p : ℕ) (S : Safe (w++[p])) (B : Bound w) :
    Safe w := by
  intro q Q H
  obtain ⟨r,E,ne⟩:=S q (by simp [Q]) H
  have L:=B q Q H
  exact ⟨r,by rwa [List.getElem?_append_left L] at E,ne⟩

theorem compact_length (w : W) : (compact w).length=lc w := by simp [compact,lc]

theorem safe_last_lt (w : W) (p : ℕ) (P : 3≤p) (B : p<w.length+3)
    (S : Safe (w++[p])) : ren w p<lc w+3 := by
  obtain ⟨q,E,Q⟩:=S p (by simp) P
  rw [List.getElem?_append_left (by omega)] at E
  have L := lc_take_strict w E Q (show p-3<w.length by omega)
  rw [List.take_of_length_le (Nat.le_refl _)] at L
  rw [ren,if_neg (by omega)]
  omega

#print axioms safe_copy
#print axioms compact_snoc
#print axioms safe_last_lt
end LogicUnity.CrossRepo.DotCrossRootJunkCompactCore

