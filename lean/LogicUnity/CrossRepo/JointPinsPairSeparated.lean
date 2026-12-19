import LogicUnity.CrossRepo.JointPinsPairLink

/-!
# The application square for every two separated translates

The equation with left factor Rᵢ and right factor Rₙ is forced for
n at least i+2. It is compatible with the paired block construction.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


variable {k : ℕ}

theorem far_dest (e : n ≤ m) :
    dest (n+1) (m+1) = dest n m + 1 := by unfold dest;split_ifs <;> omega

theorem near_eq (w : i+2 ≤ n) (l : k < P n) : R (n+1) (R i k) = R i (R n k) := by
  have a := strict i l
  rw [late w] at a
  rw [early a,early l]

theorem middle_eq (w : i+2 ≤ n) (l : level k = n+1) :
    R (n+1) (R i k) = R i (R n k) := by
  have t : level (R i k) = n+1+1 :=
    (late_level (by omega : i+2 ≤ level k)).trans (by rw [l])
  have y : ¬Special i (P n) k := fun a => (inc (by omega : i < n)).ne' a.1
  rw [right t,right l,late_tag (by omega : i+2 ≤ n+2) (right_pair l).1 (right_pair l).2]
  simp only [link,if_neg y,late w,Nat.add_assoc]

theorem separated (w : i+2 ≤ n) (k : ℕ) : R (n+1) (R i k) = R i (R n k) := by
  induction k using PairSlots.induction with
  | base m =>
    rcases lt_or_ge m n with g|g
    · exact near_eq w (inc g)
    by_cases v : m = n+1
    · exact middle_eq w ((level_base m).trans v)
    rw [late (w.trans g),base,if_neg (by omega : m+1 ≠ n+1+1),base,if_neg v,
      late ((w.trans g).trans (dest_ge n m)),far_dest g]
  | node m a b h l x y =>
    rcases lt_or_ge m n with g|g
    · exact near_eq w ((before h l _).mpr g)
    by_cases v : m = n+1
    · exact middle_eq w ((tag_level m a b).trans v)
    have lt : link i a b b < P (m+1) := by
      rw [←late_dest (w.trans g)]
      exact link_lt _ (by omega) _ l
    rw [late_tag (w.trans g) h l,link_tag _ (by omega : m+1 ≠ n+1+1) (link_pair i h) lt,
      link_tag n v h l,late_tag ((w.trans g).trans (dest_ge n m))
        (link_pair n h) (link_lt _ v a l),far_dest g,
      commute_link w a b h.lt.le x,commute_link w a b le_rfl y]

theorem translates (n : ℕ) :
    Five.System (fun i => P (n+i)) (J n) (J (n+1)) (R n) (J (n+2)) (R (n+1)) :=
  ⟨plan n,J_strict _,strict _,fun _ => J_fix,fun _ => early,
    JJ (Nat.le_succ _),JJ le_rfl,translated le_rfl,square (n+1)⟩


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.middle_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.separated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.translates
