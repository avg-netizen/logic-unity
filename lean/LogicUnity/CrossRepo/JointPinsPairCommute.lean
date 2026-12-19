import LogicUnity.CrossRepo.JointPinsPairSquare

/-!
# The naturality square for a translated application

Reindex before and after R by maps which agree on the first two
affected blocks. The exceptional positions are detected by their
levels, so the recursive clauses remain compatible.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


variable {q r : ℕ → ℕ} {N : ℕ}

structure Align (n N : ℕ) (q r : ℕ → ℕ) : Prop where
  left : StrictMono q
  right : StrictMono r
  at0 : q n = N
  at1 : q (n+1) = N+1
  same : ∀ i < n+2, r i = q i
  out : ∀ i, r (dest n i) = dest N (q i)

namespace Align
variable (w : Align n N q r)
include w

theorem image : r n = N := (w.same n (by omega)).trans w.at0

theorem agree (l : i < P (n+2)) : lift r i = lift q i :=
  (lift_agree w.right w.left _).mpr fun j v =>
    w.same j ((below_top i j v).trans_lt (lt_base.mp l))

theorem below_iff (i : ℕ) : lift q i < P (N+2) ↔ i < P (n+2) := by
  rw [lt_base,lift_level w.left,lt_base]
  exact (Nat.lt_succ_iff.trans (by rw [←w.at1,w.left.le_iff_le];exact Nat.lt_succ_iff.symm))

theorem special (a b : ℕ) :
    Special N (lift q a) (lift q b) ↔ Special n a b := by
  have e : P N = lift q (P n) := by rw [lift_base,w.at0]
  rw [Special,Special,e,(lift_strict w.left).injective.eq_iff,w.below_iff]

theorem dest2 : r (n+2) = N+2 := by
  have d := w.out n
  simpa [dest,w.at0] using d

theorem cross (i : ℕ) : R N (lift q i) = lift r (R n i) := by
  induction i using PairSlots.induction with
  | base m =>
    have b : q m = N+1 ↔ m = n+1 := by rw [←w.at1,w.left.injective.eq_iff]
    rw [lift_base,base,base]
    by_cases h : m = n+1
    · rw [if_pos (b.mpr h),if_pos h,D,D,lift_tag r (pair_bases (Nat.lt_succ_self n))
        (inc (Nat.lt_succ_self (n+1))),w.dest2,lift_base,lift_base,w.image,
        w.same (n+1) (by omega),w.at1]
    rw [if_neg (mt b.mp h),if_neg h,lift_base,w.out]
  | node m a b h l x y =>
    have g : q m = N+1 ↔ m = n+1 := by rw [←w.at1,w.left.injective.eq_iff]
    by_cases e : m = n+1
    · have z := (tag_level m a b).trans e
      have t : level (lift q (tag m a b)) = N+1 := by rw [lift_level w.left,z,w.at1]
      rw [PairSlots.right z,PairSlots.right t,lift_tag r (right_pair z).1 (right_pair z).2,
        w.dest2,lift_base,w.image,w.agree (right_pair z).2]
    rw [lift_tag q h l,node N (lift_pair w.left h) (lift_lt w.left l),if_neg (mt g.mp e),
      node n h l,if_neg e]
    by_cases d : Special n a b
    · rw [if_pos d,if_pos ((w.special _ _).mpr d),
        lift_tag r h (l.trans_le (inc.monotone (dest_ge n m))),w.out,
        w.agree d.2,w.agree (h.lt.trans d.2)]
    rw [if_neg d,if_neg (mt (w.special a b).mp d),
      lift_tag r (shift_pair n h d) (high _ e l),w.out,x,y]

end Align

theorem translated (h : i ≤ n) (x : ℕ) : R (n+1) (J i x) = J i (R n x) := by
  have t : Align n (n+1) (skipAt i) (skipAt i) := by
    refine ⟨skipAt_mono _,skipAt_mono _,?_,?_,fun _ _ => rfl,?_⟩
    · exact if_neg h.not_gt
    · exact if_neg (by omega : ¬n+1 < i)
    intro m
    unfold skipAt dest
    split_ifs <;> omega
  exact t.cross x

theorem later (h : n+2 ≤ i) (x : ℕ) : R n (J i x) = J (i+1) (R n x) := by
  have t : Align n n (skipAt i) (skipAt (i+1)) := by
    refine ⟨skipAt_mono _,skipAt_mono _,?_,?_,?_,?_⟩
    · exact if_pos (by omega : n < i)
    · exact if_pos (by omega : n+1 < i)
    · intro m l; unfold skipAt; split_ifs <;> omega
    intro m
    unfold skipAt dest
    split_ifs <;> omega
  exact t.cross x


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Align.cross
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.translated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.later
