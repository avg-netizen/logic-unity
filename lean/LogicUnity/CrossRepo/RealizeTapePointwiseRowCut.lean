import LogicUnity.CrossRepo.RealizeTapePointwiseCutAction
import LogicUnity.CrossRepo.RealizeTapePointwiseTailPins

/-!
# Tracing the lack of a positive crossing through a chart row

Take a cut above the predecessor and at or below the owner.
Unless a positive crossing is available by the next entry, the
producing row has stride at least two. It sees an earlier cut
between positive sources, at a power of four, with a strictly
smaller interval ending no higher than the predecessor.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}
variable {D : ℕ}

/-- Record the three sources, the first input crossing the cut
under the row word and the bounds inherited at both ends. -/
def EarlierCut (xs : List ℕ) (p j D : ℕ) : Prop :=
  ∃ i u t s, 0 < i ∧ i < u ∧ u < t ∧ t ≤ p ∧
    read xs i < s ∧ s ≤ read xs u ∧ Window s (read xs t) ∧
    PosCross s (read xs j) ∧ (D = read xs j → s = read xs u) ∧
    ∃ N w, 0 < sigN N w ∧ sigN N w ≤ read xs i ∧
      actN N w (read xs i) = read xs p ∧ actN N w (read xs u) = read xs j ∧
      actN N w (read xs t) = read xs (j+1) ∧ read xs (j+1) < N

theorem cut_trace (a : Admitted P xs) (R : RowAt j r) (m : r ∈ P)
    (v : j+1 < xs.length) (g : fromEnd r.1 3 = p)
    (z : 0 < read xs p) (l : read xs p < D) (b : D ≤ read xs j)
    (h : ¬PosCross D (read xs (j+1))) :
    read xs 0 = 0 ∧ 2 ≤ r.2 ∧ Window D (read xs (j+1)) ∧ EarlierCut xs p j D := by
  have pj := fromEnd_strict R.increasing (by decide : (0:ℕ)<2) (by decide : (2:ℕ)<3)
    R.nontrivial
  rw [g,R.own] at pj
  have jp : 0 < j := by omega
  have y := read_lt a.sorted (Nat.lt_succ_self j) v
  have o : read xs 0 = 0 := by
    by_contra! e
    exact h ⟨_,Nat.pos_of_ne_zero e,(read_weaken a (Nat.zero_le p) (by omega)).trans_lt l,
      _,b,y,origin a jp (Nat.lt_succ_self _) v⟩
  have e := zero_gap a o jp (Nat.lt_succ_self _) v
  have W := (window_iff (s:=D) (y:=read xs (j+1)) (by omega) ((Nat.mul_le_mul_left 2 b).trans e)).mpr h
  rcases tail_pins a R m v g with q|⟨i,u,t,N,w,iu,ut,tj,f,k,I,U,T,A⟩
  · exact (h ⟨_,z,l,_,b,y,q⟩).elim
  have tv := T.trans_lt A
  have tl : t < xs.length := by omega
  have d := read_lt a.sorted ut tl
  have y' := (read_weaken a tj (by omega)).trans_lt (y.trans A)
  have up : 0 < u := by omega
  have x := (origin a up ut tl).transport (read_lt a.sorted up (by omega)) d y' tv
  rw [U,T,o] at x
  have f₀ : actN N w 0 = 0 := by
    have lt := (actN_mono N w (Nat.zero_le _)).trans_lt (I.trans_lt l)
    exact Nat.eq_zero_of_not_pos fun n => h ⟨_,n,lt,_,b,y,x⟩
  have c : 0 < sigN N w := by
    by_contra! c'
    have move := actN_moves (a:=w) (N:=N) (by omega)
    rw [show sigN N w = 0 by omega,f₀] at move
    omega
  have ip : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;omega)
  have x₀ := o.symm.trans_lt (read_lt a.sorted ip (by omega))
  have il := read_lt a.sorted iu (by omega)
  have r₀ := AppSingleLevelQiEvaluator.finite_gap w (Nat.zero_le _)
    (I.trans_lt (l.trans (b.trans_lt (y.trans A))))
  have m' : sigN N w < D := by omega
  have ht : ¬PosCross D (actN N w (read xs t)) := by rwa [T]
  have w' := pinned_below ht c m' tv
  have rt : 2 ≤ r.2 ∧ t ≤ p := by
    rcases f with ⟨_,rfl⟩|d'
    · omega
    exact d'
  refine ⟨o,rt.1,W,?_⟩
  obtain ⟨s,d₀,d₁,d₂,_,n⟩ := preimage_cut (I.trans_lt l) (b.trans_eq U.symm) d tv ht
  have a₁ := zero_gap a o up ut tl
  have w₁ := (window_iff (s:=s) (y:=read xs t) (by omega) (by omega)).mpr n
  have upper := (actN_mono N w d₁).trans_eq U
  have z' := crosses_of_action c (k.trans_lt d₀) (upper.trans_lt (y.trans A))
  refine ⟨i,u,t,s,ip,iu,ut,rt.2,d₀,d₁,w₁,z'.raise upper,?_,N,w,c,k,I,U,T,A⟩
  intro e'
  refine d₁.eq_or_lt.resolve_right fun t' => ?_
  exact ((actN_strict_active t' (upper.trans_lt (y.trans A))).trans_eq U).not_ge
    (e'.symm.le.trans d₂)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.cut_trace
