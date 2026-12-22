import LogicUnity.CrossRepo.RealizeTapePointwiseBackward
import LogicUnity.CrossRepo.RealizeTapePointwise
import LogicUnity.CrossRepo.RawStableCopy

/-!
# Every two noninitial chart entries share the initial triple origin

At a wide row, transport the induction hypothesis on its last
two source pins. If the origin moves it becomes the first
target, an earlier chart entry. The induction hypothesis also
links that target to the owner. Lower the origin through this
second triple. No adjacency of the two old sources is needed.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}

theorem origin_links (a : Admitted P xs) (R : RowAt j r) (T : j+1 < xs.length)
    (m : r ∈ P)
    (ih : ∀ i, i < j → 0 < i → ∀ k, i < k → k ≤ j →
      Triple (read xs 0) (read xs i) (read xs k)) :
    Triple (read xs 0) (read xs j) (read xs (j+1)) := by
  let z := r.1.map (read xs)
  let N := read xs (j+1)+1
  have top : read xs (j+1) < N := Nat.lt_succ_self _
  have b (k t : ℕ) (le : k ≤ t) (n : t < xs.length) : read xs k ≤ read xs t :=
    le.eq_or_lt.elim (fun e => by rw [e]) (fun l => (read_lt a.sorted l n).le)
  have cap : ∀ x ∈ z, x < N := by
    intro x h
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp h
    exact (b _ _ (R.entry_le g) T).trans_lt top
  obtain ⟨w,⟨d,c⟩,f⟩ := (witness_at cap r.2).mp (a.rows r m)
  have D := R.step_fits
  have E := R.step_pos
  let t := r.1.length - r.2 - 2
  have u : t < r.1.length := by unfold t;omega
  have v : t+1 < r.1.length := by unfold t;omega
  have g : 0 < r.1.length := by omega
  have h : r.2 < r.1.length := by omega
  let i := r.1[t]
  let k := r.1[t+1]
  have z0 : sigN N w = read xs r.1[0] := by
    change sigN N w = (r.1.map (read xs))[0]'d at c
    rwa [List.getElem_map] at c
  have at_pin (x) (l : x+r.2 < r.1.length) :
      actN N w (read xs r.1[x]) = read xs r.1[x+r.2] := by
    have eq := f x (by simp [z,l])
    unfold z at eq
    rw [List.getElem_map,List.getElem_map] at eq
    exact eq
  have prev : r.1[t+r.2]'(by unfold t;omega) = j := by
    have s := R.own
    unfold fromEnd at s
    rw [List.getD_eq_getElem _ _ (by omega)] at s
    convert s using 2
    unfold t;omega
  have next : r.1[t+1+r.2]'(by unfold t;omega) = j+1 := by
    have s := R.next
    unfold fromEnd at s
    rw [List.getD_eq_getElem _ _ (by omega)] at s
    convert s using 2
    unfold t;omega
  have y : actN N w (read xs i) = read xs j := by
    unfold i;rw [at_pin t (by unfold t;omega),prev]
  have z' : actN N w (read xs k) = read xs (j+1) := by
    unfold k;rw [at_pin (t+1) (by unfold t;omega),next]
  have inc := List.pairwise_iff_getElem.mp R.increasing
  have ik : i < k := inc _ _ u v (by omega)
  have kj : k ≤ j := by
    rcases (show t+1 ≤ t+r.2 by omega).eq_or_lt with e|e
    · have m : r.2 = 1 := by omega
      exact le_of_eq (by unfold k;simpa only [m] using prev)
    exact (inc _ _ v (by unfold t;omega) e).le.trans_eq prev
  have ij := ik.trans_le kj
  have yb := read_lt a.sorted (Nat.lt_succ_self j) T
  have C := yb.trans top
  rcases Nat.eq_zero_or_pos i with e|e
  · have ht : t = 0 := by
      by_contra! h'
      have w : r.1[0] < i := inc 0 t g u (by omega)
      omega
    have o : r.2 = 1 := by
      have t0 : r.1.length-r.2-2 = 0 := ht
      rcases R.step with u|u|u <;> omega
    have w0 : sigN N w = read xs 0 := by
      have m : r.1[0] = 0 := by unfold i at e; simpa only [ht] using e
      rw [z0,m]
    have k0 : k = j := by unfold k;simpa only [o] using prev
    rw [e] at y
    rw [k0] at z'
    exact (triple_iff ((read_lt a.sorted (by omega : 0 < j) (by omega)).trans C) C top).mpr
      ⟨w,w0,y,z'⟩
  have l := read_lt a.sorted e (by omega)
  have q := (ih i ij e k ik kj).transport l (read_lt a.sorted ik (by omega))
    ((b _ _ kj (by omega)).trans_lt C) (z'.trans_lt top)
  rw [y,z'] at q
  rcases Nat.eq_zero_or_pos r.1[0] with x|x
  · have m0 := at_pin 0 (by omega)
    simp only [x,Nat.zero_add] at m0
    rw [m0] at q
    have pos := (Nat.zero_le _).trans_lt (inc 0 _ g h E)
    have ll : read xs r.1[r.2] < read xs j := m0.symm.trans_lt
      ((actN_strict_active l ((actN_mono N w l.le).trans_lt (y.trans_lt C))).trans_eq y)
    have jj : r.1[r.2] < j := lt_of_not_ge (fun t =>
      ll.not_ge (b _ _ t ((R.entry_le (List.getElem_mem h)).trans_lt T)))
    exact q.back yb (ih _ jj pos j jj le_rfl) (read_lt a.sorted pos (by omega)) ll le_rfl
  rw [actN_fix ((read_lt a.sorted x ((R.entry_le (List.getElem_mem g)).trans_lt T)).trans_eq
    z0.symm)] at q
  exact q

theorem origin (a : Admitted P xs) (p : 0 < i) (l : i < j) (u : j < xs.length) :
    Triple (read xs 0) (read xs i) (read xs j) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    have f : i-1 < P.length := by have := a.length;omega
    have q : RowAt i P[i-1] := by simpa only [Nat.sub_add_cancel p] using a.valid.rows (i-1) f
    have r := origin_links a q (by omega) (List.getElem_mem f) (fun k d e t v w =>
      ih k d e v (by omega))
    refine r.raise (read_lt a.sorted p (by omega))
      (read_lt a.sorted (Nat.lt_succ_self i) (by omega)) ?_
    rcases (show i+1 ≤ j by omega).eq_or_lt with rfl|v
    · exact le_rfl
    exact (read_lt a.sorted v u).le

theorem origin_gap (a : Admitted P xs) (p : 0 < i) (l : i < j) (u : j < xs.length) :
    2*read xs i ≤ read xs 0 + read xs j :=
  RealizeTapeGaps.triple (read_lt a.sorted p (by omega)) (origin a p l u)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.origin
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.origin_gap
