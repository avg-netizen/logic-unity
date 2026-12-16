import LogicUnity.CrossRepo.O12Gain2First

/-! The zero-index feed is exactly the next level-one point. Higher
indices dominate a transfinite hierarchy over that same successor map. -/
namespace LogicUnity.CrossRepo.O12Gain2
open Ordinal Order Proofs.N61 O6Gain2 O10Gain2 O11Gain2 O9Gain2
open LogicUnity.TrackA
open Gain2KPrimeProduct (r)
open Gain2KPrimePath (KPRoot)
open scoped Ordinal

noncomputable abbrev jump (a : O) := nextEpsLevel hQ a 1

theorem jumpLt (a : O) : a < jump a := (nextEpsLevel_isLeast hQ a 1).1.2

theorem jumpMono : Monotone jump := fun a b h =>
  (nextEpsLevel_isLeast hQ a 1).2 ⟨(nextEpsLevel_isLeast hQ b 1).1.1,h.trans_lt (jumpLt b)⟩

abbrev run (u : D) := copy delta u K

private theorem askLow (x : S) (u v : D) : Branch x (.s u) (request u v) := by
  induction v with
  | z =>
    rw [request]; apply Branch.ask
    have l (y : S) : Branch x (.s u) (hang u y) := by
      induction y with
      | z => rw [hang]; exact .same _
      | s y ih => rw [hang]; exact .lim (n := 0) ih
      | lim v ih => rw [hang]; exact .lim (n := 0) (ih 0)
    exact l x
  | s v ih => rw [request]; exact .lim (n := 0) ih
  | lim v ih => rw [request]; exact .lim (n := 0) (ih 0)
  | ask v ih => rw [request]; exact .ask (ih x)

/-- An extra self-request contains at least two runs, with the second
one evaluated at the output of the first (not at the old input). -/
theorem square (u : D) (x : S) : ht (run u (run u x)) ≤ ht (run (send u .z) x) := by
  have h : Branch x (.s u) (send u .z) := by rw [send]; exact .ask (askLow ..)
  have l : ht (run (.s u) x) ≤ ht (run (send u .z) x) := by
    generalize send u .z = v at *
    induction h with
    | same => exact le_rfl
    | @lim f m _ ih => unfold run; rw [copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ m)
    | ask _ ih => unfold run; rw [copy.eq_4]; exact ih
  have c (y : S) : ht (run u (run u x)) ≤ ht (forest (run u) y x) := by
    induction y with
    | z => rw [forest,ht]; exact Ordinal.le_iSup _ 1
    | s y ih => rw [forest.eq_2,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
    | lim v ih => rw [forest.eq_3,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)
  apply le_trans _ l
  unfold run; rw [copy.eq_2,ht]
  exact (c x).trans ((copyLow delta u (run u) x 0).trans
    ((copyLow (copy delta u) u K x 1).trans (Ordinal.le_iSup _ 1)))

private theorem grows (u : D) (x : S) : ht x < ht (run u x) :=
  (kRank.1 (g := K) rfl (x := x) zero_le).trans_le (encloses ..)

private theorem pulses (x : S) : StrictMono (fun n => ht (run (pulse n) x)) := by
  apply strictMono_nat_of_lt_succ
  intro n; unfold pulse; rw [Function.iterate_succ_apply']
  exact (grows _ _).trans_le (square ..)

private theorem pulseBelow (x : S) (n : ℕ) : ht (run (pulse n) x) < ht (Φ x .z) := by
  rw [Φ,head,addNode,send,copy.eq_3,ht]
  exact (pulses x Nat.lt_two_pow_self).trans_le (Ordinal.le_iSup _ n)

private theorem reach (x : S) (n : ℕ) : E (ht (Φ x .z)) ∧
    Hit (ht (Φ x .z)) (bump id (bump id (price n)) (ht (Φ x .z))) := by
  apply (pulseCost n).2 (zero_le.trans_lt ((grows _ x).trans (pulseBelow x 0)))
  intro y hy
  rw [Φ,head,addNode,send,copy.eq_3,ht] at hy
  obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp hy
  let m := max n (2^j)
  refine ⟨_,rfl,run (pulse m) x,hj.le.trans ((pulses x).monotone (le_max_right ..)),?_⟩
  have l := (pulses (run (pulse m) x)).monotone (le_max_left n (2^j))
  apply (l.trans (square ..)).trans_lt
  simpa only [pulse,Function.iterate_succ_apply'] using pulseBelow x (m+1)

private theorem expensive (a : O) (k : ℕ) : bandTower a k ≤ price (2*k+1) a := by
  induction k with
  | zero => exact add_le_add le_rfl (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    have h : ω ^ bandTower a k ≤ price (2*k+1+1) a :=
      ((isNormal_opow one_lt_omega0).monotone ih).trans le_add_self
    exact ((isNormal_opow one_lt_omega0).monotone h).trans le_add_self

theorem zeroExact (x : S) : ht (Φ x .z) = jump (ht x) := by
  have m := nextEpsLevel_isLeast hQ (ht x) 1
  have e : E (jump (ht x)) := m.1.1.1
  refine le_antisymm (zeroUpper e ((level_one_iff_bandTower e).mp m.1.1) m.1.2)
    (m.2 ⟨(level_one_iff_bandTower (reach x 0).1).mpr ?_,(grows _ x).trans (pulseBelow x 0)⟩)
  intro k
  let a := ht (Φ x .z)
  have l : a ≤ bandTower a k := (lt_add_one _).le.trans (bandMono a (Nat.zero_le k))
  have w (z : O) : z ≤ a + ω ^ z := (right_le_opow _ one_lt_omega0).trans le_add_self
  exact down (reach x (2*k+1)).2 l ((expensive a k).trans ((w _).trans (w _)))

private theorem doubles (u : D) (v x : S) : ht (run u (run u x)) ≤ ht (run (send u v) x) := by
  induction v with
  | z => exact square ..
  | s y ih => unfold run; rw [send.eq_2,copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
  | lim v ih => unfold run; rw [send.eq_3,copy.eq_3,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)

private theorem selfReq (x : S) (u : D) (y : S) : Branch x (request u u) (send u y) := by
  induction y with
  | z => rw [send]; exact .ask (.same _)
  | s y ih => rw [send]; exact .lim (n := 0) ih
  | lim v ih => rw [send]; exact .lim (n := 0) (ih 0)

private theorem train (y : S) (n : ℕ) : Ground 0 (bump id (bump id (price n)))
    (one (run ((fun u => send u y)^[n] .z))) := by
  have h (m k : ℕ) : (dialogues k).R 0 (price m) (one ((fun u => send u y)^[m] .z)) := by
    induction m generalizing k with
    | zero => exact origin k
    | succ m ih =>
      have d : Lift (dialogues k) request 0 (price m) _ := ih (k+1)
      apply (dialogues k).project (pulseRank (m+1)).1
        (d le_rfl (pulseRank m).1 (ih k))
      rintro x _ _ rfl; rw [branch,Function.iterate_succ_apply']
      exact ⟨_,⟨_,rfl,_,rfl,rfl⟩,selfReq ..⟩
  have d : Lift bodies copy 0 (price n) _ := h n 0
  have b : Lift ground (fun g (c : B) => c g) 0 (bump id (price n)) _ :=
    d le_rfl (anchor 0) deltaRank
  apply ground.project ((anchor 0).push ((anchor 0).push (pulseRank n).1))
    (b le_rfl (anchor 0) kRank)
  rintro x _ _ rfl; exact ⟨_,⟨_,rfl,_,⟨_,rfl,_,rfl,rfl⟩,rfl⟩,le_rfl⟩

private theorem firstStep (v x : S) (h : 0 < ht v) : jump (ht x) ≤ ht (run (send .z v) x) := by
  induction v with
  | z => exact False.elim h.false
  | lim v ih =>
    rw [ht] at h; obtain ⟨i,l⟩ := Ordinal.lt_iSup_iff.mp h
    unfold run; rw [send.eq_3,copy.eq_3,ht]; exact (ih i l).trans (Ordinal.le_iSup _ i)
  | s y =>
    let f := fun u => send u y
    let a := ht (run (send .z (.s y)) x)
    have mo (w : S) : StrictMono (fun n => ht (run (f^[n] .z) w)) := by
      apply strictMono_nat_of_lt_succ; intro n; rw [Function.iterate_succ_apply']
      exact (grows _ _).trans_le (doubles ..)
    have below (n : ℕ) : ht (run (f^[n] .z) x) < a := by
      unfold a run; rw [send.eq_2,copy.eq_3,ht]
      exact (mo x Nat.lt_two_pow_self).trans_le (Ordinal.le_iSup _ n)
    have xa := (grows _ x).trans (below 0)
    have hit (n : ℕ) : E a ∧ Hit a (bump id (bump id (price n)) a) := by
      apply (train y n).2 (zero_le.trans_lt xa)
      intro z hz; unfold a run at hz; rw [send.eq_2,copy.eq_3,ht] at hz
      obtain ⟨j,l⟩ := Ordinal.lt_iSup_iff.mp hz
      let m := max n (2^j)
      refine ⟨_,rfl,run (f^[m] .z) x,l.le.trans ((mo x).monotone (le_max_right ..)),?_⟩
      have b := (mo (run (f^[m] .z) x)).monotone (le_max_left n (2^j))
      apply (b.trans (doubles _ y _)).trans_lt
      simpa only [Function.iterate_succ_apply'] using below (m+1)
    refine (nextEpsLevel_isLeast hQ (ht x) 1).2 ⟨(level_one_iff_bandTower (hit 0).1).mpr ?_,xa⟩
    intro k
    have l : a ≤ bandTower a k := (lt_add_one _).le.trans (bandMono a (Nat.zero_le k))
    have w (z : O) : z ≤ a + ω ^ z := (right_le_opow _ one_lt_omega0).trans le_add_self
    exact down (hit (2*k+1)).2 l ((expensive a k).trans ((w _).trans (w _)))

#print axioms jumpLt
#print axioms jumpMono
#print axioms square
#print axioms zeroExact
end LogicUnity.CrossRepo.O12Gain2
