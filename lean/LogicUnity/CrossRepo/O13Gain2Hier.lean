import LogicUnity.CrossRepo.O12Gain2Beyond

/-! A successor send takes a genuine orbit supremum. After the first
reflection point the remaining sends can be priced in whole Hier blocks. -/
namespace LogicUnity.CrossRepo.O13Gain2
open Ordinal Order Proofs.N61 O6Gain2 O10Gain2 O11Gain2 O12Gain2 O9Gain2
open LogicUnity.TrackA
open scoped Ordinal

theorem grows (u : D) (x : S) : ht x < ht (run u x) :=
  (kRank.1 (g := K) rfl (x := x) zero_le).trans_le (encloses ..)

theorem doubles (u : D) (v x : S) : ht (run u (run u x)) ≤ ht (run (send u v) x) := by
  induction v with
  | z => exact square ..
  | s y ih => unfold run; rw [send.eq_2,copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
  | lim v ih => unfold run; rw [send.eq_3,copy.eq_3,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)

def train (u : D) (y : S) (n : ℕ) := (fun v => send v y)^[n] u

private theorem incTrain (u : D) (y x : S) : StrictMono fun n => ht (run (train u y n) x) := by
  apply strictMono_nat_of_lt_succ; intro n; unfold train; rw [Function.iterate_succ_apply']
  exact (grows _ _).trans_le (doubles ..)

theorem below (u : D) (y x : S) (n : ℕ) :
    ht (run (train u y n) x) < ht (run (send u (.s y)) x) := by
  unfold run; rw [send.eq_2,copy.eq_3,ht]
  exact (incTrain u y x Nat.lt_two_pow_self).trans_le (Ordinal.le_iSup _ n)

theorem closed (u : D) (y x : S) (n : ℕ) :
    Cof (one (run (train u y n))) (ht (run (send u (.s y)) x)) := by
  intro z hz; unfold run at hz; rw [send.eq_2,copy.eq_3,ht] at hz
  obtain ⟨j,l⟩ := Ordinal.lt_iSup_iff.mp hz
  let m := max n (2^j)
  refine ⟨_,rfl,run (train u y m) x,l.le.trans ((incTrain u y x).monotone (le_max_right ..)),?_⟩
  have b := (incTrain u y (run (train u y m) x)).monotone (le_max_left n (2^j))
  apply (b.trans (doubles _ y _)).trans_lt
  simpa only [train,Function.iterate_succ_apply'] using below u y x (m+1)

private theorem selfReq (x : S) (u : D) (y : S) : Branch x (request u u) (send u y) := by
  induction y with
  | z => rw [send]; exact .ask (.same _)
  | s y ih => rw [send]; exact .lim (n := 0) ih
  | lim v ih => rw [send]; exact .lim (n := 0) (ih 0)

private theorem cost (y : S) (n : ℕ) : Ground 0 (bump id (bump id (price n)))
    (one (run (train .z y n))) := by
  have h (m k : ℕ) : (dialogues k).R 0 (price m) (one (train .z y m)) := by
    induction m generalizing k with
    | zero => exact origin k
    | succ m ih =>
      have d : Lift (dialogues k) request 0 (price m) _ := ih (k+1)
      apply (dialogues k).project (pulseRank (m+1)).1 (d le_rfl (pulseRank m).1 (ih k))
      rintro x _ _ rfl; unfold train; rw [branch,Function.iterate_succ_apply']
      exact ⟨_,⟨_,rfl,_,rfl,rfl⟩,selfReq ..⟩
  have d : Lift bodies copy 0 (price n) _ := h n 0
  have b : Lift ground (fun g (c : B) => c g) 0 (bump id (price n)) _ :=
    d le_rfl (anchor 0) deltaRank
  apply ground.project ((anchor 0).push ((anchor 0).push (pulseRank n).1))
    (b le_rfl (anchor 0) kRank)
  rintro x _ _ rfl; exact ⟨_,⟨_,rfl,_,⟨_,rfl,_,rfl,rfl⟩,rfl⟩,le_rfl⟩

private theorem expensive (a : O) (k : ℕ) : bandTower a k ≤ price (2*k+1) a := by
  induction k with
  | zero => exact add_le_add le_rfl (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    have h : ω ^ bandTower a k ≤ price (2*k+1+1) a :=
      ((isNormal_opow one_lt_omega0).monotone ih).trans le_add_self
    exact ((isNormal_opow one_lt_omega0).monotone h).trans le_add_self

theorem firstStep (v x : S) (h : 0 < ht v) : jump (ht x) ≤ ht (run (send .z v) x) := by
  induction v with
  | z => exact False.elim h.false
  | lim v ih =>
    rw [ht] at h; obtain ⟨i,l⟩ := Ordinal.lt_iSup_iff.mp h
    unfold run; rw [send.eq_3,copy.eq_3,ht]; exact (ih i l).trans (Ordinal.le_iSup _ i)
  | s y =>
    let a := ht (run (send .z (.s y)) x)
    have xa : ht x < a := grows ..
    have hit (n : ℕ) : E a ∧ Hit a (bump id (bump id (price n)) a) :=
      (cost y n).2 (zero_le.trans_lt xa) (closed .z y x n)
    refine (nextEpsLevel_isLeast hQ (ht x) 1).2 ⟨(level_one_iff_bandTower (hit 0).1).mpr ?_,xa⟩
    intro k
    have l : a ≤ bandTower a k := (lt_add_one _).le.trans (bandMono a (Nat.zero_le k))
    have w (z : O) : z ≤ a + ω ^ z := (right_le_opow _ one_lt_omega0).trans le_add_self
    exact down (hit (2*k+1)).2 l ((expensive a k).trans ((w _).trans (w _)))

private theorem extract {v : S} {i : O} (l : i < ht v) (u : D) (x : S) :
    ∃ y, i ≤ ht y ∧ ht (run (send u (.s y)) x) ≤ ht (run (send u v) x) := by
  induction v with
  | z => exact False.elim ((not_lt_of_ge zero_le) l)
  | s y => exact ⟨y,lt_add_one_iff.mp l,le_rfl⟩
  | lim v ih =>
    rw [ht] at l; obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.mp l
    obtain ⟨y,b,r⟩ := ih j h
    unfold run; rw [send.eq_3,copy.eq_3,ht]; exact ⟨y,b,r.trans (Ordinal.le_iSup _ j)⟩

private theorem normal (s : O) : Order.IsNormal (fun c => Hier jump c s) := by
  refine isNormal_iff.2 ⟨fun _ _ h => Hier_strict jumpLt s h,?_⟩
  intro l hl y hy
  rw [Hier_limit jump hl]
  exact Ordinal.iSup_le fun j => hy _ j.2

def Major (u : D) (i : O) := ∀ x, Hier jump i (ht x) ≤ ht (run u x)

/-- Each new request level shifts the index by an entire power, not a unit. -/
theorem blocks (j : O) {v : S} (l : 1+j ≤ ht v) {u i} (d : Major u i) :
    Major (send u v) (i + ω^j) := by
  induction j using Ordinal.limitRecOn generalizing u i v with
  | zero =>
    intro x; rw [opow_zero,Hier_add_one]
    obtain ⟨y,_,b⟩ := extract (Order.one_le_iff_pos.mp (by simpa using l)) u x
    apply Ordinal.iSup_le; intro n
    have h (m : ℕ) : ∀ w, (Hier jump i)^[m] (ht w) ≤ ht (run (train u y m) w) := by
      induction m with
      | zero => exact fun w => (grows ..).le
      | succ m ih =>
        intro w; rw [Function.iterate_succ_apply',train,Function.iterate_succ_apply']
        have k : Major (train u y m) i := by
          intro w'; exact (d w').trans ((incTrain u y w').monotone (Nat.zero_le m))
        exact ((Hier_mono jumpMono i) (ih w)).trans ((k _).trans (doubles ..))
    exact (h n x).trans ((below ..).le.trans b)
  | add_one j ih =>
    intro x; rw [←add_assoc] at l
    obtain ⟨y,h,b⟩ := extract ((lt_add_one _).trans_le l) u x
    have k (n : ℕ) : Major (train u y n) (i+ω^j*(n:O)) := by
      induction n with
      | zero => simpa [train] using d
      | succ n r =>
        rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,train,Function.iterate_succ_apply']
        exact ih h r
    rw [opow_add_one]
    apply le_of_not_gt; intro r
    obtain ⟨n,t⟩ := dyCof ((normal (ht x)).comp
      ((isNormal_add_right i).comp (isNormal_mul_right (opow_pos j omega0_pos)))) r
    exact t.not_ge ((k _ x).trans ((below ..).le.trans b))
  | limit j hj ih =>
    intro x; apply le_of_not_gt; intro r
    obtain ⟨z,h,m⟩ := pre ((normal (ht x)).comp
      ((isNormal_add_right i).comp (isNormal_opow one_lt_omega0))) hj.pos r
    have t := hj.add_one_lt h
    exact (m _ (lt_add_one z)).not_ge (ih _ t ((add_le_add le_rfl t.le).trans l) d x)

theorem transfinite (v x : S) {j : O} (l : 1+j ≤ ht v) :
    Hier jump j (ht x) ≤ ht (run (send .z v) x) := by
  induction j using Ordinal.limitRecOn generalizing v with
  | zero => rw [Hier_zero]; exact firstStep v x (Order.one_le_iff_pos.mp (by simpa using l))
  | add_one j =>
    rw [←add_assoc] at l
    obtain ⟨y,h,b⟩ := extract ((lt_add_one _).trans_le l) .z x
    have d : Major (send .z y) 0 := fun w => by
      rw [Hier_zero]; exact firstStep y w (Order.one_le_iff_pos.mp (le_self_add.trans h))
    have k := blocks j h d
    have m := blocks j h k
    have a : j+1 ≤ 0+ω^j+ω^j := add_le_add (by rw [zero_add]; exact right_le_opow _ one_lt_omega0)
      (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))
    exact (Hier_idx_mono jumpLt _ a).trans ((m x).trans ((below .z y x 3).le.trans b))
  | limit j hj ih =>
    rw [Hier_limit _ hj]; exact Ordinal.iSup_le fun z => ih _ z.2 v ((add_le_add le_rfl z.2.le).trans l)

private theorem forestBlocks {g : O10Gain2.F} {i : O} (d : ∀ x, Hier jump i (ht x) ≤ ht (g x)) (y : S) :
    ∀ x, Hier jump (i+ht y) (ht x) ≤ ht (forest g y x) := by
  have start {i : O} (g : O10Gain2.F) (d : ∀ x, Hier jump i (ht x) ≤ ht (g x)) (x : S) :
      Hier jump (i+1) (ht x) ≤ ht (forest g .z x) := by
    rw [Hier_add_one,forest,ht]; apply Ordinal.iSup_le; intro n
    have m : StrictMono fun j => ht (g^[j] x) := by
      apply strictMono_nat_of_lt_succ; intro j; rw [Function.iterate_succ_apply']
      exact (lt_Hier jumpLt i _).trans_le (d _)
    refine le_trans ?_ ((m Nat.lt_two_pow_self).le.trans (Ordinal.le_iSup (fun j => ht (dy g x j)) n))
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ((Hier_mono jumpMono _) ih).trans (d _)
  induction y generalizing i g with
  | z =>
    intro x; rw [ht,add_zero]; exact (Hier_le_add_one jumpLt _ _).trans (start g d x)
  | s y ih =>
    intro x; rw [ht,forest.eq_2,ht]
    by_cases l : ht y = 0
    · rw [l,zero_add]
      have base (v : S) : ht (forest g .z x) ≤ ht (forest g v x) := by
        induction v with
        | z => exact le_rfl
        | s _ r => rw [forest.eq_2,ht]; exact r.trans (Ordinal.le_iSup _ 0)
        | lim _ r => rw [forest.eq_3,ht]; exact (r 0).trans (Ordinal.le_iSup _ 0)
      exact (start g d x).trans ((base y).trans (Ordinal.le_iSup _ 0))
    rw [←add_assoc]
    exact (Hier_idx_mono jumpLt _ (add_le_add le_rfl (one_le_iff_pos.mpr (pos_of_ne_zero l)))).trans
      ((ih (ih d) x).trans (Ordinal.le_iSup _ 1))
  | lim v ih =>
    intro x; rw [ht,forest.eq_3,ht,Order.IsNormal.map_iSup (isNormal_add_right i) Ordinal.bddAbove_of_small,
      Order.IsNormal.map_iSup (normal (ht x)) Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun n => (ih n d x).trans (Ordinal.le_iSup _ n)

/-- Self-request actually includes the *diagonal* forest, not just a square. -/
theorem selfDiagonal {u : D} (d : Major u 0) (x : S) :
    Hier jump (ht x) (ht x) ≤ ht (run (send u .z) x) := by
  have ask (v : D) : Branch x (.s u) (request u v) := by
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
  have h : Branch x (.s u) (send u .z) := by rw [send]; exact .ask (ask _)
  have l : ht (run (.s u) x) ≤ ht (run (send u .z) x) := by
    generalize send u .z = v at *
    induction h with
    | same => exact le_rfl
    | @lim f m _ ih => unfold run; rw [copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ m)
    | ask _ ih => unfold run; rw [copy.eq_4]; exact ih
  have f := forestBlocks (g := run u) d x x
  rw [zero_add] at f
  apply le_trans _ l
  unfold run; rw [copy.eq_2,ht]
  exact f.trans ((copyLow delta u (run u) x 0).trans
    ((copyLow (copy delta u) u K x 1).trans (Ordinal.le_iSup _ 1)))

/-- Height two already contains the entire finite diagonal tower. -/
theorem towerLower (v x : S) (l : 1 < ht v) :
    (⨆ n : ℕ, (fun i => Hier jump i i)^[n] (ht x)) ≤ ht (run (send .z v) x) := by
  obtain ⟨y,h,b⟩ := extract l .z x
  have d : Major (send .z y) 0 := fun w => by
    rw [Hier_zero]; exact firstStep y w (one_le_iff_pos.mp h)
  have sub (u : D) (w : S) : ht (run (send u .z) w) ≤ ht (run (send u y) w) := by
    clear h b d
    induction y with
    | z => exact le_rfl
    | s y ih => unfold run; rw [send.eq_2,copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
    | lim v ih => unfold run; rw [send.eq_3,copy.eq_3,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)
  have k (w : S) : Hier jump (ht w) (ht w) ≤ ht (run (train .z y 2) w) :=
    (selfDiagonal d w).trans (sub ..)
  apply Ordinal.iSup_le; intro n
  have aux : (fun i => Hier jump i i)^[n] (ht x) ≤ ht (run (train .z y (2+n)) x) := by
    induction n with
    | zero => exact (grows ..).le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have m := ((Hier_mono jumpMono _ ih).trans (Hier_idx_mono jumpLt _ ih)).trans (k _)
      rw [Nat.add_succ,train,Function.iterate_succ_apply']
      exact m.trans (((incTrain .z y _).monotone (Nat.le_add_right 2 n)).trans (doubles ..))
  exact aux.trans ((below ..).le.trans b)

theorem towerStrict (v x : S) (l : 1+1 < ht v) :
    (⨆ n : ℕ, (fun i => Hier jump i i)^[n] (ht x)) < ht (run (send .z v) x) := by
  obtain ⟨y,h,b⟩ := extract l .z x
  exact (towerLower y x ((lt_add_one _).trans_le h)).trans_lt ((below .z y x 1).trans_le b)

#print axioms towerLower
#print axioms towerStrict
#print axioms selfDiagonal
#print axioms grows
#print axioms doubles
#print axioms below
#print axioms closed
#print axioms firstStep
#print axioms blocks
#print axioms transfinite
end LogicUnity.CrossRepo.O13Gain2
