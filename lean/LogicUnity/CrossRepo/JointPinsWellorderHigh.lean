import LogicUnity.CrossRepo.JointPinsWellorderCut
import LogicUnity.CrossRepo.RealizeCanonicalSteel
import LogicUnity.CrossRepo.AppMovingRealBlockBigVal

/-!
# The high valuations suffice on the canonical diagonal

A key at stage i above the moving pivot lies in the kernel of the
first infinite cut exactly when its depth is divisible by 2^pivot.
The general cut theorem thus gives the whole Laver–Steel test from
the high keys alone. Neither test assumes that the levels are already
well ordered.
-/

namespace LogicUnity.CrossRepo.JointPinsWellorder

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound AppRibbonCopy
open AppMovingObserver AppMovingObserverBarrier AppMovingRawLift AppFirstMovingCap
open AppHigherMovingShoulder AppMovingSameCapNumeric AppMovingSameCapSubsumes
open AppMovingRealized AppMovingRealizedSplit AppMovingRealBlockBigVal
open RealizeDirect RealizeOrderLimit RealizeLaverLimit

def HighBlock (H : Leveled) :=
  ∀ r, WellFounded (fun x y : {x // HighKey H r x} => NumLess H x.val y.val)

variable (H : Leveled)


theorem pivot_level (i : ℕ) : (canonical H).atLevel i (pivot H i) = (diagonal H).firstInfinite := by
  have e : (diagonal H).indices i = pivot H i := by
    change sig H (tr H i) = _
    rw [tr,← canonical_critical_read]
    exact crit_uWord _ _ _
  rw [← e,(diagonal H).one_level]

theorem rail_level (i r : ℕ) :
    (canonical H).atLevel i (railCap H r i) = (canonical H).atLevel 0 (railCap H r 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← rail_topMap,topMap,tr,← canonical_read_action,stage_level,ih]

theorem exists_rail (k : (canonical H).Levels) :
    ∃ r, k ≤ (canonical H).atLevel 0 (railCap H r 0) := by
  obtain ⟨i,n,rfl⟩ := full _ k
  refine ⟨n,?_⟩
  rw [← rail_level H i n]
  exact (leg_mono (canonical H).steps i).monotone
    ((show n ≤ i+2+n by omega).trans ((kappa_strictMono _ _).id_le _))

theorem top_step (i n : ℕ) :
    (canonical H).atLevel (i+1) (topMap H i n) = (canonical H).atLevel i n := by
  rw [topMap,tr,←canonical_read_action,stage_level]

theorem depth_step (i n : ℕ) (x : Point) :
    2^(topMap H i n) - (app ((canonical H).f i) x).val (topMap H i n) =
      depthMap H i n (2^n - x.val n) := by
  let m := topMap H i n
  have b : n ≤ m := (action_mono H _).id_le n
  have e : (app ((canonical H).f i) x).val m = evalL m (.dot (tr H i) (sample x m)) := by
    change Proofs.III25.value _ _ _ = Proofs.III25.value _ _ _
    rw [sample_eq x le_rfl]
    rfl
  rw [depthMap,Nat.sub_sub_self (range x n).2,e]
  exact congrArg (fun d => 2^m - d) ((observe_app H _ _ n).trans
    (congrArg (observer H (tr H i) n) (sample_eq x b)))

theorem key_push (i n : ℕ) (x : Point) (d : ℕ) :
    ∃ y : Point, (canonical H).put (i+d) y = (canonical H).put i x ∧
      (canonical H).atLevel (i+d) (topIter H i n d) = (canonical H).atLevel i n ∧
      2^(topIter H i n d) - y.val (topIter H i n d) = depthIter H i n (2^n - x.val n) d := by
  induction d with
  | zero => exact ⟨x,rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨y,e,b,v⟩ := ih
    refine ⟨app ((canonical H).f (i+d)) y,((canonical H).consistent _ _).trans e,(top_step H _ _).trans b,?_⟩
    rw [topIter,depthIter,depth_step, v]

theorem key_less {i n j m : ℕ} {x y : Point} (s : i ≤ j)
    (e : (canonical H).atLevel j m = (canonical H).atLevel i n)
    (f : (canonical H).place ((canonical H).atLevel j m) ((canonical H).put j y) < (canonical H).place ((canonical H).atLevel i n) ((canonical H).put i x)) :
    NumLess H (j,m,2^m - y.val m) (i,n,2^n - x.val n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le s
  obtain ⟨z,u,b,v⟩ := key_push H i n x d
  have t : m = topIter H i n d := (leg_mono (canonical H).steps _).injective (e.trans b.symm)
  subst m
  rw [← u,← b,Series.place_lt] at f
  refine ⟨d,rfl,rfl,?_⟩
  change 2^_ - _ < depthIter H _ _ _ _
  rw [← v]
  have := (range y (topIter H i n d)).2
  omega

theorem kernel_iff (i n : ℕ) (x : Point) (b : pivot H i ≤ n) :
    ¬ (canonical H).Live (diagonal H).firstInfinite ((canonical H).put i x) ↔ 2^(pivot H i) ∣ 2^n - x.val n := by
  rw [← pivot_level H i,Series.live_put,not_ne_iff]
  have p : 2^(pivot H i) ∣ 2^n := pow_dvd_pow 2 b
  have t : x.val (pivot H i) = 2^(pivot H i) ↔ 2^(pivot H i) ∣ x.val n := by
    rw [← project x b]
    exact Proofs.III25.positiveResidue_top_iff (Nat.two_pow_pos _) (range x n).1
  rw [t]
  refine ⟨fun d => Nat.dvd_sub p d,fun d => ?_⟩
  simpa only [Nat.sub_sub_self (range x n).2] using Nat.dvd_sub p d

theorem high_key {i n r : ℕ} {x : Point}
    (b : (diagonal H).firstInfinite < (canonical H).atLevel i n) (u : (canonical H).atLevel i n ≤ (canonical H).atLevel 0 (railCap H r 0))
    (v : ¬ (canonical H).Live (diagonal H).firstInfinite ((canonical H).put i x)) (w : (canonical H).Live ((canonical H).atLevel i n) ((canonical H).put i x)) :
    HighKey H r (i,n,2^n - x.val n) := by
  rw [← pivot_level H i] at b
  have p := (leg_mono (canonical H).steps i).lt_iff_lt.mp b
  have t := (kernel_iff H i n x p.le).mp v
  rw [← rail_level H i r] at u
  rw [Series.live_put] at w
  obtain ⟨a,c⟩ := range x n
  refine ⟨⟨⟨(leg_mono (canonical H).steps i).le_iff_le.mp u,?_,?_⟩,p,fun _ => t⟩,t⟩
  · exact Nat.sub_pos_of_lt (lt_of_le_of_ne c w)
  · exact Nat.sub_lt (Nat.two_pow_pos _) a

theorem residual_high (k : (canonical H).Levels) (b : (diagonal H).firstInfinite < k) (h : HighBlock H) :
    (canonical H).ResidualWF (diagonal H).firstInfinite k := by
  obtain ⟨r,u⟩ := exists_rail H k
  let A := {x : (canonical H).Space // ¬ (canonical H).Live (diagonal H).firstInfinite x ∧ (canonical H).Live k x}
  let R (x y : A) := (canonical H).place k x.val < (canonical H).place k y.val
  have rep (x : A) (N : ℕ) :
      ∃ i n p, N ≤ i ∧ (canonical H).atLevel i n = k ∧ (canonical H).put i p = x.val ∧
        HighKey H r (i,n,2^n - p.val n) := by
    obtain ⟨j,m,y,e,t⟩ := (canonical H).level_put k x.val
    obtain ⟨n,v,_⟩ := (compatible (canonical H).steps).push (compatible _) (le_max_left j N) m
    obtain ⟨p,w,_⟩ := (canonical H).consistent.push (canonical H).consistent (le_max_left j N) y
    have a : (canonical H).atLevel (max j N) n = k := v.trans e
    have c : (canonical H).put (max j N) p = x.val := w.trans t
    refine ⟨max j N,n,p,le_max_right _ _,a,c,high_key H ?_ ?_ ?_ ?_⟩
    · rwa [a]
    · rwa [a]
    · rw [c]
      exact x.prop.1
    · rw [a,c]
      exact x.prop.2
  have lift (d : {d // HighKey H r d}) :
      ∀ (i n : ℕ) (p : Point) (x : A), d.val = (i,n,2^n - p.val n) →
        (canonical H).atLevel i n = k → (canonical H).put i p = x.val → Acc R x := by
    induction d using (h r).induction with
    | h d ih =>
      intro i n p x val a c
      constructor
      intro y v
      obtain ⟨j,m,q,s,t,w,g⟩ := rep y i
      refine ih ⟨_,g⟩ ?_ _ _ _ y rfl t w
      rw [val]
      apply key_less H s (t.trans a.symm)
      rw [t,w,a,c]
      exact v
  constructor
  intro x
  obtain ⟨i,n,p,_,a,c,g⟩ := rep x 0
  exact lift ⟨_,g⟩ _ _ _ x rfl a c

theorem high_of_big (h : BigValBlock H) : HighBlock H :=
  fun r => (InvImage.wf (fun x : {x // HighKey H r x} =>
    (⟨_,highKey_bigValKey x.prop⟩ : {x // BigValKey H r x})) (h r)).mono
      (fun _ _ d => d)

theorem high_iff_same : HighBlock H ↔ SameCapBlock H := by
  refine ⟨fun h => ?_,fun h => high_of_big H (bigValBlock_of_sameCapBlock h)⟩
  rw [exact_block]
  exact ((canonical H).all_steel_iff (diagonal H).first_wf).mpr (fun k b => residual_high H k b h)

theorem big_iff_same : BigValBlock H ↔ SameCapBlock H :=
  ⟨fun h => (high_iff_same H).mp (high_of_big H h),bigValBlock_of_sameCapBlock⟩

theorem high_iff_slots : HighBlock H ↔ WellFoundedLT (canonical H).Slots :=
  (high_iff_same H).trans ((exact_block H).trans (canonical H).steel_iff)

end LogicUnity.CrossRepo.JointPinsWellorder

#print axioms LogicUnity.CrossRepo.JointPinsWellorder.kernel_iff
#print axioms LogicUnity.CrossRepo.JointPinsWellorder.residual_high
#print axioms LogicUnity.CrossRepo.JointPinsWellorder.high_iff_same
#print axioms LogicUnity.CrossRepo.JointPinsWellorder.big_iff_same
#print axioms LogicUnity.CrossRepo.JointPinsWellorder.high_iff_slots
