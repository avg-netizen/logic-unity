import LogicUnity.CrossRepo.DotWilkenBridgeRepeatingCriticalTransport

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeRepeating
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotWilkenBridgeRepeatingCriticalTransport (GridMark gridOK gridIndex specialize grid_mark_ok
  gridIndex_order_rebase gridIndex_equal_rebase gridIndex_lt_corridor gridIndex_encode
  rebase_repeating_row_one rebase_repeating_row_two marked_grid_address)
open DotWilkenBridgeMarkedRebase (Slot)
noncomputable section
set_option maxHeartbeats 1350000

structure RepeatAddr where
  g : GridMark
  r : O

def repeatOK (R : Rows) (a : O) (x : RepeatAddr) : Prop :=
  gridOK a x.g ∧ x.r<kappaVal R a

def repeatOff (R : Rows) (a : O) (x : RepeatAddr) : O :=
  kappaVal R a*gridIndex a x.g+x.r

theorem repeat_off_lt {R : Rows} (hR : presents (·≤2) false R) {a b : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    {x y : RepeatAddr} (Xa : repeatOK R a x) (Xb : repeatOK R b x) (Ya : repeatOK R a y) (Yb : repeatOK R b y) :
    repeatOff R a x<repeatOff R a y ↔ repeatOff R b x<repeatOff R b y := by
  let i := gridIndex a x.g
  let j := gridIndex a y.g
  let I := gridIndex b x.g
  let J := gridIndex b y.g
  let k := kappaVal R a
  let K := kappaVal R b
  have kp : 0<k := (native_kappa_gt_one hR aA ea).pos
  have Kp : 0<K := (native_kappa_gt_one hR bA eb).pos
  change k*i+x.r<k*j+y.r ↔ K*I+x.r<K*J+y.r
  rcases lt_trichotomy i j with L|Q|L
  · exact iff_of_true (DotWilkenBridgeCycleTransport.cell_order kp L Xa.2)
      (DotWilkenBridgeCycleTransport.cell_order Kp ((gridIndex_order_rebase ea eb Xa.1 Xb.1 Ya.1 Yb.1).1 L) Xb.2)
  · have Q' : I=J := (gridIndex_equal_rebase ea eb Xa.1 Xb.1 Ya.1 Yb.1).1 Q
    rw [Q,Q']
    exact (add_lt_add_iff_left _).trans (add_lt_add_iff_left _).symm
  · exact iff_of_false (DotWilkenBridgeCycleTransport.cell_order kp L Ya.2).not_gt
      (DotWilkenBridgeCycleTransport.cell_order Kp ((gridIndex_order_rebase ea eb Ya.1 Yb.1 Xa.1 Xb.1).1 L) Yb.2).not_gt


theorem repeat_off_zero {R : Rows} (hR : presents (·≤2) false R) {a : O}
    (aA : a<A) (ea : (ω:O)^a=a) {x : RepeatAddr} :
    repeatOff R a x=0 ↔ gridIndex a x.g=0 ∧ x.r=0 := by
  have ne := (native_kappa_gt_one hR aA ea).pos.ne'
  unfold repeatOff
  simp [mul_eq_zero,ne]

theorem native_repeating_rebase {R : Rows} (hR : presents (·≤2) false R) {a b ξ ζ : O}
    (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ξa : ξ≤muVal R a) (ζb : ζ≤muVal R b) {x y : RepeatAddr}
    (Xa : repeatOK R a x) (Xb : repeatOK R b x) (Ya : repeatOK R a y) (Yb : repeatOK R b y)
    (xy : repeatOff R a x<repeatOff R a y)
    (aY : nuVal R a ξ+repeatOff R a y∈blockJBar R a ξ)
    (bY : nuVal R b ζ+repeatOff R b y∈blockJBar R b ζ) :
    (R 1 (nuVal R a ξ+repeatOff R a x) (nuVal R a ξ+repeatOff R a y) ↔
      R 1 (nuVal R b ζ+repeatOff R b x) (nuVal R b ζ+repeatOff R b y)) ∧
    (R 2 (nuVal R a ξ+repeatOff R a x) (nuVal R a ξ+repeatOff R a y) ↔
      R 2 (nuVal R b ζ+repeatOff R b x) (nuVal R b ζ+repeatOff R b y)) := by
  have xy' := (repeat_off_lt hR aA bA ea eb Xa Xb Ya Yb).1 xy
  have qa {j : RepeatAddr} (J : repeatOK R a j) : repeatOff R a j/kappaVal R a=gridIndex a j.g ∧
      repeatOff R a j%kappaVal R a=j.r := by
    unfold repeatOff
    exact ⟨(div_rem_unique J.2 rfl).1.symm,(div_rem_unique J.2 rfl).2.symm⟩
  have qb {j : RepeatAddr} (J : repeatOK R b j) : repeatOff R b j/kappaVal R b=gridIndex b j.g ∧
      repeatOff R b j%kappaVal R b=j.r := by
    unfold repeatOff
    exact ⟨(div_rem_unique J.2 rfl).1.symm,(div_rem_unique J.2 rfl).2.symm⟩
  have Ra := native_offset_comparison hR aA ea ξa xy aY
  have Rb := native_offset_comparison hR bA eb ζb xy' bY
  dsimp only at Ra Rb
  rw [(qa Xa).1,(qa Xa).2,(qa Ya).1,(qa Ya).2] at Ra
  rw [(qb Xb).1,(qb Xb).2,(qb Yb).1,(qb Yb).2] at Rb
  have x0 : repeatOff R a x=0 ↔ repeatOff R b x=0 := by
    rw [repeat_off_zero hR aA ea,repeat_off_zero hR bA eb]
    let z : GridMark := ⟨0,.small 0⟩
    have za : gridOK a z := ⟨(admissible_epsilon ea).1.pos,fun e=>Slot.noConfusion e⟩
    have zb : gridOK b z := ⟨(admissible_epsilon eb).1.pos,fun e=>Slot.noConfusion e⟩
    have S := gridIndex_equal_rebase ea eb Xa.1 Xb.1 za zb
    have Q : gridIndex a z=0 := by simp only [z,gridIndex,DotWilkenBridgeMarkedRebase.slot,Nat.cast_zero,mul_zero,zero_add]
    have Q' : gridIndex b z=0 := by simp only [z,gridIndex,DotWilkenBridgeMarkedRebase.slot,Nat.cast_zero,mul_zero,zero_add]
    rw [Q,Q'] at S
    exact and_congr_left' S
  have js := gridIndex_equal_rebase ea eb Xa.1 Xb.1 Ya.1 Yb.1
  have kyA := (lt_kappaVal_iff_kIndex_lt hR aA).1 Ya.2
  have kyB := (lt_kappaVal_iff_kIndex_lt hR bA).1 Yb.2
  have Vr1 := rebase_repeating_row_one ea eb
    (grid_mark_ok Xa.1 (admissible_epsilon ea).1.pos)
    (grid_mark_ok Xb.1 (admissible_epsilon eb).1.pos)
    (grid_mark_ok Ya.1 kyA) (grid_mark_ok Yb.1 kyB)
  simp only [marked_grid_address Xa.1,marked_grid_address Xb.1,
    marked_grid_address Ya.1,marked_grid_address Yb.1,add_zero] at Vr1
  have Vr2 := rebase_repeating_row_two ea eb
    (grid_mark_ok Xa.1 (admissible_epsilon ea).1.pos)
    (grid_mark_ok Xb.1 (admissible_epsilon eb).1.pos)
    (grid_mark_ok Ya.1 (admissible_epsilon ea).1.pos)
    (grid_mark_ok Yb.1 (admissible_epsilon eb).1.pos)
  simp only [marked_grid_address Xa.1,marked_grid_address Xb.1,
    marked_grid_address Ya.1,marked_grid_address Yb.1,add_zero] at Vr2
  rw [Ra.1,Rb.1,Ra.2,Rb.2]
  by_cases z : repeatOff R a x=0
  · simp only [z,x0.1 z,if_pos]; exact ⟨trivial,trivial⟩
  · simp only [z,show ¬repeatOff R b x=0 from fun h=>z (x0.2 h),if_false]
    by_cases rz : x.r=0
    · simp only [rz,if_pos]
      exact ⟨Vr1,and_congr_right' Vr2⟩
    · simp only [rz,if_false]
      exact ⟨and_congr_left' js,and_congr_left' js⟩




theorem repeat_off_encode {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (aA : a<A) (E : (ω:O)^a=a) (X : x<kappaVal R a*(a*ω)) :
    ∃ d : RepeatAddr, repeatOK R a d ∧ repeatOff R a d=x := by
  let k := kappaVal R a
  have kp := (native_kappa_gt_one hR aA E).pos
  have Q : x/k<a*ω := (Ordinal.lt_mul_iff_div_lt kp.ne').1 X
  obtain ⟨m,M,Eq⟩ := gridIndex_encode E Q
  refine ⟨⟨m,x%k⟩,⟨M,Ordinal.mod_lt _ kp.ne'⟩,?_⟩
  change k*gridIndex a m+x%k=x
  rw [Eq,Ordinal.div_add_mod]

theorem repeating_gate_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b ξ ζ : O} (aA : a<A) (bA : b<A) (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    (aμ : ξ<muVal R a) (bμ : ζ<muVal R b)
    {m : GridMark} (Ma : gridOK a m) (Mb : gridOK b m)
    (ga : nuVal R a ξ+kappaVal R a*gridIndex a m=nuVal R a (ξ+1))
    (gb : nuVal R b ζ+kappaVal R b*gridIndex b m=nuVal R b (ζ+1))
    {d : RepeatAddr} (Da : repeatOK R a d) (Db : repeatOK R b d)
    (L : gridIndex a d.g<gridIndex a m) :
    R 1 (nuVal R a ξ+repeatOff R a d) (nuVal R a (ξ+1)) ↔
      R 1 (nuVal R b ζ+repeatOff R b d) (nuVal R b (ζ+1)) := by
  have DL := (gridIndex_order_rebase E F Da.1 Db.1 Ma Mb).1 L
  have A := DotWilkenBridgeFirstPhaseBar.closed_bar_gate hR aA E aμ ga L Da.2
  have B := DotWilkenBridgeFirstPhaseBar.closed_bar_gate hR bA F bμ gb DL Db.2
  have ap := (admissible_epsilon E).1.pos
  have bp := (admissible_epsilon F).1.pos
  have re := rebase_repeating_row_one E F (grid_mark_ok Da.1 ap) (grid_mark_ok Db.1 bp)
    (grid_mark_ok Ma ap) (grid_mark_ok Mb bp)
  simp only [marked_grid_address Da.1,marked_grid_address Db.1,marked_grid_address Ma,
    marked_grid_address Mb,add_zero] at re
  let z : GridMark := ⟨0,.small 0⟩
  have za : gridOK a z := ⟨ap,fun e=>Slot.noConfusion e⟩
  have zb : gridOK b z := ⟨bp,fun e=>Slot.noConfusion e⟩
  have S := gridIndex_equal_rebase E F Da.1 Db.1 za zb
  have Z : gridIndex a z=0 := by
    simp only [z,gridIndex,DotWilkenBridgeMarkedRebase.slot,Nat.cast_zero,mul_zero,zero_add]
  have Z' : gridIndex b z=0 := by
    simp only [z,gridIndex,DotWilkenBridgeMarkedRebase.slot,Nat.cast_zero,mul_zero,zero_add]
  rw [Z,Z'] at S
  simpa only [repeatOff,←add_assoc] using (A.trans ((and_congr_right' (or_congr S re)).trans B.symm))

#print axioms native_repeating_rebase
#print axioms repeat_off_encode
#print axioms repeating_gate_rebase
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeRepeating
