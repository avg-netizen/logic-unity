import LogicUnity.CrossRepo.DotWilkenBridgeMarkedRebase

namespace LogicUnity.CrossRepo.DotWilkenBridgeBarAssembly
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 900000

theorem row_one_crosses_bar_iff_reaches_gate {R : Rows} (hR : presents (·≤2) false R)
    {a ξ x y : O} (aA : a<A) (E : (ω:O)^a=a) (H : ξ<muVal R a)
    (early : x≤nuVal R a (ξ+1)) (t : nuVal R a (ξ+1)≤y) (yL : y≤lhVal a) :
    R 1 x y ↔ R 1 x (nuVal R a (ξ+1)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have N := nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt H)
  have W := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai N.1 N.2.1 N.2.2
  exact ⟨fun r=> (laws hR).between r early t,
    fun r=>(laws hR).trans r ((laws hR).between W.1 t yL)⟩

theorem row_two_never_crosses_bar {R : Rows} (hR : presents (·≤2) false R)
    {a ξ x y : O} (aA : a<A) (E : (ω:O)^a=a) (H : ξ<muVal R a)
    (xG : x<nuVal R a (ξ+1)) (yG : nuVal R a (ξ+1)≤y) :
    ¬R 2 x y := by
  let v := nuVal R a ξ
  let L := lh2 R v
  let k := kappaVal R a
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have eq : nuVal R a (ξ+1)=L+k := nuVal_succ_eq_lh2_add_kappa hR a1 aA ai H
  have Lg : L<nuVal R a (ξ+1) := lh2_lt_nuVal_succ hR a1 aA ai H
  intro rr
  rcases le_or_gt x L with xl|xl
  · exact noRow2Across_lh2_global hR a1 aA ai H.le x xl y (Lg.trans_le yG) rr
  · have D := (nuVal_le_lh2_le_lhVal hR a1 aA ai H.le).2.2
    obtain ⟨q,Q⟩ := D
    let r := x-L
    have xp : 0<r := pos_iff_ne_zero.2 (fun e=>xl.not_ge (Ordinal.sub_eq_zero_iff_le.1 e))
    have xE : L+r=x := Ordinal.add_sub_cancel_of_le xl.le
    have rk : r<k := (add_lt_add_iff_left L).1 (xE.trans_lt (xG.trans_eq eq))
    have rg : R 1 x (nuVal R a (ξ+1)) := (laws hR).between
      (rows2_rows1 hR rr) xG.le yG
    have QQ : L=k*q := Q
    rw [eq,←xE,QQ] at rg
    have P := (smallInterval_recurrence hR a1 aA ai q r k xp rk.le le_rfl).1.1 rg
    exact (kappaVal_spec hR aA).1 r rk P

theorem distinct_bar_pair_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b ξ η ζ θ x y X Y : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ξη : ξ<η) (ζθ : ζ<θ) (ηa : η≤muVal R a) (θb : θ≤muVal R b)
    (xa : x∈blockJBar R a ξ) (ya : y∈blockJBar R a η)
    (xb : X∈blockJBar R b ζ) (yb : Y∈blockJBar R b θ)
    (gate : R 1 x (nuVal R a (ξ+1)) ↔ R 1 X (nuVal R b (ζ+1))) :
    x<y ∧ X<Y ∧ (R 1 x y ↔ R 1 X Y) ∧ (R 2 x y ↔ R 2 X Y) := by
  have aξ := ξη.trans_le ηa
  have bζ := ζθ.trans_le θb
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  obtain ⟨b1,bi⟩ := admissible_epsilon eb
  have ga : nuVal R a (ξ+1)≤y := (nuVal_le_nuVal_iff hR a1 aA ai
    ((Order.add_one_le_of_lt ξη).trans ηa) ηa).2 (Order.add_one_le_of_lt ξη) |>.trans (bar_left ya)
  have gb : nuVal R b (ζ+1)≤Y := (nuVal_le_nuVal_iff hR b1 bA bi
    ((Order.add_one_le_of_lt ζθ).trans θb) θb).2 (Order.add_one_le_of_lt ζθ) |>.trans (bar_left yb)
  have ex : x<nuVal R a (ξ+1) := by
    unfold blockJBar at xa
    rw [if_pos aξ] at xa
    exact xa.2
  have eX : X<nuVal R b (ζ+1) := by
    unfold blockJBar at xb
    rw [if_pos bζ] at xb
    exact xb.2
  have yaL := ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨η,ηa,ya⟩).2
  have ybL := ((mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨θ,θb,yb⟩).2
  exact ⟨ex.trans_le ga,eX.trans_le gb,
    (row_one_crosses_bar_iff_reaches_gate hR aA ea aξ ex.le ga yaL).trans
      (gate.trans (row_one_crosses_bar_iff_reaches_gate hR bA eb bζ eX.le gb ybL).symm),
    iff_of_false (row_two_never_crosses_bar hR aA ea aξ ex ga)
      (row_two_never_crosses_bar hR bA eb bζ eX gb)⟩

#print axioms row_one_crosses_bar_iff_reaches_gate
#print axioms row_two_never_crosses_bar
#print axioms distinct_bar_pair_rebase
end
end LogicUnity.CrossRepo.DotWilkenBridgeBarAssembly
