import LogicUnity.CrossRepo.MixedCore

/-! Lower-depth fundamental children of a transient final marker. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem phase_shift (c : O) : squarePhaseShift c = 0 ∨ squarePhaseShift c = 1 := by
  unfold squarePhaseShift
  split <;> simp

/-- A calibrated prefix determines every positive coefficient of the next
power. The actual higher coordinates are kept throughout the carry. -/
theorem PowerContext.coefficient_phase (hR : presents (· ≤ 1) true R) {d D : ℕ}
    (C : PowerContext (d+1) D) {c : O} (cp : 0 < c) {f g : O → O} (cal : Calibrates f g)
    {start : O} (st : start=0 ∨ start=1)
    (eps : ∀ u i, (ω:O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i)
    (bare : c=1 ∧ C.floor=0 → start=1)
    (base : ∀ {a : O}, (ω:O)^a=a → max c C.floor<a →
      (R 1 a (C.top c a) ↔ a∈Set.range (veblenWith f start))) :
    ∀ {u a : O}, 0<u → (ω:O)^a=a → max c C.floor<a → u≤a →
      (R 1 a (C.top c a+nestedPower a d*u) ↔ coefficientTest (Sd d) f u a) := by
  let Y (v b : O) := C.top c b+nestedPower b d*v
  have seed {b : O} (eb : (ω:O)^b=b) (fb : max c C.floor<b) :
      R 1 b (Y 1 b) ↔ Sd d f b=b := by
    have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
    have E (x : O) : (C.extend 0).top c x=C.top c x := by
      rw [PowerContext.top_extend,mul_zero,add_zero]
    have H := (C.extend 0).carry hR d cp cal st eps
      (fun z=>bare ⟨z.1,F.symm ▸ z.2⟩)
      (fun {x} ex fx=>by simpa only [E] using base ex (F ▸ fx)) eb (F.symm ▸ fb)
    simpa only [Y,mul_one,E] using H
  have step (v : O) (vp : 0<v)
      (bv : ∀ {b : O}, (ω:O)^b=b → max c C.floor<b → v<b →
        (R 1 b (Y v b) ↔ coefficientTest (Sd d) f v b))
      {b : O} (eb : (ω:O)^b=b) (fb : max c C.floor<b) (vb : v<b) :
      R 1 b (Y (v+1) b) ↔ Sd d (Lv (Sd d) f v) b=b := by
    have F : max c (C.extend v).floor=max (max c C.floor) v := by
      rw [PowerContext.floor,max_assoc]
    have E (x : O) : (C.extend v).top c x=Y v x := PowerContext.top_extend C c v x
    have H := (C.extend v).carry hR d cp (calibrationG (good_all d) cal v).1 (phase_shift v)
      (relative_coefficient_stage_eps (good_all d) cal v)
      (fun z=>(vp.not_ge ((le_max_right C.floor v).trans_eq z.2)).elim)
      (fun {x} ex fx=>by
        rw [F,max_lt_iff] at fx
        exact (E x) ▸ ((bv ex fx.1 fx.2).trans (relative_coefficient_range (good_all d) cal v x)))
      eb (F.symm ▸ max_lt fb vb)
    simpa only [E,Y,mul_add,mul_one,add_assoc] using H
  intro u a up ea fa ua
  exact ordinal_coefficient_chart hR (good_all d) cal (floor:=max c C.floor) (Y:=Y)
    (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb d)))
    (fun eb _ _ _=>(C.top_lower eb cp).trans le_self_add) seed (fun {v}=>step v) u up a ea fa ua

private theorem source_omega_range (hR : presents (· ≤ 1) true R) {D : ℕ}
    (C : PowerContext 0 D) {c : O} (cp : 0 < c) {f g : O → O} (cal : Calibrates f g)
    {start : O} (st : start=0 ∨ start=1)
    (eps : ∀ u i, (ω:O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i)
    (bare : c=1 ∧ C.floor=0 → start=1)
    (base : ∀ {a : O}, (ω:O)^a=a → max c C.floor<a →
      (R 1 a (C.top c a) ↔ a∈Set.range (veblenWith f start)))
    {a : O} (ea : (ω:O)^a=a) (fa : max c C.floor<a) :
    R 1 a (C.top c a+a*ω) ↔ a∈Set.range (veblenWith f ω) := by
  by_cases room : 1<c ∨ C.floor≠0
  · have H := (C.source_chart hR cp room).phase hR cal.normal st eps
      (fun {b} eb fb=>by simpa only [PowerContext.sourceTop,mul_zero,add_zero] using base eb fb)
      ω a ea fa (omega_lt_of_epsilon ea).le
    rcases st with h | h <;>
      simpa only [PowerContext.sourceTop,h,zero_add,one_add_of_omega0_le (le_rfl : (ω:O)≤ω)] using H
  · have c1 : c=1 := le_antisymm (le_of_not_gt (fun hc=>room (Or.inl hc)))
      (Order.one_le_iff_pos.mpr cp)
    have C0 : C.floor=0 := by by_contra h; exact room (Or.inr h)
    have st1 := bare ⟨c1,C0⟩
    subst c
    subst start
    have E (b : O) : C.top 1 b=nestedPower b D := by
      simp only [PowerContext.top,mul_one,C.prefix_eq_zero C0,add_zero]
    have seed {b : O} (eb : (ω:O)^b=b) :
        R 1 b (nestedWeightTop D 1 1 b) ↔ b∈Set.range (veblenWith f 1) := by
      have floor : max (1:O) C.floor<b := by
        rw [C0,max_eq_left zero_le]
        exact one_lt_omega0.trans (omega_lt_of_epsilon eb)
      have H := base eb floor
      rw [E] at H
      have edge := (presented_epsilon_power_row_iff hR eb D (c:=nestedPower b D+b)).mpr ⟨le_self_add,le_rfl⟩
      simp only [nestedWeightTop,Nat.cast_one,mul_one]
      exact ⟨fun r=>H.mp (rowOne_between hR le_rfl (epsilon_lt_nestedPower eb D).le le_self_add r),
        fun r=>rowOne_transitive hR le_rfl (H.mpr r) edge⟩
    simpa only [E,nestedWeightTop,Nat.cast_one,mul_one] using
      first_weight_phase_iff hR D cal.normal (fun {b}=>cal.epsilon b) seed ω omega0_pos a ea
        (omega_lt_of_epsilon ea).le

private noncomputable def omegaTailEnumeration (d : ℕ) (f : O → O) : O → O :=
  match d with
  | 0 => veblenWith f ω
  | d+1 => Lv (Sd d) f ω

private theorem omegaTailEnumeration_normal (d : ℕ) {f g : O → O} (cal : Calibrates f g) :
    IsNormal (omegaTailEnumeration d f) := by
  cases d with
  | zero => exact isNormal_veblenWith cal.normal ω
  | succ d => exact (calibrationG (good_all d) cal ω).1.normal

private theorem omegaTailEnumeration_value (d : ℕ) {f g : O → O} (cal : Calibrates f g) :
    B (d+1) g 0 = omegaTailEnumeration d f 0 := by
  cases d with
  | zero => exact push_zero cal
  | succ d => exact Tx_zero (good_all d) cal

private theorem context_omega_tail (hR : presents (· ≤ 1) true R) {d D : ℕ}
    (C : PowerContext d D) {c : O} (cp : 0 < c) {f g : O → O} (cal : Calibrates f g)
    {start : O} (st : start=0 ∨ start=1)
    (eps : ∀ u i, (ω:O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i)
    (bare : c=1 ∧ C.floor=0 → start=1)
    (base : ∀ {a : O}, (ω:O)^a=a → max c C.floor<a →
      (R 1 a (C.top c a) ↔ a∈Set.range (veblenWith f start)))
    {a : O} (ea : (ω:O)^a=a) (fa : max c C.floor<a) :
    R 1 a (C.top c a+a^((d+1:ℕ):O)*ω) ↔ a∈Set.range (omegaTailEnumeration d f) := by
  cases d with
  | zero =>
    simpa only [Nat.zero_add,Nat.cast_one,opow_one,omegaTailEnumeration] using
      source_omega_range hR C cp cal st eps bare base ea fa
  | succ d =>
    have H := C.coefficient_phase hR cp cal st eps bare base omega0_pos ea fa (omega_lt_of_epsilon ea).le
    simpa only [nestedPower,coefficientTest,if_pos isSuccLimit_omega0,omegaTailEnumeration] using H

private theorem shape_small (es : List ℕ) {a : O} (ea : (ω:O)^a=a) : shapeOrd es<a :=
  (LogicUnity.Lanes.OpusA.shapeOrd_lt es).trans
    (((isNormal_opow one_lt_omega0).strictMono (omega_lt_of_epsilon ea)).trans_eq ea)

private theorem iterate_calibrates (d : ℕ) {f g : O → O} (cal : Calibrates f g) (k : ℕ) :
    Calibrates ((Sd d)^[k] f) ((B (d+1))^[k] g) := by
  induction k with
  | zero => exact cal
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (good_all d).cal ih

/-- Apply the lower bare-marker operators to the literal incoming forest. -/
noncomputable def depthChildValue (d : ℕ) (es : List ℕ) (k : ℕ) : O :=
  ((B (d+1))^[k] (it (B (d+2)) (shapeOrd es) (action 0))) 0

private theorem depth_child_working (d : ℕ) (es : List ℕ) (k : ℕ) :
    depthChildValue d es (k+1) =
      B (d+1) ((B (d+1))^[k] (wrkG (B (d+2)) (action 0) (shapeOrd es))) 0 := by
  let g := it (B (d+2)) (shapeOrd es) (action 0)
  have v : B (d+1) g = B (d+1) (wrkG (B (d+2)) (action 0) (shapeOrd es)) := by
    unfold wrkG
    split
    · exact ((good_all d).delta (it_exp (raises_B _) (calibrates 0).expansive _)).symm
    · rfl
  let G := wrkG (B (d+2)) (action 0) (shapeOrd es)
  change ((B (d+1))^[k+1] g) 0 = B (d+1) ((B (d+1))^[k] G) 0
  calc
    ((B (d+1))^[k+1] g) 0 = ((B (d+1))^[k] (B (d+1) g)) 0 := by
      rw [Function.iterate_succ_apply]
    _ = ((B (d+1))^[k] (B (d+1) G)) 0 := by rw [v]
    _ = B (d+1) ((B (d+1))^[k] G) 0 := by
      rw [←Function.iterate_succ_apply (B (d+1)) k G,Function.iterate_succ_apply']

private theorem depth_child_epsilon (d : ℕ) (es : List ℕ) (k : ℕ) :
    (ω:O)^(depthChildValue d es (k+1))=depthChildValue d es (k+1) := by
  rw [depth_child_working]
  have cal := iterate_calibrates d ((calibrationG (good_all (d+1)) (calibrates 0) (shapeOrd es)).1) k
  exact cal.epsilon _ ((good_all d).fixT cal 0)

/-- The exact original minimum after a positive number of lower bare markers.
Here the incoming markers have depth `d+2` and the copied markers depth `d+1`. -/
theorem original_depth_child_minimum (hR : presents (· ≤ 1) true R)
    (d : ℕ) (es : List ℕ) (k : ℕ) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a
      (nestedPower a (d+1)*shapeOrd es+nestedPower a d*(k:O)+a^((d+1:ℕ):O)*ω)}
      (depthChildValue d es (k+1)) := by
  by_cases empty : es=[]
  · subst es
    have shape (j : ℕ) : shapeOrd (List.replicate j 0)=(j:O) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ',shapeOrd_append,ih,Nat.cast_zero,opow_zero,Nat.cast_succ]
    have finite (j : ℕ) : it (B (d+1)) (j:O) (action 0)=(B (d+1))^[j] (action 0) := by
      induction j with
      | zero => exact iter_zero _ _
      | succ j ih => rw [Nat.cast_succ,iter_succ,ih,Function.iterate_succ_apply']
    have least := (mixed_open_forced hR le_rfl d (List.replicate (k+1) 0) (by simp)).2.1
    rw [shape,mixedOpenValue,finite] at least
    simpa only [PowerTarget.sources,Nat.cast_succ,mixedTarget_succ,depthChildValue,shapeOrd,mul_zero,
      zero_add,iter_zero] using least
  let c := shapeOrd es
  have cp : 0<c := LogicUnity.Lanes.OpusA.shapeOrd_pos es empty
  let P := PowerContext.hole (d+1)
  let C := P.extend (k:O)
  let f := Lv (Sd (d+1)) (scale 0) c
  let g := wrkG (B (d+2)) (action 0) c
  let F := (Sd d)^[k] f
  let G := (B (d+1))^[k] g
  have cal : Calibrates f g := (calibrationG (good_all (d+1)) (calibrates 0) c).1
  have cal' : Calibrates F G := iterate_calibrates d cal k
  have floor : C.floor=(k:O) := by simp [C,P,PowerContext.floor]
  have top (a : O) : C.top c a=nestedPower a (d+1)*c+nestedPower a d*(k:O) := by
    simp [C,P,PowerContext.top,PowerContext.prefix]
  have pFloor : max c P.floor=c := by simp [P,PowerContext.floor]
  have pTop (a : O) : P.top c a=nestedPower a (d+1)*c := by
    simp [P,PowerContext.top,PowerContext.prefix]
  have initial {a : O} (ea : (ω:O)^a=a) (fa : max c P.floor<a) :
      R 1 a (P.top c a) ↔ a∈Set.range (veblenWith f (squarePhaseShift c)) := by
    rw [pFloor] at fa
    rw [pTop,original_all_ordinal_power_coefficients hR (d+1) ea cp fa.le]
    exact relative_coefficient_range (good_all (d+1)) (calibrates 0) c a
  have initialBare (h : c=1 ∧ P.floor=0) : squarePhaseShift c=1 := by
    rw [h.1,squarePhaseShift,if_neg (by
      intro lim
      exact (Ordinal.one_lt_of_isSuccLimit lim).false)]
  let start : O := if k=0 then squarePhaseShift c else 1
  have st : start=0 ∨ start=1 := by
    by_cases h : k=0
    · simpa only [start,if_pos h] using phase_shift c
    · exact Or.inr (if_neg h)
  have eps (u i : O) : (ω:O)^(veblenWith F (start+u) i)=veblenWith F (start+u) i := by
    by_cases h : k=0
    · rw [show F=f by simp [F,h],show start=squarePhaseShift c from if_pos h]
      exact relative_coefficient_stage_eps (good_all (d+1)) (calibrates 0) c u i
    · have pos : 0<start+u := by rw [show start=1 from if_neg h]; exact zero_lt_one.trans_le le_self_add
      apply cal'.epsilon
      have H := veblenWith_veblenWith_of_lt cal'.normal pos i
      rwa [veblenWith_zero] at H
  have base {a : O} (ea : (ω:O)^a=a) (fa : max c C.floor<a) :
      R 1 a (C.top c a) ↔ a∈Set.range (veblenWith F start) := by
    rw [floor,max_lt_iff] at fa
    have pfa : max c P.floor<a := pFloor.symm ▸ fa.1
    by_cases h : k=0
    · rw [top,h,Nat.cast_zero,mul_zero,add_zero,←pTop,
        show F=f by simp [F,h],show start=squarePhaseShift c from if_pos h]
      exact initial ea pfa
    · have H := P.coefficient_phase hR cp cal (phase_shift c)
        (relative_coefficient_stage_eps (good_all (d+1)) (calibrates 0) c) initialBare initial
        (show (0:O)<(k:O) by exact_mod_cast Nat.pos_of_ne_zero h) ea pfa fa.2.le
      rw [pTop,coefficientTest,if_neg (not_isSuccLimit_natCast k),Lv_nat] at H
      rw [top,show start=1 from if_neg h,veblenWith_one cal'.normal,mem_range_deriv cal'.normal]
      exact H
  have range {a : O} (ea : (ω:O)^a=a) :
      R 1 a (nestedPower a (d+1)*c+nestedPower a d*(k:O)+a^((d+1:ℕ):O)*ω) ↔
        a∈Set.range (omegaTailEnumeration d F) := by
    rw [←top]
    refine context_omega_tail hR C cp cal' st eps ?_ base ea ?_
    · intro h
      by_cases hk : k=0
      · exact (if_pos hk).trans (initialBare ⟨h.1,rfl⟩)
      · exact if_neg hk
    · rw [floor]
      exact max_lt (shape_small es ea) ((natCast_lt_omega0 k).trans (omega_lt_of_epsilon ea))
  have value : depthChildValue d es (k+1) = omegaTailEnumeration d F 0 :=
    (depth_child_working d es k).trans (omegaTailEnumeration_value d cal')
  refine ⟨⟨depth_child_epsilon d es k, (range (depth_child_epsilon d es k)).mpr ⟨0,value.symm⟩⟩,?_⟩
  rintro a ⟨ea,reach⟩
  obtain ⟨i,rfl⟩ := (range ea).mp reach
  rw [value]
  exact (omegaTailEnumeration_normal d cal').monotone zero_le

private theorem depth_child_rank (d : ℕ) (es : List ℕ) (k : ℕ) :
    HasRankRaw (atUnit .nil .nil (markerSeq (d+1) (k+1) (highMarkersD (d+1) es .nil))).rows
      (depthChildValue d es (k+1)) := by
  have H := raw_markerSeq .nil .nil (highMarkersD (d+1) es .nil) (d+1) (k+1)
  rw [highD_op] at H
  change HasRankRaw _ ((0:O)+ω^ω^(depthChildValue d es (k+1))) at H
  simpa only [zero_add,depth_child_epsilon] using H

/-- The exact fundamental child of the literal transient image and its
least source in the original additive row, including index zero. -/
theorem original_mixed_depth_fundamental (hR : presents (· ≤ 1) true R)
    (d : ℕ) (es : List ℕ) (m : ℕ) :
    let k := 2^m
    let l := highMarkersD (d+1) es .nil
    let q := (atUnit .nil .nil (.mark l (.node (bare (d+1)) .nil))).rows
    let child := (atUnit .nil .nil (markerSeq (d+1) k l)).rows
    Raw.E q m = some child ∧ HasRankRaw child (depthChildValue d es k) ∧
      IsLeast {a : O | (ω:O)^a=a ∧ R 1 a
        (nestedPower a (d+1)*shapeOrd es+nestedPower a d*((k-1:ℕ):O)+a^((d+1:ℕ):O)*ω)}
        (depthChildValue d es k) := by
  dsimp only
  have k : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
  have step := (flat_to_markerSeq .nil (highMarkersD (d+1) es .nil) (d+1)).2.2.2 m
  refine ⟨step, ?_, ?_⟩
  · simpa only [k] using depth_child_rank d es (2^m-1)
  · simpa only [k] using original_depth_child_minimum hR d es (2^m-1)

/-- Positive child ranks exhaust the rank of the original transient row. -/
theorem mixed_depth_fundamental_sup (hR : presents (· ≤ 1) true R) (d : ℕ) (es : List ℕ) :
    (⨆ m : ℕ, depthChildValue d es (2^(m+1)))=mixedOpenValue (d+1) (shapeOrd es+1) := by
  obtain ⟨_,_,lim,step,_,rank,_⟩ := mixed_transient_forced hR le_rfl (d+1) es
  exact hasRankRaw_unique (.lim _ _ lim (fun m=>step (m+1))
    (fun m=>(original_mixed_depth_fundamental hR d es (m+1)).2.1)) rank

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.coefficient_phase
#print axioms LogicUnity.CrossRepo.original_depth_child_minimum
#print axioms LogicUnity.CrossRepo.original_mixed_depth_fundamental
#print axioms LogicUnity.CrossRepo.mixed_depth_fundamental_sup
