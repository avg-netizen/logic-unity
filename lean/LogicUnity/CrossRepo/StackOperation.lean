import LogicUnity.CrossRepo.DepthOperation

/-! Literal fundamental steps with finite stacks of retained marker depths. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- Finite bare-marker blocks below a leading list of mixed heights. The
indices are the current power and the power of the leading block. -/
inductive DepthStack : ℕ → ℕ → Type
  | hole (D : ℕ) : DepthStack D D
  | extend {d D : ℕ} (s : DepthStack (d+1) D) (k : ℕ) : DepthStack d D

namespace DepthStack

noncomputable def context : {d D : ℕ} → DepthStack d D → PowerContext d D
  | _, _, .hole D => .hole D
  | _, _, .extend s k => s.context.extend (k:O)

def forest : {d D : ℕ} → DepthStack d D → List ℕ → Forest
  | _, _, .hole D, es => highMarkersD D es .nil
  | d, _, .extend s k, es => markerSeq (d+1) k (s.forest es)

/-- The literal rows add one final bare marker to the retained forest. -/
def pattern {d D : ℕ} (s : DepthStack d D) (es : List ℕ) : Pat :=
  (atUnit .nil .nil (.mark (s.forest es) (bare (d+1)))).rows

noncomputable def value {d D : ℕ} (s : DepthStack d D) (es : List ℕ) : O :=
  B (d+1) (s.forest es).eval.op 0

noncomputable def target {d D : ℕ} (s : DepthStack d D) (es : List ℕ) (a : O) : O :=
  s.context.top (shapeOrd es) a+a^((d+1:ℕ):O)*ω

theorem floor_lt_omega {d D : ℕ} (s : DepthStack d D) : s.context.floor<ω := by
  induction s with
  | hole => exact omega0_pos
  | extend s k ih => exact max_lt ih (natCast_lt_omega0 k)

/-- Total number of bare markers below the leading mixed block. -/
def bareCount : {d D : ℕ} → DepthStack d D → ℕ
  | _, _, .hole _ => 0
  | _, _, .extend s k => s.bareCount+k

theorem bareCount_eq_zero {d D : ℕ} (s : DepthStack d D) :
    s.bareCount=0 ↔ s.context.floor=0 := by
  induction s with
  | hole => simp [bareCount,context,PowerContext.floor]
  | extend s k ih =>
    simp only [bareCount,context,PowerContext.floor,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨h,rfl⟩
      simp [h]
    · intro h
      exact ⟨le_antisymm ((le_max_left _ _).trans_eq h) zero_le,
        Nat.cast_eq_zero.mp (le_antisymm ((le_max_right _ _).trans_eq h) zero_le)⟩

structure CalibratedPrefix (R : Rows) {d D : ℕ} (s : DepthStack d D) (es : List ℕ) where
  f : O → O
  g : O → O
  start : O
  cal : Calibrates f g
  shift : start=0 ∨ start=1
  eps : ∀ u i, (ω:O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i
  bare : shapeOrd es=1 ∧ s.context.floor=0 → start=1
  phase : ∀ {a : O}, (ω:O)^a=a → max (shapeOrd es) s.context.floor<a →
    (R 1 a (s.context.top (shapeOrd es) a) ↔ a∈Set.range (veblenWith f start))
  absorb : ∀ j : ℕ, B (j+1) (s.forest es).eval.op = B (j+1) g
  settled : s.context.floor ≠ 0 → start = 1 ∧ (s.forest es).eval.op = g

private theorem iterate_calibration (d k : ℕ) {f g : O → O} (cal : Calibrates f g) :
    Calibrates ((Sd d)^[k] f) ((B (d+1))^[k] g) := by
  induction k with
  | zero => exact cal
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (good_all d).cal ih

noncomputable def calibratedPrefix (hR : presents (· ≤ 1) true R)
    {d D : ℕ} (s : DepthStack d D) (es : List ℕ) (cp : 0<shapeOrd es) :
    CalibratedPrefix R s es := by
  let c := shapeOrd es
  induction s with
  | hole d =>
    let f := Lv (Sd d) (scale 0) c
    let g := wrkG (B (d+1)) (action 0) c
    let cal := (calibrationG (good_all d) (calibrates 0) c).1
    refine ⟨f,g,squarePhaseShift c,cal,?_,?_,?_,?_,?_,fun h => (h rfl).elim⟩
    · unfold squarePhaseShift
      split <;> simp
    · exact relative_coefficient_stage_eps (good_all d) (calibrates 0) c
    · intro h
      rw [show c=1 from h.1,squarePhaseShift,if_neg (by
        intro lim
        exact (Ordinal.one_lt_of_isSuccLimit lim).false)]
    · intro a ea fa
      change max c 0<a at fa
      have ca := (le_max_left c 0).trans_lt fa
      change R 1 a (nestedPower a d*c+0) ↔ _
      rw [add_zero,original_all_ordinal_power_coefficients hR d ea cp ca.le]
      exact relative_coefficient_range (good_all d) (calibrates 0) c a
    · intro j
      change B (j+1) ((highMarkersD d es .nil).eval.op)=B (j+1) g
      rw [highD_op]
      change B (j+1) (it (B (d+1)) c (action 0))=B (j+1) (wrkG (B (d+1)) (action 0) c)
      unfold wrkG
      split
      · exact ((good_all j).delta (it_exp (raises_B _) (calibrates 0).expansive _)).symm
      · rfl
  | @extend d D s k p =>
    obtain rfl|k := k
    · refine ⟨p.f,p.g,p.start,p.cal,p.shift,p.eps,?_,?_,p.absorb,?_⟩
      · simpa only [context,PowerContext.floor,Nat.cast_zero,max_eq_left zero_le] using p.bare
      · simpa only [context,PowerContext.floor,Nat.cast_zero,max_eq_left zero_le,
          PowerContext.top_extend,mul_zero,add_zero] using @p.phase
      · change max s.context.floor ((0:ℕ):O) ≠ 0 → p.start=1 ∧ (s.forest es).eval.op=p.g
        simpa only [Nat.cast_zero,max_eq_left zero_le] using p.settled
    · let f := (Sd d)^[k+1] p.f
      let g := (B (d+1))^[k+1] p.g
      have cal : Calibrates f g := iterate_calibration d (k+1) p.cal
      have working : ((markerSeq (d+1) (k+1) (s.forest es)).eval.op) = g := by
        rw [markerSeq_op,show g=(B (d+1))^[k+1] p.g from rfl]
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,p.absorb d]
      refine ⟨f,g,1,cal,Or.inr rfl,?_,fun _=>rfl,?_,?_,fun _ => ⟨rfl,working⟩⟩
      · intro u i
        apply cal.epsilon
        have pos : (0:O)<1+u := zero_lt_one.trans_le le_self_add
        have H := veblenWith_veblenWith_of_lt cal.normal pos i
        rwa [veblenWith_zero] at H
      · intro a ea fa
        change max c (max s.context.floor ((k+1:ℕ):O))<a at fa
        rw [←max_assoc,max_lt_iff] at fa
        have kp : (0:O)<((k+1:ℕ):O) := by exact_mod_cast Nat.succ_pos k
        have H := s.context.coefficient_phase hR cp p.cal p.shift p.eps p.bare p.phase kp ea fa.1 fa.2.le
        rw [coefficientTest,if_neg (not_isSuccLimit_natCast (k+1)),Lv_nat] at H
        rw [context,PowerContext.top_extend,veblenWith_one cal.normal,mem_range_deriv cal.normal]
        exact H
      · intro j
        exact congrArg (B (j+1)) working

private theorem value_eq_omegaTail (hR : presents (· ≤ 1) true R)
    {d D : ℕ} (s : DepthStack d D) (es : List ℕ) (cp : 0<shapeOrd es) :
    s.value es=omegaTailEnumeration d (calibratedPrefix hR s es cp).f 0 := by
  let p := calibratedPrefix hR s es cp
  change B (d+1) (s.forest es).eval.op 0=omegaTailEnumeration d p.f 0
  rw [p.absorb d]
  exact omegaTailEnumeration_value d p.cal

/-- After any finite sequence of retained depths, the final bare marker
has the least epsilon source reaching the retained polynomial and its omega tail. -/
theorem minimum (hR : presents (· ≤ 1) true R) {d D : ℕ} (s : DepthStack d D)
    (es : List ℕ) (hne : es≠[]) :
    IsLeast (PowerTarget.sources R (s.target es)) (s.value es) := by
  have cp := LogicUnity.Lanes.OpusA.shapeOrd_pos es hne
  let p := calibratedPrefix hR s es cp
  have range {a : O} (ea : (ω:O)^a=a) :
      R 1 a (s.target es a) ↔ a∈Set.range (omegaTailEnumeration d p.f) := by
    have es_lt : shapeOrd es<a := (LogicUnity.Lanes.OpusA.shapeOrd_lt es).trans
      (((isNormal_opow one_lt_omega0).strictMono (omega_lt_of_epsilon ea)).trans_eq ea)
    exact s.context.omega_tail hR cp p.cal p.shift p.eps p.bare p.phase ea
      (max_lt es_lt (s.floor_lt_omega.trans (omega_lt_of_epsilon ea)))
  have v := value_eq_omegaTail hR s es cp
  have eps : (ω:O)^(s.value es)=s.value es := by
    have fix := (good_all d).fixT p.cal 0
    unfold value
    rw [p.absorb d]
    exact p.cal.epsilon _ fix
  refine ⟨⟨eps,(range eps).mpr ⟨0,v.symm⟩⟩,?_⟩
  rintro a ⟨ea,reach⟩
  obtain ⟨i,rfl⟩ := (range ea).mp reach
  rw [v]
  exact (omegaTailEnumeration_normal d p.cal).monotone zero_le

/-- The least reflection source is the rank of the literal rows. -/
theorem rank (hR : presents (· ≤ 1) true R) {d D : ℕ} (s : DepthStack d D)
    (es : List ℕ) (hne : es≠[]) : HasRankRaw (s.pattern es) (s.value es) := by
  have H := raw_markerSeq .nil .nil (s.forest es) (d+1) 1
  have eps : (ω:O)^(s.value es)=s.value es := (s.minimum hR es hne).1.1
  rw [Function.iterate_one] at H
  change HasRankRaw (s.pattern es) ((0:O)+ω^ω^(s.value es)) at H
  simpa only [zero_add,eps] using H

/-- Normalize the last marker and take its literal fundamental child.
An additional retained depth has exactly `2^m-1` preceding markers. -/
theorem fundamental (hR : presents (· ≤ 1) true R) {d D : ℕ} (s : DepthStack (d+1) D)
    (es : List ℕ) (hne : es≠[]) (m : ℕ) :
    let q := (atUnit .nil .nil (.mark (s.forest es) (.node (bare (d+1)) .nil))).rows
    let t := s.extend (2^m-1)
    Raw.M (s.pattern es) = some q ∧ Raw.case q = .limit ∧ Raw.E q m = some (t.pattern es) ∧
      HasRankRaw (t.pattern es) (t.value es) ∧
      IsLeast (PowerTarget.sources R (t.target es)) (t.value es) := by
  dsimp only
  obtain ⟨_, hm, hlim, he⟩ := flat_to_markerSeq .nil (s.forest es) (d+1)
  have count : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
  have child : (s.extend (2^m-1)).pattern es =
      (atUnit .nil .nil (markerSeq (d+1) (2^m) (s.forest es))).rows := by
    rw [←count]
    change (atUnit .nil .nil (.mark (markerSeq (d+1) (2^m-1) (s.forest es)) (bare (d+1)))).rows = _
    unfold markerSeq
    rw [Term.rep_succ]
  exact ⟨hm,hlim,child ▸ he m,(s.extend _).rank hR es hne,(s.extend _).minimum hR es hne⟩

/-- The positive-index least sources of the children exhaust the parent's rank
at every positive depth drop. -/
theorem fundamental_sup (hR : presents (· ≤ 1) true R) {d D : ℕ}
    (s : DepthStack (d+1) D) (es : List ℕ) (hne : es≠[]) :
    (⨆ m : ℕ, (s.extend (2^(m+1)-1)).value es) = s.value es := by
  let q := (atUnit .nil .nil (.mark (s.forest es) (.node (bare (d+1)) .nil))).rows
  have step (m : ℕ) := s.fundamental hR es hne m
  have hq : HasRankRaw q (⨆ m : ℕ, (s.extend (2^(m+1)-1)).value es) :=
    .lim _ _ (step 0).2.1 (fun m=>(step (m+1)).2.2.1) (fun m=>(step (m+1)).2.2.2.1)
  have hc : Raw.case (s.pattern es) = .M := (flat_to_markerSeq .nil (s.forest es) (d+1)).1
  exact hasRankRaw_unique (.trans hc (step 0).1 hq) (s.rank hR es hne)

end DepthStack
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.DepthStack.floor_lt_omega
#print axioms LogicUnity.CrossRepo.DepthStack.minimum
#print axioms LogicUnity.CrossRepo.DepthStack.rank
#print axioms LogicUnity.CrossRepo.DepthStack.fundamental
#print axioms LogicUnity.CrossRepo.DepthStack.fundamental_sup
