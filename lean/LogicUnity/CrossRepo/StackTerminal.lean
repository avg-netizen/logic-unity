import LogicUnity.CrossRepo.StackOperation
import LogicUnity.CrossRepo.TerminalTranslation

/-! The bottom literal step of a finite retained-depth stack. -/
namespace LogicUnity.CrossRepo
namespace DepthStack

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {D : ℕ}

private theorem forest_of_floor_zero {d : ℕ} (s : DepthStack d D) (es : List ℕ)
    (h : s.context.floor=0) : s.forest es=highMarkersD D es .nil := by
  induction s with
  | hole => rfl
  | extend s k ih =>
    obtain ⟨p,rfl⟩ := Nat.add_eq_zero_iff.mp ((bareCount_eq_zero _).mpr h)
    exact ih ((bareCount_eq_zero s).mp p)

/-- Close the last ordinary marker and leave all earlier markers in place. -/
def closedPattern (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) : Pat :=
  (atUnit .nil .nil (.node (markerSeq 0 x (s.forest es)) .nil)).rows

noncomputable def closedValue (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) : O :=
  ω^ω^(Hier (MH (s.forest es).eval.op (x:O)) 1 0)

/-- Original row-one endpoint for the closed pattern. The total shape
detects the empty prefix and the single bare marker even when the
leading levels of the stack are empty. -/
noncomputable def closedTarget (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) (a : O) : O :=
  let c := shapeOrd es
  let top := s.context.top c a
  if c+(s.bareCount:O)=0 then a*((x+2:ℕ):O)
  else if c+(s.bareCount:O)=1 then top+a*((x+1:ℕ):O)
  else if IsSuccLimit c ∧ s.context.floor=0 ∧ x=0 then top+scaleTail c+1
  else top+a*(x:O)

theorem closed_rank (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) :
    HasRankRaw (s.closedPattern es x) (s.closedValue es x) := by
  have H := (atUnit .nil .nil (.node (markerSeq 0 x (s.forest es)) .nil)).rank
  rw [atUnit_val] at H
  change HasRankRaw (s.closedPattern es x)
    ((0:O)+ω^ω^(Hier ((markerSeq 0 x (s.forest es)).eval.op) (ω^(0:O)) 0)) at H
  simpa only [zero_add,markerSeq_op,opow_zero,B_zero_iter,closedValue] using H

theorem closedValue_of_floor_zero (s : DepthStack 0 D) (es : List ℕ) (x : ℕ)
    (h : s.context.floor=0) :
    s.closedValue es x = terminalValue D (shapeOrd es) x := by
  apply hasRankRaw_unique (s.closed_rank es x)
  simpa only [closedPattern,forest_of_floor_zero s es h,closedRowsD] using raw_closed_mixed D es x

theorem closedTarget_of_floor_zero (s : DepthStack 0 D) (es : List ℕ) (x : ℕ)
    (h : s.context.floor=0) :
    s.closedTarget es x = terminalTarget D (shapeOrd es) x := by
  funext a
  simp only [closedTarget,terminalTarget,PowerContext.top,s.context.prefix_eq_zero h,add_zero,
    (s.bareCount_eq_zero).mpr h,Nat.cast_zero,h,true_and]
  split_ifs <;> simp_all

private theorem closed_minimum_of_floor_ne_zero (hR : presents (· ≤ 1) true R)
    (s : DepthStack 0 D) (es : List ℕ) (hne : es ≠ []) (x : ℕ) (h : s.context.floor ≠ 0) :
    IsLeast (PowerTarget.sources R (s.closedTarget es x)) (s.closedValue es x) := by
  let c := shapeOrd es
  have cp : 0<c := LogicUnity.Lanes.OpusA.shapeOrd_pos es hne
  let p := calibratedPrefix hR s es cp
  obtain ⟨ps,pg⟩ := p.settled h
  have value_eq : s.closedValue es x = veblenWith p.f (1+(x:O)) 0 := by
    rw [closedValue,pg]
    exact LogicUnity.Lanes.AstraA5.calibrated_tail p.cal x
  have count : (1:O) ≤ (s.bareCount:O) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun z => h ((s.bareCount_eq_zero).mp z))
  have room : 1 < c+(s.bareCount:O) :=
    (lt_add_one (1:O)).trans_le (add_le_add (Order.one_le_iff_pos.mpr cp) count)
  have target_eq (a : O) : s.closedTarget es x a = s.context.top c a+a*(x:O) := by
    simp only [closedTarget,← show c = shapeOrd es from rfl,if_neg (zero_lt_one.trans room).ne',
      if_neg room.ne',h,false_and,and_false,if_false]
  have range {a : O} (ea : (ω:O)^a=a) :
      R 1 a (s.closedTarget es x a) ↔ a ∈ Set.range (veblenWith p.f (1+(x:O))) := by
    have large := omega_lt_of_epsilon ea
    have es_lt : c<a := (LogicUnity.Lanes.OpusA.shapeOrd_lt es).trans
      (((isNormal_opow one_lt_omega0).strictMono large).trans_eq ea)
    have H := (s.context.source_chart hR cp (Or.inr h)).phase hR p.cal.normal p.shift p.eps
      (fun {b} eb fb => by simpa only [PowerContext.sourceTop,mul_zero,add_zero] using p.phase eb fb)
      (x:O) a ea (max_lt es_lt (s.floor_lt_omega.trans large))
      ((natCast_lt_omega0 x).trans large).le
    simpa only [target_eq,PowerContext.sourceTop,ps] using H
  have eps : (ω:O)^(s.closedValue es x)=s.closedValue es x := by
    rw [value_eq,←ps]
    exact p.eps (x:O) 0
  refine ⟨⟨eps,(range eps).mpr ⟨0,value_eq.symm⟩⟩,?_⟩
  rintro a ⟨ea,reach⟩
  obtain ⟨i,rfl⟩ := (range ea).mp reach
  rw [value_eq]
  exact (isNormal_veblenWith p.cal.normal _).monotone zero_le

/-- The literal closed rank is the least original row-one source. -/
theorem closed_minimum (hR : presents (· ≤ 1) true R)
    (s : DepthStack 0 D) (es : List ℕ) (hne : es ≠ []) (x : ℕ) :
    IsLeast (PowerTarget.sources R (s.closedTarget es x)) (s.closedValue es x) := by
  by_cases h : s.context.floor=0
  · rw [s.closedTarget_of_floor_zero es x h,s.closedValue_of_floor_zero es x h]
    exact (closed_mixed_forced hR le_rfl D es x).1
  · exact s.closed_minimum_of_floor_ne_zero hR es hne x h

/-- From marker depth one, M exposes the limit, E forms the finite
block, and the last ordinary marker closes by another literal M. -/
theorem terminal_fundamental (s : DepthStack 0 D) (es : List ℕ) (m : ℕ) :
    let q := (atUnit .nil .nil (.mark (s.forest es) (.node (bare 0) .nil))).rows
    let child := (atUnit .nil .nil (.mark (markerSeq 0 (2^m-1) (s.forest es)) .nil)).rows
    Raw.case (s.pattern es) = .M ∧ Raw.M (s.pattern es) = some q ∧
      Raw.case q = .limit ∧ Raw.E q m = some child ∧ Raw.case child = .M ∧
      Raw.M child = some (s.closedPattern es (2^m-1)) ∧
      HasRankRaw child (s.closedValue es (2^m-1)) := by
  dsimp only
  let l := s.forest es
  let j := markerSeq 0 (2^m-1) l
  obtain ⟨cas,mv,lim,step⟩ := flat_to_markerSeq .nil l 0
  have cnt : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
  have last : markerSeq 0 (2^m) l = .mark j .nil :=
    (congrArg (fun k => markerSeq 0 k l) cnt.symm).trans (Term.rep_succ _ _ _)
  have hm : Term.Move .nil (atUnit .nil .nil (.mark j .nil))
      (atUnit .nil .nil (.node j .nil)) := .node (.node (.unit .mark0))
  have ⟨hc,hm⟩ := hm.raw Placed.root (stable_of_local (by decide))
  have close : Raw.M (atUnit .nil .nil (.mark j .nil)).rows =
      some (s.closedPattern es (2^m-1)) := hm
  exact ⟨cas,mv,lim,last ▸ step m,hc,close,.trans hc close (s.closed_rank es _)⟩

/-- Every finite closed tail has rank below the omega iteration of the
parent. The parent epsilon equality also holds when the stack is empty. -/
theorem terminal_lt (s : DepthStack 0 D) (es : List ℕ) (x : ℕ)
    (eps : (ω:O)^(s.value es)=s.value es) : s.closedValue es x < s.value es := by
  let g := (s.forest es).eval.op
  have h := it_strict (raises_B 0) (s.forest es).expansive.1 0 (natCast_lt_omega0 (x+1))
  have iter (j : ℕ) : it (B 0) (j:O) g = (B 0)^[j] g := by
    induction j with
    | zero => exact iter_zero _ _
    | succ j ih => rw [Nat.cast_succ,iter_succ,ih,Function.iterate_succ_apply']
  change it (B 0) ((x+1:ℕ):O) g 0 < it (B 0) ω g 0 at h
  rw [iter,Function.iterate_succ_apply',B_zero_iter] at h
  change Hier (MH g (x:O)) (ω^(0:O)) 0 < it (B 0) ω g 0 at h
  have rhs : s.value es = it (B 0) ω g 0 := by
    change it (B 0) (ω^ω^(0:O)) g 0 = _
    rw [opow_zero,opow_one]
  rw [opow_zero,←rhs] at h
  have lift {b : O} (hb : b<s.value es) : ω^b<s.value es :=
    ((isNormal_opow one_lt_omega0).strictMono hb).trans_eq eps
  exact lift (lift h)

theorem terminal_sup (s : DepthStack 0 D) (es : List ℕ)
    (rank : HasRankRaw (s.pattern es) (s.value es)) :
    (⨆ m : ℕ, s.closedValue es (2^(m+1)-1)) = s.value es := by
  have step (m : ℕ) := s.terminal_fundamental es m
  exact hasRankRaw_unique (.trans (step 0).1 (step 0).2.1
    (.lim _ _ (step 0).2.2.1 (fun m => (step (m+1)).2.2.2.1)
      (fun m => (step (m+1)).2.2.2.2.2.2))) rank

end DepthStack
end LogicUnity.CrossRepo
