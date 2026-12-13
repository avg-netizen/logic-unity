import LogicUnity.Lanes.AstraA8.HistoryReadRelativeCopy

/-! Native descent can certify the matched, paid beginning of
a write even when the entire actual donor differs or later old
sources are not yet due. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawStablePrefixAccess RawLiteralReach LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {H K V : Pat} {r : R} {f : ℕ→ℕ}

theorem Real.relative_prefix_paid
    (old : Real Unbounded.Tape Γ H)
    (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Unbounded.Tape (Γ.map f) K)
    (minimum : NativeMinimalIn Unbounded.Tape H Γ (H.length+1) (V++[r]))
    (nativeRank : A (H++V++[r]))
    (v : Unbounded.Tape (H++V++[r]))
    (w : Unbounded.Tape (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (k : ℕ)
    (matchPrefix : (spanRows (K++V.map (mapRow f)) (mapRow f r)).take k=
      ((spanRows (H++V) r).take k).map (mapRow (readPlace r f)))
    (paid : ∀ t∈(spanRows (H++V) r).take k,hd r≤src t → 3≤act r (src t) →
      act r (src t)≤H.length → act r (src t)∈Γ) :
    let U := V++((spanRows (H++V) r).take k).map (mapRow (act r))
    let Y := K++V.map (mapRow f)++
      ((spanRows (K++V.map (mapRow f)) (mapRow f r)).take k).map (mapRow (act (mapRow f r)))
    TransGen (StepR rawStep) (H++U) (H++(V++[r])) ∧
      Block Unbounded.Tape Γ (H.length+1) U ∧
      Real Unbounded.Tape Γ (H++U) ∧ Y=K++U.map (mapRow f) ∧
      Real Unbounded.Tape (Γ.map f) Y := by
  intro U Y
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have low := old.read_relative_low_names v.1 clear head cut moving fit
  have qnames : ∀ x∈r.1,Names Γ (H.length+1) (V++[r]) x :=
    fun x mx=>.inr (.inr (.inr ⟨r,by simp,mx⟩))
  have hiK : 3≤hd (mapRow f r) := by
    rw [F.head]
    exact F.big (qnames _ (head_mem (rowAt_last v.1))) big
  let T := (spanRows (H++V) r).map (mapRow (act r))
  let S := (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))
  have runH : M (H++V++[r])=some ((H++V)++T) :=
    m_run v.1 (clean_pre v.2 (List.prefix_append ..)) big fit
  have runK : M (K++V.map (mapRow f)++[mapRow f r])=some ((K++V.map (mapRow f))++S) :=
    m_run w.1 (clean_pre w.2 (List.prefix_append ..)) hiK targetFits
  have native : StepR rawStep ((H++V)++T) (H++(V++[r])) := by
    have caller : StepR rawStep ((H++V)++T) (H++V++[r]) :=
      ⟨0,by rw [rawStep,high_case v.1 big fit];simpa using runH⟩
    simpa only [List.append_assoc] using caller
  have tk : Unbounded.Tape ((K++V.map (mapRow f))++S) :=
    ⟨M_valid w.1 runK,clean_copied w.1 (clean_pre w.2 (List.prefix_append ..)) hiK targetFits⟩
  have th : Unbounded.Tape ((H++V)++T) :=
    ⟨M_valid v.1 runH,clean_copied v.1 (clean_pre v.2 (List.prefix_append ..)) big fit⟩
  have allH : 2≤(H++U).length := by rw [List.length_append];have := old.base.1;omega
  have allY : 2≤Y.length := by
    unfold Y
    simp only [List.length_append]
    have := recv.base.1
    omega
  have preH : H++U<+:((H++V)++T) := by
    change H++(V++(_ : Pat))<+:((H++V)++T)
    rw [←List.append_assoc,List.prefix_append_right_inj]
    exact (List.take_prefix k _).map _
  have preK : Y<+:((K++V.map (mapRow f))++S) := by
    unfold Y S
    rw [List.prefix_append_right_inj]
    exact (List.take_prefix k _).map _
  have synH := Unbounded.closed.pre th preH
    (List.prefix_of_prefix_length_le th.1.starts preH allH)
  have synK := Unbounded.closed.pre tk preK
    (List.prefix_of_prefix_length_le tk.1.starts preK allY)
  have rankOut : Ranked ((H++V)++T) :=
    (ranked_iff_acc th.1).mpr (nativeRank.inv (by simpa only [List.append_assoc] using native))
  have before : Reaches ((H++V)++T) (H++U) := by
    rw [List.prefix_iff_eq_take.mp preH]
    exact complete_prefix_reached th.1 (clean_stable th.1 th.2) rankOut allH preH.length_le
  have height : TransGen (StepR rawStep) (H++U) (H++(V++[r])) := by
    rcases reflTransGen_iff_eq_or_transGen.mp before with eq|strict
    · exact .single (eq.symm ▸ native)
    exact strict.trans (.single native)
  have cert := minimum U height synH
    ((old.external_prefix_clear_iff v.1 clear head cut moving big fit (List.take_prefix k _)).mpr paid)
  have rowmap := congrArg (List.take k) (map_relative_ordinary_output F v.1 w.1 fit low)
  rw [←List.map_take,←List.map_take,←List.map_take,←List.map_take] at rowmap
  rw [←matchPrefix] at rowmap
  have eq : Y=K++U.map (mapRow f) := by
    unfold Y U
    rw [List.map_append,←List.append_assoc,rowmap]
  have suppAll := read_relative_output_supported F v.1 fit low
  have sub : U<+:V++T := by
    unfold U T
    rw [List.prefix_append_right_inj]
    exact (List.take_prefix k _).map _
  have supp : OnRows (Names Γ (H.length+1) (V++[r])) U :=
    fun t m x mx=>suppAll t (sub.subset m) x mx
  have lifted := cert.map (Unbounded.payment_shift_inherit move supp)
  rw [←pin] at lifted
  exact ⟨height,cert,old.extend Unbounded.policy cert synH,eq,
    eq.symm ▸ (recv.extend Unbounded.policy lifted (eq ▸ synK))⟩

def RelativePrefixTest (Γ : List ℕ) (H K V : Pat) (r : R) (f : ℕ→ℕ) (k : ℕ) : Prop :=
  (spanRows (K++V.map (mapRow f)) (mapRow f r)).take k=
    ((spanRows (H++V) r).take k).map (mapRow (readPlace r f)) ∧
  ∀ t∈(spanRows (H++V) r).take k,hd r≤src t → 3≤act r (src t) →
    act r (src t)≤H.length → act r (src t)∈Γ

/-- An actual unranked Clean child has a first finite read
obstruction, not merely a failed test asking for the entire
span at once. Its preceding prefix inherits real receipts
on both sides and is a strict native descendant. -/
theorem Real.first_relative_prefix_obstruction
    (old : Real Unbounded.Tape Γ H)
    (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Unbounded.Tape (Γ.map f) K)
    (minimum : NativeMinimalIn Unbounded.Tape H Γ (H.length+1) (V++[r]))
    (nativeRank : A (H++V++[r]))
    (v : Unbounded.Tape (H++V++[r]))
    (w : Unbounded.Tape (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    {Q : Pat} (call : StepR rawStep Q (K++V.map (mapRow f)++[mapRow f r]))
    (bad : ¬A Q) :
    ∃ k, k<max (spanRows (H++V) r).length
          (spanRows (K++V.map (mapRow f)) (mapRow f r)).length ∧
      (∀ j≤k,RelativePrefixTest Γ H K V r f j) ∧
      ¬RelativePrefixTest Γ H K V r f (k+1) ∧
      let U := V++((spanRows (H++V) r).take k).map (mapRow (act r))
      TransGen (StepR rawStep) (H++U) (H++(V++[r])) ∧
      Real Unbounded.Tape Γ (H++U) ∧ Real Unbounded.Tape (Γ.map f) (K++U.map (mapRow f)) := by
  classical
  let X := spanRows (H++V) r
  let Y := spanRows (K++V.map (mapRow f)) (mapRow f r)
  let n := max X.length Y.length
  have fail : ¬RelativePrefixTest Γ H K V r f n := by
    intro h
    have p := old.relative_prefix_paid move pin recv minimum nativeRank v w clear head cut moving big
      fit targetFits n h.1 h.2
    have F := move.ren
    have names : Names Γ (H.length+1) (V++[r]) (hd r) := .inr (.inl head)
    have hiK : 3≤hd (mapRow f r) := by
      rw [F.head]
      exact F.big names big
    have run := m_run w.1 (clean_pre w.2 (List.prefix_append ..)) hiK targetFits
    have exactQ := step_M (high_case w.1 hiK targetFits) run call.choose_spec
    have takeY : Y.take n=Y := List.take_of_length_le (Nat.le_max_right ..)
    have attempt := p.2.2.2.2.base.2
    change A (K++V.map (mapRow f)++(Y.take n).map (mapRow (act (mapRow f r)))) at attempt
    rw [takeY] at attempt
    exact bad (exactQ.symm ▸ attempt)
  have someFail : ∃ k, ¬RelativePrefixTest Γ H K V r f k := ⟨n,fail⟩
  let d := Nat.find someFail
  have z : RelativePrefixTest Γ H K V r f 0 := by simp [RelativePrefixTest]
  have pos : 0<d := by
    by_contra! zero
    have fd : ¬RelativePrefixTest Γ H K V r f d := Nat.find_spec someFail
    rw [Nat.eq_zero_of_le_zero zero] at fd
    exact fd z
  let k := d-1
  have next : k+1=d := by unfold k;omega
  have kBound : k<n := by
    have le := Nat.find_min' someFail fail
    change d≤n at le
    omega
  have yes (j : ℕ) (le : j≤k) : RelativePrefixTest Γ H K V r f j := by
    by_contra! no
    exact Nat.find_min someFail (by change j<d;omega) no
  have no : ¬RelativePrefixTest Γ H K V r f (k+1) := next.symm ▸ Nat.find_spec someFail
  have h := yes k le_rfl
  have p := old.relative_prefix_paid move pin recv minimum nativeRank v w clear head cut moving big
    fit targetFits k h.1 h.2
  exact ⟨k,kBound,yes,no,p.1,p.2.2.1,p.2.2.2.1 ▸ p.2.2.2.2⟩

#print axioms Real.relative_prefix_paid
#print axioms Real.first_relative_prefix_obstruction
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
