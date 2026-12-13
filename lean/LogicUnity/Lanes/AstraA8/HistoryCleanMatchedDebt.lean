import LogicUnity.Lanes.AstraA8.HistoryExternalSourceGuard

/-! In a Clean receiving test the ordinary copy is already stable.
A matched external read can fail at a native minimum only if it
demands a genuinely missing old source. At width six this is the
unique Fresh target, strictly before the current working cut. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Unbounded (Tape)
variable {H K V : Pat} {r : R} {Γ : List ℕ} {f : ℕ→ℕ}

theorem minimize_clean_block (s : Tape (H++V)) (rank : A (H++V))
    (clear : Clear Γ (H.length+1) V)
    (fail : ¬Block Tape Γ (H.length+1) V) (past : Real Tape Γ H) :
    ∃ (C : Pat) (r : R) (g : ℕ→ℕ) (K Y : Pat),
      let U := C++[r]
      let X := K++U.map (mapRow g)
      ReflTransGen (StepR rawStep) (H++U) (H++V) ∧
      TransGen (StepR rawStep) (H++C) (H++V) ∧
      Tape (H++U) ∧ Real Tape Γ (H++C) ∧ Block Tape Γ (H.length+1) C ∧
      NativeMinimalIn Tape H Γ (H.length+1) U ∧ SparseMove Γ (H.length+1) U g ∧
      K.length+1=g (H.length+1) ∧ Real Tape (Γ.map g) K ∧
      Real Tape (Γ.map g) (K++C.map (mapRow g)) ∧ Tape X ∧ ¬A X ∧
      StepR rawStep Y X ∧ ¬A Y ∧
      FirstCompleteExit H K Γ (H.length+1) g U (mapRow g r) X Y :=
  minimize_stable_block Unbounded.policy Unbounded.closed
    (fun h=>⟨h.1,clean_stable h.1 h.2⟩) rfl (by have := past.base.1;omega) s rank clear fail past

theorem Real.clean_aligned_debt_older_target
    (old : Real Tape Γ H) {Y : Pat} (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Tape (Γ.map f) K)
    (minimum : NativeMinimalIn Tape H Γ (H.length+1) (V++[r]))
    (v : Tape (H++V++[r])) (w : Tape (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (align : (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow f))
    (support : OnRows (Names Γ (H.length+1) (V++[r]))
      (V++(spanRows (H++V) r).map (mapRow (act r))))
    (call : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r])) (bad : ¬A Y) :
    ∃ t∈spanRows (H++V) r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      act r (src t)≤H.length ∧ act r (src t)∉Γ ∧ ∀ k∈Γ,k<act r (src t) := by
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have on : OnRows (Names Γ (H.length+1) (V++[r])) (V++[r]) :=
    fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  have rn := rowAt_last v.1
  have highK : 3≤hd (mapRow f r) := by
    rw [F.head]
    exact F.big (on r (by simp) _ (head_mem rn)) big
  let U := V++(spanRows (H++V) r).map (mapRow (act r))
  have capW : Clean (H++V) := clean_pre v.2 (List.prefix_append ..)
  have capK : Clean (K++V.map (mapRow f)) := clean_pre w.2 (List.prefix_append ..)
  have cp : copied (H++V++[r])=some (H++U) := by
    rw [copied_of_fits v.1 big fit,List.append_assoc]
  have copyK : copied (K++V.map (mapRow f)++[mapRow f r])=some (K++U.map (mapRow f)) := by
    unfold U
    rw [copied_of_fits w.1 highK targetFits,align,List.append_assoc,List.map_append]
  have validU := copied_valid v.1 cp
  have validK := copied_valid w.1 copyK
  have cleanU : Clean (H++U) := by
    simpa only [List.append_assoc] using clean_copied v.1 capW big fit
  have cleanK : Clean (K++U.map (mapRow f)) := by
    simpa only [U,List.map_append,←align,List.append_assoc] using clean_copied w.1 capK highK targetFits
  have goH := ((finish_copy v.1 cp).1).trans (congrArg some (finish_stable validU (clean_stable validU cleanU)))
  have goK := ((finish_copy w.1 copyK).1).trans (congrArg some (finish_stable validK (clean_stable validK cleanK)))
  have caseH := high_case v.1 big fit
  have caseK := high_case w.1 highK targetFits
  have native : StepR rawStep (H++U) (H++(V++[r])) := by
    have child : StepR rawStep (H++U) ((H++V)++[r]) :=
      ⟨0,by rw [rawStep,caseH];simpa using goH⟩
    simpa only [List.append_assoc] using child
  have eq := step_M caseK goK call.choose_spec
  have guard : ¬MovedOldSourcesPaid Γ H V r := by
    intro yes
    have known := minimum U (.single native) ⟨validU,cleanU⟩
      ((old.external_ordinary_clear_iff v.1 clear head cut moving big fit).mpr yes)
    have prepared := Unbounded.payment_shift_inherit move support
    exact bad (eq.symm ▸ known.2 U List.prefix_rfl f prepared K pin recv ⟨validK,cleanK⟩)
  unfold MovedOldSourcesPaid at guard
  push Not at guard
  obtain ⟨t,m,atHead,lower,under,fresh⟩ := guard
  have outside : src t<cutLo r := by
    by_contra! includes
    unfold act at under
    rw [if_neg (not_lt.mpr includes),rn.own,List.length_append] at under
    omega
  obtain ⟨_,row⟩ := row_mem v.1 (List.mem_append_left _ (sub_span m))
  have dom := fit.dom _ m _ (src_mem row)
  have after := act_band rn dom atHead
  have higher : cutLo r<act r (src t) := lt_of_le_of_ne after (fun e=>fresh (e ▸ cut))
  have named := (act_old rn outside ((head_le_cut rn.increasing rn.step_fits).trans after) (by omega)).2
  have h := clear r (by simp) _ named
  rcases h with low|old|within|free
  · omega
  · exact (fresh old).elim
  · omega
  exact ⟨t,m,outside,higher,under,fresh,free.1⟩

theorem Real.clean_matched_debt_older_target
    (old : Real Tape Γ H) {Y : Pat} (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Tape (Γ.map f) K)
    (minimum : NativeMinimalIn Tape H Γ (H.length+1) (V++[r]))
    (v : Tape (H++V++[r])) (w : Tape (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (marked : OnRows (Names Γ (H.length+1) (V++[r])) (spanRows (H++V) r))
    (matched : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (call : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r])) (bad : ¬A Y) :
    ∃ t∈spanRows (H++V) r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      act r (src t)≤H.length ∧ act r (src t)∉Γ ∧ ∀ k∈Γ,k<act r (src t) := by
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have on : OnRows (Names Γ (H.length+1) (V++[r])) (V++[r]) :=
    fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  obtain ⟨fit,align⟩ := matched_span_copy F v.1 w.1 (by omega) (on r (by simp)) marked matched targetFits
  let U := V++(spanRows (H++V) r).map (mapRow (act r))
  have support : OnRows (Names Γ (H.length+1) (V++[r])) U := by
    intro x mx a ma
    rcases List.mem_append.mp mx with prior|fresh
    · exact on _ (List.mem_append_left _ prior) _ ma
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp fresh
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp ma
    exact supported_act_image F v.1 (on r (by simp)) (marked _ m _ my) (fit.dom _ m _ my)
  exact old.clean_aligned_debt_older_target move pin recv minimum v w clear head cut moving big
    fit targetFits align support call bad

/-- The address that has to be reopened is strictly before the
entry cut of the tested suffix, not just smaller than the copied
row's new position. The statement is local to a matched read. -/
theorem Real.clean_six_matched_debt_unique_older
    (old : Real Tape Γ H) {Y : Pat} (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Tape (Γ.map f) K)
    (minimum : NativeMinimalIn Tape H Γ (H.length+1) (V++[r]))
    (v : Tape (H++V++[r])) (w : Tape (K++V.map (mapRow f)++[mapRow f r]))
    (six : r.1.length≤6) (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (marked : OnRows (Names Γ (H.length+1) (V++[r])) (spanRows (H++V) r))
    (matched : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (call : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r])) (bad : ¬A Y) :
    r.1.length=6 ∧
    let a := r.1.getD 3 0
    a<H.length+1 ∧ a∉Γ ∧ (∀ k∈Γ,k<a) ∧
    (∃ t∈spanRows (H++V) r,src t<cutLo r ∧ act r (src t)=a) := by
  obtain ⟨t,m,lower,upper,oldName,fresh,before⟩ :=
    old.clean_matched_debt_older_target move pin recv minimum v w clear head cut moving big marked matched targetFits call bad
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have fit := (matched_span_copy F v.1 w.1 (by omega)
    (fun x m=>.inr (.inr (.inr ⟨r,List.mem_append_right _ (by simp),m⟩))) marked matched targetFits).1
  obtain ⟨_,row⟩ := row_mem v.1 (List.mem_append_left _ (sub_span m))
  have dom := fit.dom _ m _ (src_mem row)
  have rn := rowAt_last v.1
  have gt : 4<r.1.length := by
    by_contra! small
    exact upper.not_ge (Five.short_image rn small dom lower)
  have noOdd : suitable r.1=false := by
    have own := rn.own
    have k : 2≤(H++V).length := by rw [List.length_append];have := old.base.1;omega
    rcases v.2 r (by simp) (by omega) with ⟨a,b,e⟩|⟨a,b,c,l,e⟩|wide
    · rw [e] at big;contradiction
    · rw [e] at big;contradiction
    exact wide.2
  have width : r.1.length=6 := by
    by_contra! no
    simp [suitable,show r.1.length=5 by omega] at noOdd
  have eq := (LogicUnity.Lanes.AstraA8.Transform.History.fresh_image rn width dom lower upper).1
  exact ⟨width,by omega,eq ▸ fresh,eq ▸ before,t,m,lower,eq⟩

#print axioms minimize_clean_block
#print axioms Real.clean_six_matched_debt_unique_older
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
