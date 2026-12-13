import LogicUnity.Lanes.AstraA8.HistoryReadPrefixTransfer
import LogicUnity.CrossRepo.RawCompletionPrefix

/-! Completion packets only query predecessors in the part
of the original tape ending at their own arrival. Consequently
a completed write begins with the entire completion of each
ordinary prefix, even when later packets are nonempty. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawCompletionPrefix
variable {C Q H B T U D : Pat} {i : ℕ}

theorem sweep_append_at :
    sweep C i (B++T) D=sweep C i B (sweep C (i+B.length) T D) := by
  induction B generalizing i with
  | nil => simp [sweep]
  | cons r B ih =>
    simp only [List.cons_append,List.length_cons,sweep]
    rw [ih,show i+1+B.length=i+(B.length+1) by omega]

theorem sweep_tail_prefix (pre : U<+:D) : sweep C i B U<+:sweep C i B D := by
  induction B generalizing i with
  | nil => exact pre
  | cons r B ih =>
    simp only [sweep,place]
    split
    · unfold put
      rw [List.prefix_append_right_inj]
      exact (ih (i:=i+1)).map _
    exact List.cons_prefix_cons.mpr ⟨rfl,ih (i:=i+1)⟩

theorem sweep_eq_of_local_names (sameNames : ∀ t∈B,suitable t.1=true → names C t=names Q t) :
    sweep C i B D=sweep Q i B D := by
  induction B generalizing i with
  | nil => rfl
  | cons r B ih =>
    simp only [sweep,place]
    rw [ih (fun t m=>sameNames t (List.mem_cons_of_mem _ m))]
    split
    · rename_i yes
      rw [sameNames r (by simp) yes]
    rfl

theorem names_of_valid_prefix (v : Valid C) (pre : C<+:Q) {r : R}
    (m : r∈C) (su : suitable r.1=true) : names C r=names Q r := by
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem m
  have row := v.rows j hj
  rw [eq] at row
  have bounds := gap_bounds row su
  unfold names
  rw [inserted_prefix v pre (by omega : gapHi r≤C.length)]

/-- Finish the already-read prefix independently: the full
write contains precisely this initial completed packet block. -/
theorem finish_prefix_of_stable_head (left : Stable H)
    (part : Valid (H++B)) (full : Valid ((H++B)++T)) :
    finish (H++B)<+:finish ((H++B)++T) := by
  have v : Valid (H++(B++T)) := by simpa only [List.append_assoc] using full
  rw [List.append_assoc,finish_block part left,finish_block v left,sweep_append_at]
  rw [List.prefix_append_right_inj]
  have sameNames : ∀ t∈B,suitable t.1=true → names (H++B) t=names (H++(B++T)) t := by
    intro t m su
    apply names_of_valid_prefix part _ (List.mem_append_right H m) su
    rw [←List.append_assoc]
    exact List.prefix_append ..
  rw [sweep_eq_of_local_names sameNames]
  exact sweep_tail_prefix (by simp)

#print axioms finish_prefix_of_stable_head
end LogicUnity.Lanes.AstraA8.Wide

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawStablePrefixAccess RawLiteralReach LogicUnity.Lanes.AstraA8.Wide
variable {H K B T D V : Pat} {Γ : List ℕ} {f : ℕ→ℕ}

/-- Once an ordinary partial write and the routes it actually
queries agree, both completed prefixes can carry real saved
worlds. No later ordinary rows or packet routes are compared. -/
theorem Real.pay_completed_read_prefix
    (old : Real Complete Γ H)
    (move : SparseMove Γ (H.length+1) V f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Complete (Γ.map f) K)
    (minimum : NativeMinimalIn Complete H Γ (H.length+1) V)
    (rank : A (H++V))
    (step : StepR rawStep (finish ((H++B)++T)) (H++V))
    (v : Valid (H++B)) (vw : Valid ((H++B)++T))
    (w : Valid (K++B.map (mapRow f))) (wk : Valid ((K++B.map (mapRow f))++D))
    (left : Stable H) (right : Stable K)
    (on : OnRows (Names Γ (H.length+1) V) B)
    (routes : DemandedRoutes H K (Names Γ (H.length+1) V) f B)
    (paid : Clear Γ (H.length+1) ((finish (H++B)).drop H.length)) :
    let U := (finish (H++B)).drop H.length
    TransGen (StepR rawStep) (H++U) (H++V) ∧
      Block Complete Γ (H.length+1) U ∧
      Real Complete Γ (H++U) ∧ Real Complete (Γ.map f) (K++U.map (mapRow f)) ∧
      finish (K++B.map (mapRow f))=K++U.map (mapRow f) ∧
      K++U.map (mapRow f)<+:finish ((K++B.map (mapRow f))++D) := by
  intro U
  have F : Ren H.length K.length (Names Γ (H.length+1) V) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have eqH : finish (H++B)=H++U := by
    unfold U
    rw [finish_block v left,List.drop_left]
  obtain ⟨eqK,support⟩ := finish_of_demanded_routes F v w left right on routes
  have whole : Complete (finish ((H++B)++T)) := finish_complete vw
  have part : Complete (H++U) := eqH ▸ finish_complete v
  have before := finish_prefix_of_stable_head left v vw
  rw [eqH] at before
  have rankOut := (ranked_iff_acc whole.1).mpr (rank.inv step)
  have accept := complete_prefix_reached whole.1 whole.2 rankOut part.1.base_len before.length_le
  rw [← List.prefix_iff_eq_take.mp before] at accept
  have strict : TransGen (StepR rawStep) (H++U) (H++V) := by
    rcases reflTransGen_iff_eq_or_transGen.mp accept with same|walk
    · exact .single (same.symm ▸ step)
    exact walk.trans (.single step)
  have b := minimum U strict part paid
  have mb := b.map (Unbounded.payment_shift_inherit move support)
  rw [←pin] at mb
  exact ⟨strict,b,old.extend complete_policy b part,
    recv.extend complete_policy mb (eqK ▸ finish_complete w),eqK,
    eqK ▸ finish_prefix_of_stable_head right w wk⟩

#print axioms Real.pay_completed_read_prefix
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawStablePrefixAccess RawLiteralReach LogicUnity.Lanes.AstraA8.Wide
variable {H K V : Pat} {r : R} {Γ : List ℕ} {f : ℕ→ℕ}

/-- The partial-read version of completion-aware moving payment.
The real receiving child may have any suffix after the paid
packet boundary; no positive claims are made about that suffix. -/
theorem Real.relative_completed_prefix_paid
    (old : Real Complete Γ H)
    (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Complete (Γ.map f) K)
    (minimum : NativeMinimalIn Complete H Γ (H.length+1) (V++[r]))
    (nativeRank : A (H++V++[r]))
    (v : Complete (H++V++[r]))
    (w : Complete (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (k : ℕ)
    (matchPrefix : (spanRows (K++V.map (mapRow f)) (mapRow f r)).take k=
      ((spanRows (H++V) r).take k).map (mapRow (readPlace r f)))
    (sourcePaid : ∀ t∈(spanRows (H++V) r).take k,hd r≤src t → 3≤act r (src t) →
      act r (src t)≤H.length → act r (src t)∈Γ)
    (routes : DemandedRoutes H K (Names Γ (H.length+1) (V++[r])) f
      (V++((spanRows (H++V) r).take k).map (mapRow (act r))))
    (packets : ∀ t∈V++((spanRows (H++V) r).take k).map (mapRow (act r)),suitable t.1=true →
      PacketNameSafe Γ (H.length+1) t
        (names (H++(V++((spanRows (H++V) r).take k).map (mapRow (act r)))) t))
    {Q : Pat} (call : StepR rawStep Q (K++V.map (mapRow f)++[mapRow f r])) :
    let B := V++((spanRows (H++V) r).take k).map (mapRow (act r))
    let U := (finish (H++B)).drop H.length
    TransGen (StepR rawStep) (H++U) (H++(V++[r])) ∧
      Real Complete Γ (H++U) ∧ Real Complete (Γ.map f) (K++U.map (mapRow f)) ∧
      finish (K++B.map (mapRow f))=K++U.map (mapRow f) ∧
      K++U.map (mapRow f)<+:Q := by
  intro B U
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
  let BH := V++(spanRows (H++V) r).map (mapRow (act r))
  let BK := V.map (mapRow f)++
      (spanRows (K++V.map (mapRow f)) (mapRow f r)).map (mapRow (act (mapRow f r)))
  have cpH : copied (H++V++[r])=some (H++BH) := by
    unfold BH
    rw [copied_of_fits v.1 big fit,List.append_assoc]
  have cpK : copied (K++V.map (mapRow f)++[mapRow f r])=some (K++BK) := by
    unfold BK
    rw [copied_of_fits w.1 hiK targetFits,List.append_assoc]
  have eq := congrArg (List.take k) (map_relative_ordinary_output F v.1 w.1 fit low)
  rw [←List.map_take,←List.map_take,←List.map_take,←List.map_take,←matchPrefix] at eq
  have preH : B<+:BH := by
    unfold B BH
    rw [List.prefix_append_right_inj]
    exact (List.take_prefix k _).map _
  have preK : B.map (mapRow f)<+:BK := by
    unfold B BK
    rw [List.map_append,List.prefix_append_right_inj,←eq]
    exact (List.take_prefix k _).map _
  have worldH := copied_valid v.1 cpH
  have worldK := copied_valid w.1 cpK
  have subsetH := preH.subset
  obtain ⟨T,hT⟩ := preH
  obtain ⟨D,hD⟩ := preK
  have fullH : Valid ((H++B)++T) := by rw [List.append_assoc,hT];exact worldH
  have fullK : Valid ((K++B.map (mapRow f))++D) := by rw [List.append_assoc,hD];exact worldK
  have partH : Valid (H++B) := fullH.prefix
    ((List.prefix_of_prefix_length_le fullH.starts ((List.prefix_append ..).trans (List.prefix_append ..))
      old.base.1).trans (List.prefix_append ..)) (List.prefix_append ..)
  have partK : Valid (K++B.map (mapRow f)) := fullK.prefix
    ((List.prefix_of_prefix_length_le fullK.starts ((List.prefix_append ..).trans (List.prefix_append ..))
      recv.base.1).trans (List.prefix_append ..)) (List.prefix_append ..)
  have oldH := RawStableFrontier.stable_prefix v.1 v.2
    ((List.prefix_append H V).trans (List.prefix_append ..))
  have oldK := RawStableFrontier.stable_prefix w.1 w.2
    ((List.prefix_append K _).trans (List.prefix_append ..))
  have native : StepR rawStep (finish ((H++B)++T)) (H++(V++[r])) := by
    have run := (finish_copy v.1 cpH).1
    rw [←hT,←List.append_assoc] at run
    have e : StepR rawStep (finish ((H++B)++T)) (H++V++[r]) :=
      ⟨0,by rw [rawStep,high_case v.1 big fit];simpa using run⟩
    simpa only [List.append_assoc] using e
  have run := (finish_copy w.1 cpK).1
  rw [←hD,←List.append_assoc] at run
  have actual := step_M (high_case w.1 hiK targetFits) run call.choose_spec
  have on : OnRows (Names Γ (H.length+1) (V++[r])) B :=
    fun t m x mx=>read_relative_output_supported F v.1 fit low _ (subsetH m) _ mx
  have paidPlain : Clear Γ (H.length+1) B :=
    (old.external_prefix_clear_iff v.1 clear head cut moving big fit (List.take_prefix k _)).mpr sourcePaid
  have rows (j : ℕ) (hj : j<B.length) : RowAt (H.length+1+j) B[j] := by
    have row := partH.rows (H.length+j) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at row
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using row
  have payment : Clear Γ (H.length+1) U := by
    unfold U
    rw [finish_block partH oldH,List.drop_left]
    exact (sweep_clear_iff (by have := old.base.1;omega) le_rfl rows paidPlain
      (by unfold Clear;simp)).mpr packets
  obtain ⟨strict,_,nreal,kreal,form,pfx⟩ :=
    old.pay_completed_read_prefix move pin recv minimum
      (by simpa only [List.append_assoc] using nativeRank) native
      partH fullH partK fullK oldH oldK on routes payment
  exact ⟨strict,nreal,kreal,form,actual.symm ▸ pfx⟩

#print axioms Real.relative_completed_prefix_paid
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
