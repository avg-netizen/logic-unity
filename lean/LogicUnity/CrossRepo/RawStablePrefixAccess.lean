import LogicUnity.CrossRepo.RawStableFrontier
import LogicUnity.CrossRepo.RawRankBound

/-! After normalization a raw call cannot change the fixed
prefix before its last row. Below any ranked complete
pattern, every shorter valid literal prefix is therefore
a genuine strict raw descendant. -/
namespace LogicUnity.CrossRepo.RawStablePrefixAccess

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableFrontier RawCompletionLocality RawCompletionNormal
open LogicUnity.CrossRepo.RawPersistentPrefix RawCallOrder RawLiteralReach RawMacroLeaves RawRankBound CheckedRawCallOrder

theorem fullcomp_keeps_before (P : Pat) (i : ℕ) : P.take i<+:fullcomp P (i+1) := by
  unfold fullcomp
  rw [Nat.add_sub_cancel]
  cases place : P[i]? with
  | none => exact List.take_prefix ..
  | some r =>
    let T := inserted P (gapLo r) (gapHi r)
    change P.take i<+:comp P (i+1) T
    by_cases z : T=[]
    · rw [z]
      simp [comp, List.take_prefix]
    · rw [splice_relation i place z]
      unfold splice
      exact (List.prefix_append ..).trans (List.prefix_append ..)

theorem protected_fold_prefix {U P : Pat} (st : Stable U) (keep : U<+:P) :
    ∀ is : List ℕ,
      (∀ j∈is,j<U.length→suitable (U.getD j ([],0)).1=true) →
      U<+:(is.foldl (fun X j=>fullcomp X (j+1)) P) := by
  intro is
  induction is generalizing P with
  | nil => exact fun _=>keep
  | cons j js ih =>
    intro inside
    have remains : U<+:fullcomp P (j+1) := by
      by_cases small : j<U.length
      · obtain ⟨D,rfl⟩ := keep
        let r := U.getD j ([],0)
        have yes := inside j (List.mem_cons_self ..) small
        have look : (U++D)[j]?=some r := by
          rw [List.getElem?_append_left small,List.getElem?_eq_getElem small]
          simp only [r,List.getD_eq_getElem _ _ small]
        have triv := st D r (by rw [show r=U[j] from List.getD_eq_getElem _ _ small]; exact List.getElem_mem _) yes
        have e : fullcomp (U++D) (j+1)=U++D := by
          unfold fullcomp
          rw [Nat.add_sub_cancel,look]
          change comp (U++D) (j+1) (inserted (U++D) (gapLo r) (gapHi r))=U++D
          rw [show inserted (U++D) (gapLo r) (gapHi r)=[] from triv]
          simp [comp]
        rw [e]
        exact List.prefix_append ..
      · have pre := keep.take j
        have s := Nat.le_of_not_gt small
        rw [List.take_of_length_le s] at pre
        exact pre.trans (fullcomp_keeps_before P j)
    exact ih remains (fun k mem=>inside k (List.mem_cons_of_mem _ mem))

theorem M_keeps_stable_prefix {P Q : Pat} (v : Valid P) (stable : Stable P)
    (h : M P=some Q) : P.dropLast<+:Q := by
  unfold M at h
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp h
  let U := P.dropLast
  have keep : U<+:C := copied_preserves cp
  have ready : Stable U := stable_prefix v stable (List.dropLast_prefix P)
  apply protected_fold_prefix ready keep
  intro j mem inside
  have c := List.mem_filter.mp mem
  have good : suitable (C.getD j ([],0)).1=true := c.2
  have jd : j<C.length := inside.trans_le keep.length_le
  rw [List.getD_eq_getElem _ _ jd] at good
  have same : U[j]=C[j] := keep.getElem inside
  rw [List.getD_eq_getElem _ _ inside,same]
  exact good

theorem stable_step_prefix {P Q : Pat} (v : Valid P) (st : Stable P) (h : StepR rawStep Q P) :
    P.dropLast<+:Q := by
  obtain ⟨m,go⟩ := h
  cases cl : case P with
  | zero => simp [rawStep,cl] at go
  | del =>
    rw [(show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2]
  | successor =>
    rw [(show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2]
  | limit => exact expansion_preserves (by simpa [rawStep,cl] using go : E P (m+1)=some Q)
  | M => exact M_keeps_stable_prefix v st (show m=0 ∧ M P=some Q by simpa [rawStep,cl] using go).2

theorem complete_prefix_reached {P : Pat} (valid : Valid P) (complete : Stable P)
    (ranked : Ranked P) {k : ℕ} (base : 2≤k) (fit : k≤P.length) :
    Reaches P (P.take k) := by
  have h := (ranked_iff_acc valid).mp ranked
  clear ranked
  induction h with
  | intro R rel ih =>
    by_cases same : k=R.length
    · rw [List.take_of_length_le same.ge]
      exact .refl _
    have lower : k<R.length := lt_of_le_of_ne fit same
    have nonzero : case R≠.zero := by
      intro eq
      have size : R.length≠2 := by omega
      unfold case at eq
      rw [if_neg size] at eq
      split at eq
      · contradiction
      unfold kind at eq
      rw [if_neg size] at eq
      cases last : R.getLast? with
      | none => simp [last] at eq
      | some r =>
        rcases r with ⟨t,step⟩
        simp only [last] at eq
        split at eq
        · contradiction
        · split at eq <;> contradiction
    have need : needs R 0 := by cases c : case R <;> simp_all [needs]
    obtain ⟨Q,raw,vq⟩ := required_valid_call valid need
    have go : StepR rawStep Q R := ⟨0,raw⟩
    have fixed : R.dropLast<+:Q := stable_step_prefix valid complete go
    have qFit : k≤Q.length := by have := fixed.length_le; rw [List.length_dropLast] at this; omega
    have qStable : Stable Q := raw_stable valid complete go
    have path := ih Q go vq qStable qFit
    have samePrefix : R.take k=Q.take k := by
      have len : k≤R.dropLast.length := by rw [List.length_dropLast]; omega
      exact (prefix_take (List.dropLast_prefix R) len).symm.trans (prefix_take fixed len)
    exact (samePrefix.symm ▸ (Reaches.call go).trans path)

theorem complete_proper_prefix_strict {P : Pat} (valid : Valid P) (complete : Stable P)
    (ranked : Ranked P) {k : ℕ} (base : 2≤k) (fit : k<P.length) :
    TransGen (StepR rawStep) (P.take k) P := by
  rcases reflTransGen_iff_eq_or_transGen.mp
      (complete_prefix_reached valid complete ranked base fit.le) with e|strict
  · have size := congrArg List.length e
    simp only [List.length_take,Nat.min_eq_left fit.le] at size
    omega
  · exact strict

end LogicUnity.CrossRepo.RawStablePrefixAccess

#print axioms LogicUnity.CrossRepo.RawStablePrefixAccess.complete_prefix_reached
