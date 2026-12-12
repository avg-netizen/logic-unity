import LogicUnity.CrossRepo.RawStableSweep
import LogicUnity.CrossRepo.RawLeastBadCap

/-! Once a raw path performs its first M, the resulting
pattern is complete, and the whole later path stays in
the complete subclass. A valid rank question factors
through accessibility before that first M and the
ranks at its complete exits. -/
namespace LogicUnity.CrossRepo.RawStableFrontier

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawStableSweep RawSpineCompletion
open LogicUnity.CrossRepo.RawPersistentPrefix RawAncestrySignatures RawCallOrder RawLiteralReach RawMacroLeaves

theorem stable_prefix {P Q : Pat} (v : Valid Q) (st : Stable Q) (keep : P<+:Q) : Stable P := by
  intro D r mem suit
  obtain ⟨i,idx,eq⟩ := List.getElem_of_mem mem
  have qi : i<Q.length := idx.trans_le keep.length_le
  have e : P[i]=Q[i] := keep.getElem idx
  have row : RowAt (i+1) P[i] := e.symm ▸ v.rows i qi
  rw [eq] at row
  have b : gapHi r≤P.length := by have y := (gap_bounds row suit).2.1; omega
  have same : Q.take P.length=(P++D).take P.length :=
    (prefix_take keep le_rfl).symm.trans (prefix_take (List.prefix_append ..) le_rfl)
  exact (triv_same same v keep.length_le b).mp
    (by simpa only [List.append_nil] using st [] r (keep.sublist.subset mem) suit)

theorem Estep_stable {P Q : Pat} (v : Valid P) (st : Stable P) {a : ℕ}
    (pos : 0<a) (fit : a≤P.length) (move : Estep a P=some Q) : Stable Q := by
  let U := P.take (a-1)
  let B := P.drop (a-1)
  have e : U++B=P := List.take_append_drop _ _
  have addr : U.length+1=a := by
    simp only [U,List.length_take,Nat.min_eq_left (show a-1≤P.length by omega)]
    omega
  have width : P.length-U.length=B.length := by rw [←e,List.length_append,Nat.add_sub_cancel_left]
  have physical : Q=P++B.map (mapRow (sh a B.length)) :=
    Option.some.inj (move.symm.trans (affine_Estep v pos fit))
  have prior : U<+:P := e ▸ List.prefix_append U B
  have checked := stable_after_copy (e.symm ▸ v) (e.symm ▸ st) prior st
  rw [addr,width,←physical] at checked
  exact checked

theorem Eiter_stable {P Q : Pat} (v : Valid P) (st : Stable P) {a m : ℕ}
    (pos : 0<a) (fit : a≤P.length) (move : Eiter a m P=some Q) : Stable Q := by
  induction m generalizing P with
  | zero =>
    simp only [Eiter,Option.some.injEq] at move
    exact move ▸ st
  | succ m ih =>
    obtain ⟨R,openAt,after⟩ := Option.bind_eq_some_iff.mp move
    obtain ⟨U,openValid,vu,len⟩ := estep_total v pos fit
    have eq : R=U := Option.some.inj (openAt.symm.trans openValid)
    subst U
    have big : a≤R.length := by omega
    exact ih vu (Estep_stable v st pos fit openAt) big after

theorem raw_stable {P Q : Pat} (v : Valid P) (st : Stable P) (move : StepR rawStep Q P) :
    Stable Q := by
  obtain ⟨m,step⟩ := move
  cases cl : case P with
  | zero => simp [rawStep,cl] at step
  | del =>
    have e := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using step).2
    exact e ▸ stable_prefix v st (List.dropLast_prefix _)
  | successor =>
    have e := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using step).2
    exact e ▸ stable_prefix v st (List.dropLast_prefix _)
  | M => exact M_stabilizes v (show m=0 ∧ M P=some Q by simpa [rawStep,cl] using step).2
  | limit =>
    have e : E P (m+1)=some Q := by simpa [rawStep,cl] using step
    obtain ⟨r,last,pos,fit⟩ := limit_terminal v cl
    have size : 2<P.length := by
      by_contra! h
      have small : P.length=2 := by have := v.base_len; omega
      simp [case,small] at cl
    apply Eiter_stable (v.dropLast size) (stable_prefix v st (List.dropLast_prefix P)) pos fit
    simpa [E,last] using e

def BeforeM (Q P : Pat) : Prop := StepR rawStep Q P ∧ case P≠.M

def FirstMExit (P Q : Pat) : Prop :=
  ∃ R,ReflTransGen BeforeM R P ∧ case R=.M ∧ M R=some Q

theorem literal_exit {P Q : Pat} (path : FirstMExit P Q) : Reaches P Q := by
  obtain ⟨R,pre,mat,run⟩ := path
  have h : Reaches P R := pre.mono fun _ _ a=>a.1
  exact h.trans (.call ⟨0,by simp [rawStep,mat,run]⟩)

private theorem reached_valid {P Q : Pat} (path : Reaches P Q) :
    Valid P→Valid Q := by
  induction path with
  | refl => exact id
  | tail _ go ih =>
    obtain ⟨m,edge⟩ := go
    exact fun vp=>ih (raw_call_valid vp edge)

theorem exit_stable {P Q : Pat} (v : Valid P) (path : FirstMExit P Q) : Stable Q := by
  obtain ⟨R,pre,mat,run⟩ := path
  exact M_stabilizes (reached_valid (pre.mono fun _ _ a=>a.1) v) run

theorem ranked_iff_early_and_exits {P : Pat} (v : Valid P) :
    Ranked P ↔ Acc BeforeM P ∧ ∀ Q,FirstMExit P Q→Ranked Q := by
  constructor
  · intro known
    exact ⟨Subrelation.accessible (fun a=>a.1) ((ranked_iff_acc v).mp known),
      fun Q path=>(literal_exit path).ranked known⟩
  · rintro ⟨first,exitRank⟩
    induction first with
    | intro R pr ih =>
      apply (ranked_iff_acc v).mpr
      refine .intro _ ?_
      intro Q raw
      by_cases mat : case R=.M
      · obtain ⟨n,go⟩ := raw
        have move := (show n=0 ∧ M R=some Q by simpa [rawStep,mat] using go).2
        have close := exitRank Q ⟨R,.refl,mat,move⟩
        exact (ranked_iff_acc (raw_call_valid v go)).mp close
      · have edge : BeforeM Q R := ⟨raw,mat⟩
        have vq := reached_valid (.call raw) v
        have ok := ih _ edge vq (fun Z path=>by
          obtain ⟨S,go,ok,run⟩ := path
          exact exitRank Z ⟨S,go.tail edge,ok,run⟩)
        exact (ranked_iff_acc vq).mp ok

theorem stable_after_first_M (w : ℕ→Pat) (good : ∀ n,Valid (w n))
    (calls : ∀ n,StepR rawStep (w (n+1)) (w n)) {m : ℕ} (first : M (w m)=some (w (m+1))) :
    ∀ n,m+1≤n→Stable (w n) := by
  intro n hi
  induction n,hi using Nat.le_induction with
  | base => exact M_stabilizes (good m) first
  | succ k _ stable => exact raw_stable (good k) stable (calls k)

theorem complete_spine_after_first_M (w : ℕ→Pat) (s : ℕ→Row×ℕ)
    (good : ∀ n,Valid (w n)) (calls : ∀ n,StepR rawStep (w (n+1)) (w n))
    (steady : ∀ k,∃ N,∀ n,N≤n→(w n).take k=List.ofFn (fun i : Fin k=>s i))
    {m : ℕ} (first : M (w m)=some (w (m+1))) :
    ∀ k,Stable (List.ofFn (fun i : Fin k=>s i)) := by
  intro k
  obtain ⟨N,hold⟩ := steady k
  let n := max (m+1) N
  have out := stable_after_first_M w good calls first n (le_max_left ..)
  rw [←hold n (le_max_right ..)]
  exact stable_prefix (good n) out (List.take_prefix ..)

end LogicUnity.CrossRepo.RawStableFrontier

#print axioms LogicUnity.CrossRepo.RawStableFrontier.ranked_iff_early_and_exits
