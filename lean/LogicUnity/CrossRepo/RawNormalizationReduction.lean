import LogicUnity.CrossRepo.RawCompletionPrefix

/-! A finite completion normalization can be projected
onto any valid literal prefix. If limit expansion also
transports such normalizations, the complete component
alone suffices for the full rank problem. -/
namespace LogicUnity.CrossRepo.RawNormalizationReduction

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionPrefix RawCompletionNormal RawStableSweep RawSpineCompletion
open LogicUnity.CrossRepo.RawStableFrontier RawStablePrefixAccess RawPersistentPrefix
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves

inductive CompleteStep (P : Pat) : Pat→Prop
  | atRow (i : ℕ) (fit : i<P.length) (awake : suitable P[i].1=true) :
      CompleteStep P (fullcomp P (i+1))

abbrev Normalizes := ReflTransGen CompleteStep

theorem completes_valid {P Q : Pat} (h : Normalizes P Q) :
    Valid P→Valid Q := by
  induction h with
  | refl => exact id
  | tail _ e ih =>
    intro v
    cases e with
    | atRow i fit awake => exact (fullcomp_post (ih v) fit awake).1

theorem sweep_normalizes (C : Pat) :
    ∀ k {P : Pat}, k≤P.length → C.take k=P.take k →
      Normalizes P ((schedule C k).foldl (fun X i=>fullcomp X (i+1)) P) := by
  intro k
  induction k with
  | zero => intro P fit agrees; exact .refl
  | succ k ih =>
    intro P fit agrees
    have iP : k<P.length := by omega
    have eq : C.getD k ([],0)=P[k] := by
      rw [List.getD_eq_getElem?_getD,lookup_same agrees (Nat.lt_succ_self k),List.getElem?_eq_getElem iP]
      rfl
    have earlier : C.take k=P.take k := take_eq agrees (Nat.le_succ _)
    rw [schedule_succ,eq]
    by_cases awake : suitable P[k].1=true
    · simp only [awake,if_true,List.singleton_append,List.foldl_cons]
      have keep := fullcomp_keeps_before P k
      have b : (P.take k).length=k := by simp [List.length_take,iP.le]
      have fit' : k≤(fullcomp P (k+1)).length := by have := keep.length_le; omega
      have old : P.take k=(fullcomp P (k+1)).take k := by
        have p := prefix_take (k:=k) keep (by omega)
        simpa only [List.take_take,min_self] using p
      exact .head (.atRow k iP awake) (ih fit' (earlier.trans old))
    · have no : suitable P[k].1=false := Bool.eq_false_iff.mpr awake
      simp only [no,List.nil_append,Bool.false_eq_true,if_false]
      exact ih iP.le earlier

theorem normal_form_exists {P : Pat} (v : Valid P) :
    ∃ Q,Normalizes P Q ∧ Stable Q := by
  let Q := (schedule P P.length).foldl (fun X i=>fullcomp X (i+1)) P
  have go : Normalizes P Q := sweep_normalizes P P.length le_rfl rfl
  exact ⟨Q,go,to_stable (completes_valid go v)
    (sweep_ready P P.length v le_rfl rfl (fun j ge lt=>(Nat.not_lt_of_ge ge lt).elim))⟩

theorem project_one {U P Q : Pat} (v : Valid U) (keep : U<+:P)
    (h : CompleteStep P Q) :
    ∃ V,Normalizes U V ∧ V<+:Q ∧ (U.length<P.length→V.length<Q.length) := by
  cases h with
  | atRow i fit awake =>
    by_cases inside : i<U.length
    · obtain ⟨D,rfl⟩ := keep
      have eq : U[i]=(U++D)[i] := (List.prefix_append U D).getElem inside
      have on : suitable U[i].1=true := by rwa [eq]
      let V := fullcomp U (i+1)
      have real := fullcomp_append (D:=D) v inside on
      refine ⟨V,.single (.atRow i inside on),?_,?_⟩
      · rw [real]
        exact List.prefix_append ..
      · intro shorter
        change (fullcomp U (i+1)).length < _
        rw [real,List.length_append,List.length_map]
        simp only [List.length_append] at shorter
        omega
    · have low : U.length ≤ i := Nat.le_of_not_gt inside
      have k := keep.take i
      rw [List.take_of_length_le low] at k
      have all := k.trans (fullcomp_keeps_before P i)
      refine ⟨U,.refl,all,?_⟩
      exact fun pre=>pre.trans_le (full_earlier P i i).2

theorem project_normalization {U P Q : Pat} (v : Valid U) (keep : U<+:P)
    (h : Normalizes P Q) :
    ∃ V,Normalizes U V ∧ V<+:Q ∧ (U.length<P.length→V.length<Q.length) := by
  induction h with
  | refl => exact ⟨_,.refl,keep,id⟩
  | tail _ single ih =>
    obtain ⟨V,path,kept,short⟩ := ih
    obtain ⟨Z,after,kept',short'⟩ := project_one (completes_valid path v) kept single
    exact ⟨Z,path.trans after,kept',fun a=>short' (short a)⟩

/-- The outstanding local bridge for dropping the M-free
side of the exact frontier: every limit opening has a
literal opening in a completed tape, with the two children
connected by finite completion. -/
def LimitsCommute : Prop :=
  ∀ {P P' Q : Pat} {m : ℕ},Valid P→Normalizes P P'→Stable P'→case P=.limit→
    E P (m+1)=some Q→
    ∃ Q',case P'=.limit ∧ E P' (m+1)=some Q' ∧ Normalizes Q Q'

theorem full_rank_from_complete (stableRank : ∀ P,Valid P→Stable P→Ranked P)
    (limits : LimitsCommute) : ∀ P,Valid P→Ranked P := by
  intro P v
  obtain ⟨N,path,st⟩ := normal_form_exists v
  have Nv := completes_valid path v
  have endAcc := ((ranked_iff_acc Nv).mp (stableRank N Nv st)).transGen
  induction endAcc generalizing P with
  | intro N _ smaller =>
    apply (ranked_iff_acc v).mpr
    refine .intro _ ?_
    intro Q move
    obtain ⟨m,step⟩ := move
    have qv := raw_call_valid v step
    match c : case P with
    | .zero => simp [rawStep,c] at step
    | .M =>
      have raw : M P=some Q := (show m=0 ∧ M P=some Q by simpa [rawStep,c] using step).2
      exact (ranked_iff_acc qv).mp (stableRank Q qv (M_stabilizes v raw))
    | .limit =>
      have openAt : E P (m+1)=some Q := by simpa [rawStep,c] using step
      obtain ⟨R,lim,raw,cert⟩ := limits v path st c openAt
      have row : StepR rawStep R N := ⟨m,by simp [rawStep,lim,raw]⟩
      have stable := raw_stable (completes_valid path v) st row
      exact (ranked_iff_acc qv).mp (smaller R (.single row) Q qv cert stable (completes_valid cert qv))
    | .del | .successor =>
      have drop : P.dropLast=Q := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,c] using step).2
      have pref : Q<+:P := drop ▸ List.dropLast_prefix P
      obtain ⟨R,cert,reach,proper⟩ := project_normalization qv pref path
      have hostValid := completes_valid path v
      have sub : R.length<N.length := proper (by rw [←drop,List.length_dropLast]; have := v.base_len; omega)
      have location : R=N.take R.length := List.prefix_iff_eq_take.mp reach
      have strict : TransGen (StepR rawStep) R N := by
        rw [location]
        apply complete_proper_prefix_strict hostValid st (stableRank N hostValid st)
        · exact (completes_valid cert qv).base_len
        · exact sub
      exact (ranked_iff_acc qv).mp (smaller R strict Q qv cert (stable_prefix hostValid st reach) (completes_valid cert qv))

end LogicUnity.CrossRepo.RawNormalizationReduction
