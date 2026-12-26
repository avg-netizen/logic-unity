import LogicUnity.CrossRepo.DotLongPortSplice
import LogicUnity.CrossRepo.RawStableFrontier

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawStableFrontier
open LogicUnity.CrossRepo.RawCallOrder RawLiteralReach

theorem rightClean_prefix {P Q : Pat} (pre : P<+:Q) (clean : RightClean Q) :
    RightClean P := by
  intro v pos bound x low hi seen
  have eq := predecessor_prefix pre pos bound
  rw [←eq] at low
  obtain ⟨r,hr,hx,hv⟩ := seen
  exact clean v pos (bound.trans pre.length_le) x low hi
    ⟨r,pre.subset hr,hx,hv⟩

theorem rightClean_copiedWith {P Q : Pat} (vp : Valid P) (vq : Valid Q)
    {t : Row×ℕ} (tag : RowAt P.length t) (ht : t∈P)
    (run : copiedWith P t.1 t.2=some Q) (clean : RightClean P) :
    RightClean Q := by
  intro v pos bound
  by_cases old : v<P.length
  · exact old_rightGapClean_copy tag ht run pos old (clean v pos old.le)
  · obtain ⟨b,bpos,bbound,eb,ep⟩ := fresh_parent_copy vp vq tag run (by omega) bound
    exact fresh_rightGapClean_copy vp tag run (by omega) eb ep (clean b bpos bbound)

theorem rightClean_copied {P Q : Pat} (vp : Valid P) (run : copied P=some Q)
    (clean : RightClean P) : RightClean Q := by
  have vq := copied_valid vp run
  unfold copied at run
  split at run
  · contradiction
  rename_i len
  have size : 2<P.length := by have := vp.base_len; omega
  cases endR : P.getLast? with
  | none => simp [endR] at run
  | some t =>
    have ii : P.length-1<P.length := by omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem ii] at endR
    have tag := vp.rows (P.length-1) ii
    have eq := Option.some.inj endR
    rw [eq,show P.length-1+1=P.length by omega] at tag
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem ii,eq] at run
    exact rightClean_copiedWith vp vq tag (eq ▸ List.getElem_mem ii) run clean

theorem rightClean_expansionTag {P : Pat} (vp : Valid P) {a : ℕ} (le : a≤P.length)
    (clean : RightClean P) : RightClean (P++[expansionTag a P.length]) := by
  let U := P++[expansionTag a P.length]
  intro v pos bound x low hi seen
  change v≤U.length at bound
  have len : U.length=P.length+1 := by simp [U]
  obtain ⟨r,hr,hx,hv⟩ := seen
  change r∈P++[expansionTag a P.length] at hr
  rcases List.mem_append.mp hr with old|fresh
  · have b := seen_bound vp ⟨r,old,hx,right_active hv⟩
    have eq := predecessor_prefix (List.prefix_append P [expansionTag a P.length]) pos b
    change predecessor U v<x at low
    rw [eq] at low
    exact clean v pos b x low hi ⟨r,old,hx,hv⟩
  · obtain rfl := List.mem_singleton.mp fresh
    simp only [RightName,expansionTag,List.drop_succ_cons,List.drop_zero,
      List.dropLast_cons_cons,List.dropLast_singleton,List.mem_cons,List.not_mem_nil,or_false] at hv hx
    have ev : v=P.length+1 := hv
    rw [ev] at low hi
    change predecessor U (P.length+1)<x at low
    unfold predecessor at low
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ (by omega)] at low
    change fromEnd (P++[expansionTag a P.length])[P.length].1 3<x at low
    rw [List.getElem_append_right le_rfl] at low
    simp only [Nat.sub_self,List.getElem_cons_zero] at low
    change a<x at low
    omega

theorem rightClean_Eiter {P Q : Pat} (vp : Valid P) (clean : RightClean P)
    {a m : ℕ} (pos : 0<a) (fit : a≤P.length) (move : Eiter a m P=some Q) :
    RightClean Q := by
  induction m generalizing P with
  | zero =>
    simp only [Eiter,Option.some.injEq] at move
    exact move ▸ clean
  | succ m ih =>
    obtain ⟨R,openAt,after⟩ := Option.bind_eq_some_iff.mp move
    obtain ⟨U,openValid,vu,len⟩ := estep_total vp pos fit
    have eq : R=U := Option.some.inj (openAt.symm.trans openValid)
    subst U
    have big : a≤R.length := by omega
    have cr : RightClean R := by
      apply rightClean_copied (valid_snoc vp (expansionTag_at fit)) openAt
      exact rightClean_expansionTag vp fit clean
    exact ih vu cr big after

theorem rightClean_schedule {Q P : Pat} (vp : Valid P) (clean : RightClean P) :
    ∀ is : List ℕ,List.Pairwise (· > ·) is →
      (∀ k∈is,∃ h : k<P.length,∃ g : k<Q.length,P[k]=Q[k] ∧ suitable Q[k].1=true) →
      RightClean (is.foldl (fun X k=>fullcomp X (k+1)) P) := by
  intro is
  induction is generalizing P with
  | nil => exact fun _ _=>clean
  | cons k K ih =>
    intro order items
    obtain ⟨hk,hq,eq,suit⟩ := items k (List.mem_cons_self ..)
    have good : suitable P[k].1=true := by rwa [eq]
    obtain ⟨new,kept,len⟩ := fullcomp_post vp hk good
    apply ih new (rightClean_fullcomp vp hk good clean) (List.pairwise_cons.mp order).2
    intro j hj
    obtain ⟨jp,jq,same,fit⟩ := items j (List.mem_cons_of_mem _ hj)
    have earlier := (List.pairwise_cons.mp order).1 j hj
    have jl : j<(P.take k).length := by rw [List.length_take]; omega
    have eq' := kept.getElem jl
    rw [List.getElem_take] at eq'
    exact ⟨jp.trans_le len,jq,eq'.symm.trans same,fit⟩

theorem rightClean_M {P Q : Pat} (vp : Valid P) (clean : RightClean P)
    (run : M P=some Q) : RightClean Q := by
  unfold M at run
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp run
  have h := copied_valid vp cp
  apply rightClean_schedule (Q:=C) h (rightClean_copied vp cp clean)
  · apply List.Pairwise.sublist (List.filter_sublist ..)
    exact List.pairwise_lt_range.reverse
  · intro k hk
    have mem := List.mem_filter.mp hk
    have bound := List.mem_range.mp (List.mem_reverse.mp mem.1)
    exact ⟨bound,bound,rfl,by simpa only [List.getD_eq_getElem _ _ bound] using mem.2⟩

theorem rightClean_raw {P Q : Pat} (vp : Valid P) (clean : RightClean P)
    (move : StepR rawStep Q P) : RightClean Q := by
  obtain ⟨m,step⟩ := move
  cases cl : case P with
  | zero => simp [rawStep,cl] at step
  | del =>
    have e := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using step).2
    exact e ▸ rightClean_prefix (List.dropLast_prefix _) clean
  | successor =>
    have e := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using step).2
    exact e ▸ rightClean_prefix (List.dropLast_prefix _) clean
  | M => exact rightClean_M vp clean (show m=0 ∧ M P=some Q by simpa [rawStep,cl] using step).2
  | limit =>
    have e : E P (m+1)=some Q := by simpa [rawStep,cl] using step
    obtain ⟨r,last,pos,fit⟩ := limit_terminal vp cl
    have size : 2<P.length := by
      by_contra! h
      have small : P.length=2 := by have := vp.base_len; omega
      simp [case,small] at cl
    apply rightClean_Eiter (vp.dropLast size) (rightClean_prefix (List.dropLast_prefix P) clean) pos fit
    simpa [E,last] using e

theorem rightClean_reaches {P Q : Pat} (path : Reaches P Q) :
    Valid P→RightClean P→RightClean Q := by
  induction path with
  | refl => exact fun _ c=>c
  | tail _ edge ih =>
    intro vp cp
    obtain ⟨m,go⟩ := edge
    exact ih (raw_call_valid vp go) (rightClean_raw vp cp ⟨m,go⟩)

#print axioms rightClean_raw
#print axioms rightClean_reaches
end LogicUnity.CrossRepo.DotLongPortExposure
