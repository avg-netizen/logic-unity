import LogicUnity.CrossRepo.DotCrossRootLowCutInternal
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingCopy
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootJunkWord
open scoped Ordinal

theorem low_badPin_in_base {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r]))
    (lo : 0 < cutLo r) (hi : cutLo r < 3) {x : ℕ} (b : BadPin r x) :
    ∃ j s,cutLo r ≤ j+1 ∧ j+1 < cutHi r ∧ (Z++[r])[j]?=some s ∧ x∈s.1 := by
  have lt := (cuts (rowAt_last v)).1
  obtain ⟨D,e⟩ := v.starts
  have c : cutLo r=1∨cutLo r=2 := by omega
  rcases c with c|c
  · have hx : x=0 := by have := b.2.1;omega
    refine ⟨0,([0,1,2],1),by omega,by omega,?_,?_⟩
    · rw [←e]
      rfl
    · simp [hx]
  · have hx : x=0∨x=1 := by have := b.2.1;omega
    refine ⟨1,([0,1,2,3],1),by omega,by omega,?_,?_⟩
    · rw [←e]
      rfl
    · rcases hx with rfl|rfl <;> simp

/-- At lower cuts 1 and 2 all missing pins are already seen
in the first base donor. No additional context can remove or
introduce a failure. -/
theorem low_blocked_iff {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r]))
    (len : 2 < (Z++[r]).length) (hi : cutLo r < 3) :
    copied (Z++[r])=none↔cutLo r=0 ∨ ∃ x,BadPin r x := by
  rw [blocked_iff v len]
  constructor
  · rintro (z|⟨j,s,x,_,_,_,_,b⟩)
    · exact .inl z
    · exact .inr ⟨x,b⟩
  · rintro (z|⟨x,b⟩)
    · exact .inl z
    · by_cases z : cutLo r=0
      · exact .inl z
      · obtain ⟨j,s,a,bb,c,d⟩ := low_badPin_in_base v (by omega) hi b
        exact .inr ⟨j,s,x,a,bb,c,d,b⟩

theorem low_blocked_one_impossible {r : Row×ℕ} (h : cutLo r=1) :
    ¬∃ x,BadPin r x := by
  rintro ⟨x,b⟩
  have x0 : x=0 := by have := b.2.1;omega
  have e : r.1.headD 0=0 := by have := b.1;omega
  have n : r.1≠[] := by intro p;simp [cutLo,fromEnd,p] at h
  obtain ⟨a,A,eq⟩ := List.exists_cons_of_ne_nil n
  rw [eq] at e
  have ea : a=0 := e
  exact b.2.2 (by simp [x0,eq,ea])

theorem low_cut_one_success {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r]))
    (len : 2 < (Z++[r]).length) (h : cutLo r=1) :
    (copied (Z++[r])).isSome=true := by
  apply Option.isSome_iff_ne_none.mpr
  intro b
  have e := (low_blocked_iff v len (by omega)).mp b
  rcases e with z|n
  · omega
  · exact low_blocked_one_impossible h n

theorem low_cut_two_bad_iff {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (h : cutLo r=2) :
    (∃ x,BadPin r x)↔r.1.headD 0=0 ∧ 1∉r.1 := by
  have n : r.1≠[] := by intro z;have := v.nontrivial;simp [z] at this
  obtain ⟨a,A,eq⟩ := List.exists_cons_of_ne_nil n
  constructor
  · rintro ⟨x,b⟩
    have xt : x=0∨x=1 := by have := b.2.1;omega
    rcases xt with rfl|rfl
    · have e : a=0 := by have := b.1;simpa [eq] using this
      exact (b.2.2 (by simp [eq,e])).elim
    · have e : a ≤ 1 := by simpa [eq] using b.1
      have z : a≠1 := fun e=>b.2.2 (by simp [eq,e])
      exact ⟨by simp [eq,show a=0 by omega],b.2.2⟩
  · rintro ⟨he,ni⟩
    exact ⟨1,by unfold BadPin;rw [h,he];exact ⟨by decide,by decide,ni⟩⟩

theorem low_cut_two_copy_none {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r]))
    (len : 2 < (Z++[r]).length) (h : cutLo r=2) :
    copied (Z++[r])=none↔r.1.headD 0=0 ∧ 1∉r.1 := by
  rw [low_blocked_iff v len (by omega),low_cut_two_bad_iff (rowAt_last v) h,h]
  simp

theorem cutLo_lift {i d : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    cutLo (mapRow (sh 3 d) r)=sh 3 d (cutLo r) := by
  change fromEnd (r.1.map (sh 3 d)) (r.2+2)=_
  exact fromEnd_map _ _ (by omega) v.step_fits

theorem cutHi_lift {i d : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    cutHi (mapRow (sh 3 d) r)=sh 3 d (cutHi r) := by
  change fromEnd (r.1.map (sh 3 d)) (r.2+1)=_
  exact fromEnd_map _ _ (by omega) (by have :=v.step_fits;omega)

theorem head_lift {i d : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    (mapRow (sh 3 d) r).1.headD 0=sh 3 d (r.1.headD 0) := by
  rw [head_getD,head_getD]
  exact map_getD _ _ (by have :=v.nontrivial;omega)

theorem low_bad_shift {i d : ℕ} {r : Row×ℕ} (v : RowAt i r) (lo : cutLo r < 3) :
    (∃ x,BadPin (mapRow (sh 3 d) r) x)↔∃ x,BadPin r x := by
  have head : r.1.headD 0 ≤ cutLo r := head_le_cut v.increasing v.step_fits
  have c : cutLo (mapRow (sh 3 d) r)=cutLo r := by rw [cutLo_lift v,sh,if_pos lo]
  have h : (mapRow (sh 3 d) r).1.headD 0=r.1.headD 0 := by rw [head_lift v,sh,if_pos (by omega)]
  have each (x : ℕ) (hx : x < 3) : x∈(mapRow (sh 3 d) r).1↔x∈r.1 := by
    change x∈r.1.map (sh 3 d)↔x∈r.1
    have fx : sh 3 d x=x := if_pos hx
    constructor
    · intro m
      obtain ⟨y,my,e⟩ := List.mem_map.mp m
      exact (shift_mono 3 d).injective (e.trans fx.symm) ▸ my
    · intro m
      exact List.mem_map.mpr ⟨x,m,fx⟩
  constructor
  · rintro ⟨x,a,b,n⟩
    rw [h] at a;rw [c] at b
    exact ⟨x,a,b,fun m=>n ((each x (by omega)).mpr m)⟩
  · rintro ⟨x,a,b,n⟩
    exact ⟨x,h.symm ▸ a,c.symm ▸ b,fun m=>n ((each x (by omega)).mp m)⟩

theorem low_copy_none_iff {U D : Pat} {r : Row×ℕ} (u : Valid U) (v : Valid (base++D++[r]))
    (lo : cutLo r < 3) :
    copied (inflate U (D++[r]))=none↔copied (base++D++[r])=none := by
  have rv := rowAt_last v
  have vv := inflate_valid u (by simpa only [List.append_assoc] using v)
  rw [inflate_snoc] at vv ⊢
  have l1 : 2 < (base++D++[r]).length := by simp [base]
  have l2 : 2 < (inflate U D++[mapRow (sh 3 (U.length-2)) r]).length := by
    have := u.base_len
    simp [inflate,Lift];omega
  have e : cutLo (mapRow (sh 3 (U.length-2)) r)=cutLo r := by rw [cutLo_lift rv,sh,if_pos lo]
  rw [low_blocked_iff vv l2 (e.symm ▸ lo),low_blocked_iff v l1 lo,e,low_bad_shift rv lo]

/-- Case preservation holds for EVERY valid affine inflated nonbase
suffix, even when the successful copy itself does not transport. -/
theorem case_inflate_any {U D : Pat} (u : Valid U) (v : Valid (base++D)) (ne : D≠[]) :
    Raw.case (inflate U D)=Raw.case (base++D) := by
  obtain ⟨D,r,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[r]) := by simpa only [List.append_assoc] using v
  by_cases lo : 3 ≤ cutLo r
  · exact same_case_internal u vv lo
  · have c := low_copy_none_iff u vv (by omega : cutLo r < 3)
    rw [inflate_snoc] at c
    have len := u.base_len
    have k := kind_transport (Q:=inflate U D) (Q':=base++D) (a:=3) (d:=U.length-2)
      (by decide) r (by simp [inflate,Lift];omega) (by simp [base])
    rw [inflate_snoc,←List.append_assoc]
    have l1 : (base++D++[r]).length≠2 := by simp [base]
    have l2 : (inflate U D++[mapRow (sh 3 (U.length-2)) r]).length≠2 := by simp [inflate,Lift];omega
    rw [Raw.case,if_neg l2,Raw.case,if_neg l1]
    by_cases fail : copied (base++D++[r])=none
    · rw [if_pos (c.mpr fail),if_pos fail]
    · rw [if_neg (fun h=>fail (c.mp h)),if_neg fail,k]

#print axioms low_cut_one_success
#print axioms low_cut_two_copy_none
#print axioms low_bad_shift
#print axioms case_inflate_any
end LogicUnity.CrossRepo.DotCrossRootCrossingCopy
