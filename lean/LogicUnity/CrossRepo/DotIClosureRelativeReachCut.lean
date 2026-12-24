import LogicUnity.CrossRepo.DotIClosureRelativeReachTerminal
import LogicUnity.CrossRepo.DotIClosureSignedSpliceActualCut

namespace LogicUnity.CrossRepo.DotIClosureRelativeReach
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {p q r d z b c a t : Ω} {xs zs : List Ω} {l k : ℕ}
variable {U : Ultrafilter (Ω→Ω)}

/-- At a bounded head, terminal signs are constant along any
reachable roof interval outside the whole bounded reach region,
even for arbitrary proper lists. -/
theorem terminal_along_reach (N:¬PosCoreI p) (B:reachBound reg p≤t)
    (R:Reach t q) (hd:xs.head?=some p) (len:l+2≤(xs++[q]).length) :
    Fact (xs++[q]) l ↔ Fact (xs++[t]) l := by
  have pt: p≤t:=(reachBound_global_mem reg N).1.le.trans B
  have stop:¬Reach p t:=fun Q=>((global_reach_iff reg N).mp Q).2.not_ge B
  have safe : Safe p t := safe_of_stop pt stop
  have lo (y:Ω) (T:Fact (xs++[y]) l) : ∀ z∈xs,z<t := by
    intro z hz
    have Q:=fact_head_reach (b:=p) T (by simpa using len) (by
      obtain ⟨W,e⟩:=List.head?_eq_some_iff.mp hd;rw [e];simp)
      (z:=z) (by simpa using hz)
    exact ((global_reach_iff reg N).mp Q).2.trans_le B
  exact ⟨fun T=>(R.interval R.1 le_rfl safe hd (lo q T)).mp T,
    fun T=>(R.interval R.1 le_rfl safe hd (lo t T)).mpr T⟩

/-- A finite native crossing above the split supplies a genuine
Reach interval in each actual image. No global morphism or
first-order elementarity of Reach is assumed. -/
theorem high_crossing_reach (v:SignedLimit b S U)
    (ct:c≤t) (tq:t<q) (qy:q≤z)
    (T:Fact zs k) (len:k+2≤zs.length) (head:zs.head?=some t)
    (proper:z∈zs.dropLast) :
    Reach t q ∧ ∀ᶠ f in U.toFilter,Reach (spliceAt c id f t) (spliceAt c id f q) := by
  classical
  have tmem:t∈zs:=List.mem_of_head? head
  have zmem:z∈zs:=List.mem_of_mem_dropLast proper
  have R:=fact_head_reach T len head proper
  refine ⟨R.trim tq.le qy,?_⟩
  have H:=v (insert q zs.toFinset)
  refine H.mono ?_
  intro f J
  have cp:=J.1
  have fT:Fact (zs.map f) k:=
    (cp.2.2 zs k (fun x hx=>Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))).mp T
  have hd:(zs.map f).head?=some (f t):=by simp [List.head?_map,head]
  have FR:=fact_head_reach fT (by simpa using len) hd (z:=f z)
    (by rw [←List.map_dropLast];exact List.mem_map_of_mem proper)
  have ftq:f t≤f q:=(cp.1 t (Finset.mem_insert_of_mem (List.mem_toFinset.mpr tmem))
    q (Finset.mem_insert_self _ _) tq).le
  have fqz:f q≤f z:=qy.eq_or_lt.elim (fun e=>le_of_eq (congrArg f e))
    (fun e=>(cp.1 q (Finset.mem_insert_self _ _) z
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr zmem)) e).le)
  simpa [spliceAt,not_lt.mpr ct,not_lt.mpr (ct.trans tq.le)] using FR.trim ftq fqz

/-- Any least discrepancy with a noncore head is a RELATIVE CUT
above the explicit threshold max(c, B(p), pullBound(B(p))). No
native row starting in that interval can have a proper point at
or above the defect roof. This uses actual signed maps on extended
finite support and applies without a later positive core. -/
theorem least_defect_no_high_crossing
    (u:BlockSplit reg b c U) (v:SignedLimit b S U) (E:EvExact c q U)
    (N:¬PosCoreI p) (pc:p<c) (hd:xs.head?=some p)
    (len:l+2≤(xs++[q]).length) (low:∀ z∈xs,z<q)
    (C:∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f)
    (Bs:reachBound reg p<S)
    (ct:c≤t) (Bt:reachBound reg p≤t) (Pt:pullBound reg U (reachBound reg p)≤t)
    (tq:t<q) (qy:q≤z) (T:Fact zs k) (len':k+2≤zs.length)
    (head:zs.head?=some t) (proper:z∈zs.dropLast) : False := by
  have ⟨R,J⟩:=high_crossing_reach reg v ct tq qy T len' head proper
  have h:∀ᶠ f in U.toFilter,reachBound reg p≤spliceAt c id f t:=
    (v.pull_high reg (v.pull_lt reg Bs) Pt).mono fun f H=>by
      simpa [spliceAt,not_lt.mpr ct] using H
  have eq:=E (xs++[t]) l (by
    intro z hz;rcases List.mem_append.mp hz with j|j
    · exact low _ j
    · exact (List.mem_singleton.mp j) ▸ tq)
  obtain ⟨f,C',L,Q,B⟩:=(C.and (eq.and (J.and h))).exists
  let g:=spliceAt c id f
  have hh:(xs.map g).head?=some p:=by simp [g,List.head?_map,hd,spliceAt,pc]
  have src:=terminal_along_reach reg N Bt R hd len
  have img:=terminal_along_reach reg N B Q hh (by simpa using len)
  simp only [Changed,List.map_append,List.map_singleton] at C'
  simp only [List.map_append,List.map_singleton] at L
  exact C' (src.trans (L.trans img.symm))

/-- In particular the entire high region has a relative cutoff at
the least defect, not just a missing individual pin. -/
theorem least_defect_relative_cut
    (u:BlockSplit reg b c U) (v:SignedLimit b S U) (E:EvExact c q U)
    (N:¬PosCoreI p) (pc:p<c) (hd:xs.head?=some p)
    (len:l+2≤(xs++[q]).length) (low:∀ z∈xs,z<q)
    (C:∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f)
    (Bs:reachBound reg p<S) :
    ∀ zs k t, Fact zs k→ k+2≤zs.length→zs.head?=some t→
      max c (max (reachBound reg p) (pullBound reg U (reachBound reg p)))≤t→
      t<q→∀ z∈zs.dropLast,z<q := by
  intro zs k t J len' head U' tq z Z
  have ct:= (le_max_left c (max (reachBound reg p) (pullBound reg U (reachBound reg p)))).trans U'
  have Bt:= (le_max_left (reachBound reg p) (pullBound reg U (reachBound reg p))).trans
    ((le_max_right c _).trans U')
  have Pt:= (le_max_right (reachBound reg p) (pullBound reg U (reachBound reg p))).trans
    ((le_max_right c _).trans U')
  exact lt_of_not_ge fun qz=>least_defect_no_high_crossing reg u v E N pc hd len low C Bs ct Bt Pt tq qz J len' head Z

#print axioms terminal_along_reach
#print axioms high_crossing_reach
#print axioms least_defect_no_high_crossing
#print axioms least_defect_relative_cut
end LogicUnity.CrossRepo.DotIClosureRelativeReach
