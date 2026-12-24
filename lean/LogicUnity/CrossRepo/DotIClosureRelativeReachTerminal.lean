import LogicUnity.CrossRepo.DotIClosureRelativeReachActual
import LogicUnity.CrossRepo.DotIClosureSignedSpliceEvExact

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
variable {p q r d z b c a t : Ω} {xs : List Ω} {l : ℕ}
variable {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

/-- Full terminal sign is globally constant above a positive core
for a noncore head, even for malformed proper lists: either all
proper positions lie below d, or truth at either roof is impossible. -/
theorem terminal_unrestricted (N:¬PosCoreI p) (pd:p<d) (D:PosCoreI d)
    (hd:xs.head?=some p) (len:l+2≤(xs++[q]).length) (dq:d≤q) (dr:d≤r) :
    Fact (xs++[q]) l ↔ Fact (xs++[r]) l := by
  have hd' (y:Ω):(xs++[y]).head?=some p:=by
    obtain ⟨W,rfl⟩:=List.head?_eq_some_iff.mp hd
    simp
  have lo (y:Ω) (T:Fact (xs++[y]) l) : ∀ z∈xs,z<d := by
    intro z hz
    have R:=fact_head_reach T (by simpa using len) (hd' y)
      (z:=z) (by simpa using hz)
    by_contra! B
    exact N (core_of_reach_core (R.trim pd.le B) D)
  constructor
  · intro T
    exact (terminal_above_core N pd D hd (lo q T) dr).mpr
      ((terminal_above_core N pd D hd (lo q T) dq).mp T)
  · intro T
    exact (terminal_above_core N pd D hd (lo r T) dq).mpr
      ((terminal_above_core N pd D hd (lo r T) dr).mp T)

/-- If the separating boundary itself is a positive core, every
mixed nontrivial row with a noncore head below it is automatically
signed-exact, regardless of the higher proper list and full completion.
The high part may be any ordered map on the indicated high side. -/
theorem positive_boundary_exact (N:¬PosCoreI p) (pc:p<c) (C:PosCoreI c)
    (hd:xs.head?=some p) (len:l+2≤(xs++[q]).length)
    (cq:c≤q) (f:Ω→Ω) (high:∀ z∈xs++[q],c≤z→c≤f z) :
    Fact (xs++[q]) l ↔ Fact ((xs++[q]).map (spliceAt c id f)) l := by
  let h:=spliceAt c id f
  have hq:c≤h q:=by simpa [h,spliceAt,not_lt.mpr cq] using high q (by simp) cq
  have hdmap:(xs.map h).head?=some p:=by simp [h,List.head?_map,hd,spliceAt,pc]
  have all (T:Fact (xs++[q]) l) : ∀ z∈xs,z<c := by
    intro z hz
    have R:=fact_head_reach (b:=p) T len (by
      obtain ⟨W,e⟩:=List.head?_eq_some_iff.mp hd; rw [e];simp)
      (z:=z) (by simpa using hz)
    exact lt_of_not_ge fun Z=>N (core_of_reach_core (R.trim pc.le Z) C)
  have other (T:Fact (xs.map h++[h q]) l) : ∀ z∈xs,z<c := by
    intro z hz
    by_contra! Z
    have R:=fact_head_reach (b:=p) T (by simpa using len) (by
      obtain ⟨W,e⟩:=List.head?_eq_some_iff.mp hdmap;rw [e];simp)
      (z:=h z) (by simpa using List.mem_map_of_mem (f:=h) hz)
    have Y:c≤h z:=by simpa [h,spliceAt,not_lt.mpr Z] using high z (by simp [hz]) Z
    exact N (core_of_reach_core (R.trim pc.le Y) C)
  have eq (lo:∀ z∈xs,z<c):xs.map h=xs :=
    (List.map_congr_left (g:=id) (fun z hz=>if_pos (lo z hz))).trans (List.map_id _)
  change Fact (xs++[q]) l ↔ Fact ((xs++[q]).map h) l
  rw [List.map_append,List.map_singleton]
  exact ⟨fun T=>by rw [eq (all T)];exact (terminal_unrestricted N pc C hd len cq hq).mp T,
    fun T=>by have A:=other T;rw [eq A] at T;exact (terminal_unrestricted N pc C hd len cq hq).mpr T⟩

/-- A least native source defect headed by a noncore point cannot
lie strictly above any earlier roof t for which both the source and
its actual spliced image already lie above a positive core d.
This is a bound for all arities, for either sign. -/
theorem least_defect_before_stable_roof (u:BlockSplit reg b c U)
    (v:SignedLimit b S U) (E:EvExact c q U)
    (N:¬PosCoreI p) (pc:p<c) (pd:p<d) (D:PosCoreI d)
    (hd:xs.head?=some p) (len:l+2≤(xs++[q]).length)
    (low:∀ z∈xs,z<q) (dt:d≤t)
    (high:∀ᶠ f in U.toFilter,d≤spliceAt c id f t)
    (C:∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f) :
    q≤t := by
  by_contra! tq
  have eq:=E (xs++[t]) l (by
    intro z hz;rcases List.mem_append.mp hz with j|j
    · exact low _ j
    · exact (List.mem_singleton.mp j) ▸ tq)
  have mono:=splice_mono_event reg u v ({t,q} : Finset Ω)
  obtain ⟨f,C',A,M,HD⟩:=(C.and (eq.and (mono.and high))).exists
  let h:=spliceAt c id f
  have dhq:d≤h q:=HD.trans (M t (by simp) q (by simp) tq).le
  have ht:(xs.map h).head?=some p:=by simp [h,List.head?_map,hd,spliceAt,pc]
  have src:=terminal_unrestricted N pd D hd len (dt.trans tq.le) dt
  have img:=terminal_unrestricted N pd D ht (q:=h q) (r:=h t)
    (by simpa using len) dhq HD
  simp only [Changed,List.map_append,List.map_singleton] at C'
  simp only [List.map_append,List.map_singleton] at A
  exact C' (src.trans (A.trans img.symm))

/-- The bound is explicit in the actual inverse boundary map. If
the head has any positive core strictly above it but below S, the
least discrepancy roof is strictly INTERNAL to the signed stage. -/
theorem least_defect_core_cap (u:BlockSplit reg b c U)
    (v:SignedLimit b S U) (E:EvExact c q U)
    (N:¬PosCoreI p) (pc:p<c) (pd:p<d) (D:PosCoreI d) (ds:d<S)
    (hd:xs.head?=some p) (len:l+2≤(xs++[q]).length)
    (low:∀ z∈xs,z<q)
    (C:∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f) :
    q≤max c (max d (pullBound reg U d)) ∧ q<S := by
  let T:=max c (max d (pullBound reg U d))
  have tS:T<S:=max_lt u.internal (max_lt ds (v.pull_lt reg ds))
  have dt:d≤T:=(le_max_left _ _).trans (le_max_right _ _)
  have ct:c≤T:=le_max_left _ _
  have pt:pullBound reg U d≤T:=(le_max_right _ _).trans (le_max_right _ _)
  have h:∀ᶠ f in U.toFilter,d≤spliceAt c id f T:=
    (v.pull_high reg (v.pull_lt reg ds) pt).mono fun f K=>by
      simpa [spliceAt,not_lt.mpr ct] using K
  have B:=least_defect_before_stable_roof reg u v E N pc pd D hd len low dt h C
  exact ⟨B,B.trans_lt tS⟩

#print axioms terminal_unrestricted
#print axioms positive_boundary_exact
#print axioms least_defect_before_stable_roof
#print axioms least_defect_core_cap
end LogicUnity.CrossRepo.DotIClosureRelativeReach
