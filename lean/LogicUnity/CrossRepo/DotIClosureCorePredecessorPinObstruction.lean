import LogicUnity.CrossRepo.DotIClosureCorePredecessorWideBarrier

/-! A positive core can put a high point back at itself whenever
all genuine facts ending there have old proper coordinates and
survive roof truncation. Non-suitable rows survive automatically.
Thus a missing root pin has a real crossing or a suitable terminal
loss, not an unspecified failure of embedding recovery. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {a b t p q:Ω}

include reg in
theorem positive_core_pin_of_terminal_compat (core:PosCoreI b) (bt:b < t)
    (tests:∀ W l,l+1≤W.length → Fact (W++[t]) l →
      (∀ x∈W,x < b)∧Fact (W++[b]) l) :
    Pin b t := by
  classical
  have next:=cov_step reg t
  refine ⟨_,(triple_iff bt next.1).mpr ?_⟩
  intro F _ u
  let H:=F.filter (· < t)
  obtain ⟨f,k,m⟩:=core H
  let g (x:Ω):=if x < t then f x else b
  have le (x) (i : x ∈ F) : x ≤ t := le_of_not_gt fun v => next.2 v (u _ i)
  have lo (x) (i : x ∈ F) (v : x < t) : x ∈ H := Finset.mem_filter.mpr ⟨i,v⟩
  have low (x) (i : x ∈ F) (v : x < t) : g x < b := (if_pos v).trans_lt (m _ (lo _ i v))
  have mono (x) (i : x ∈ F) (y) (j : y ∈ F) (v : x < y) : g x < g y := by
    have xt := v.trans_le (le _ j)
    rcases (le _ j).lt_or_eq with yt|yt
    · simp only [g,if_pos xt,if_pos yt]
      exact k.1 _ (lo _ i xt) _ (lo _ j yt) v
    rw [yt,show g t = b from if_neg (lt_irrefl _)]
    exact low _ i xt
  have fix (x) (i : x ∈ F) (v : x < b) : g x = x :=
    (if_pos (v.trans bt)).trans (k.2.1 _ (lo _ i (v.trans bt)) v)
  have copy:PosCopy b F g:=by
    refine ⟨mono,fix,fun zs l onF T => ?_⟩
    rcases lt_or_ge zs.length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
        ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape T))
    have ne:zs≠[]:=by intro e;simp [e] at n
    have less:=before_last (xs:=zs.dropLast) (d:=zs.getLast ne) (l:=l)
      (by rw [List.dropLast_append_getLast ne];exact T)
    rcases (le _ (onF _ (List.getLast_mem ne))).lt_or_eq with hb|hb
    · have mem:∀ z∈zs,z∈H:=fun z j => lo z (onF _ j) (by
        rw [←List.dropLast_append_getLast ne] at j
        rcases List.mem_append.mp j with j|j
        · exact (less _ j).trans hb
        · exact (List.mem_singleton.mp j).trans_lt hb)
      have e:zs.map g=zs.map f:=List.map_congr_left (fun z j => if_pos (Finset.mem_filter.mp (mem _ j)).2)
      rw [e]
      exact k.2.2 _ _ mem T
    have orig:Fact (zs.dropLast++[t]) l:=by rw [←hb,List.dropLast_append_getLast ne];exact T
    obtain ⟨all,good⟩:=tests zs.dropLast l (by simp;omega) orig
    have map:zs.dropLast.map g=zs.dropLast:=
      (List.map_congr_left (g:=id) (fun x j => fix _ (onF _ (List.mem_of_mem_dropLast j)) (all _ j))).trans (List.map_id _)
    rw [←List.dropLast_append_getLast ne,List.map_append,map,List.map_singleton,hb,show g t=b from if_neg (lt_irrefl _)]
    exact good
  exact ⟨g,copy,if_neg (lt_irrefl _),fun x i => by
    rcases (le _ i).lt_or_eq with e|e
    · exact (low _ i e).trans (bt.trans next.1)
    rw [e,show g t=b from if_neg (lt_irrefl _)]
    exact bt.trans next.1⟩

include reg in
theorem nonpin_core_actual (core:PosCoreI b) (bt:b < t) (N:¬Pin b t) :
    (∃ W l z,l+1≤W.length∧Fact (W++[t]) l∧z∈W∧b≤z) ∨
    (∃ W l, Suitable (W++[t]) l∧Fact (W++[t]) l∧
      (∀ z∈W,z < b)∧¬Fact (W++[b]) l) := by
  by_contra! no
  apply N
  apply positive_core_pin_of_terminal_compat reg core bt
  intro W l ln T
  have low:∀ z∈W,z < b:=fun z hz=>no.1 W l z ln T hz
  refine ⟨low,?_⟩
  by_cases su:Suitable (W++[t]) l
  · exact no.2 W l su T low
  have H:=fact_truncate_to_posCoreI core T su (by simpa) (by simp) (by simpa using bt.le)
  simpa using H

#print axioms positive_core_pin_of_terminal_compat
#print axioms nonpin_core_actual
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
