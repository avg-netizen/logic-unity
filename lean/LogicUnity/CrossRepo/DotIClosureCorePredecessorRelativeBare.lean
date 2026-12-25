import LogicUnity.CrossRepo.ImageCoreCrossingRestoreFailure
import LogicUnity.CrossRepo.ImageCoreCofinalLiftWide

/-! Pin a point from any positive cut, not merely the least positive
core, when it has no proper terminal triple rooted on the cut's
right side. The cut is used only for rows with genuinely older heads;
all high rows are checked directly. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {a b p q z:Ω} {F:Finset Ω}

def RelativeBare (a b:Ω):Prop := ∀ x,a≤x → ∀ y,¬Fact [x,y,b] 1

include reg in
theorem pin_of_relative_bare (cut:Cut a) (core:PosCoreI a) (ab:a < b)
    (bare:RelativeBare a b) : Pin a b := by
  classical
  have next:=cov_step reg b
  refine ⟨_,(triple_iff ab next.1).mpr ?_⟩
  intro F _ u
  let H:=F.filter (· < b)
  obtain ⟨f,t,m⟩:=core H
  let g (x:Ω):=if x < b then f x else a
  have le (x) (i : x ∈ F) : x ≤ b := le_of_not_gt fun v => next.2 v (u _ i)
  have hi (x) (i : x ∈ F) (v : b ≤ x) : x = b := (le _ i).antisymm v
  have lo (x) (i : x ∈ F) (v : x < b) : x ∈ H := Finset.mem_filter.mpr ⟨i,v⟩
  have low (x) (i : x ∈ F) (v : x < b) : g x < a := (if_pos v).trans_lt (m _ (lo _ i v))
  have mono (x) (i : x ∈ F) (y) (j : y ∈ F) (v : x < y) : g x < g y := by
    have xb := v.trans_le (le _ j)
    rcases (le _ j).lt_or_eq with yb|yb
    · simp only [g,if_pos xb,if_pos yb]
      exact t.1 _ (lo _ i xb) _ (lo _ j yb) v
    rw [yb,show g b = a from if_neg (lt_irrefl _)]
    exact low _ i xb
  have fix (x) (i : x ∈ F) (v : x < a) : g x = x :=
    (if_pos (v.trans ab)).trans (t.2.1 _ (lo _ i (v.trans ab)) v)
  have copy:PosCopy a F g:=by
    refine ⟨mono,fix,fun zs l onF T=>?_⟩
    rcases lt_or_ge zs.length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
        ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape T))
    have ne:zs≠[]:=by intro e;simp [e] at n
    have last:=List.getLast?_eq_some_getLast ne
    have less:=before_last (xs:=zs.dropLast) (d:=zs.getLast ne) (l:=l)
      (by rw [List.dropLast_append_getLast ne];exact T)
    rcases (le _ (onF _ (List.getLast_mem ne))).lt_or_eq with hb|hb
    · have mem:∀ z∈zs,z∈H:=fun z j=>lo z (onF _ j) (by
        rw [←List.dropLast_append_getLast ne] at j
        rcases List.mem_append.mp j with j|j
        · exact (less _ j).trans hb
        · exact (List.mem_singleton.mp j).trans_lt hb)
      have e:zs.map g=zs.map f:=List.map_congr_left (fun z j=>if_pos (Finset.mem_filter.mp (mem _ j)).2)
      rw [e]
      exact t.2.2 _ _ mem T
    have eq:zs.getLast ne=b:=hb
    have lastB:zs.getLast?=some b:=by rw [last,eq]
    have head:zs[0]'(by omega)<a:=by
      by_contra! no
      exact bare _ no _ (pivot_triple T n lastB)
    have all:∀ x∈zs.dropLast,x<a:=fun x j=>cut T n ⟨_,List.getElem_mem _,head⟩ x j
    have map:zs.dropLast.map g=zs.dropLast:=
      (List.map_congr_left (g:=id) (fun x j=>fix _ (onF _ (List.mem_of_mem_dropLast j)) (all _ j))).trans (List.map_id _)
    have orig:Fact (zs.dropLast++[b]) l:=by rw [←eq,List.dropLast_append_getLast ne];exact T
    have moved:= (cut_interval cut ⟨ab.le,Local.of_covers core⟩ le_rfl ab.le all).mp orig
    rw [←List.dropLast_append_getLast ne,List.map_append,map,List.map_singleton,eq,show g b=a from if_neg (lt_irrefl _)]
    exact moved
  exact ⟨g,copy,if_neg (lt_irrefl _),fun x i=>by
    rcases (le _ i).lt_or_eq with h|h
    · exact (low _ i h).trans (ab.trans next.1)
    rw [h,show g b=a from if_neg (lt_irrefl _)]
    exact ab.trans next.1⟩

include reg in
theorem nonpin_relative_terminal (cut:Cut a) (core:PosCoreI a) (ab:a < b)
    (N:¬Pin a b) : ∃ p q,a≤p∧Fact [p,q,b] 1 := by
  by_contra! H
  exact N (pin_of_relative_bare reg cut core ab (fun x xa y=>H x y xa))

include reg in
theorem nonpin_at_limit (cut:Cut a) (core:PosCoreI a) (ab:a < b)
    (lim:∀ z,¬z⋖b) (N:¬Pin a b) : ∃ p q,a<p∧Fact [p,q,b] 1∧¬Sparse p := by
  obtain ⟨p,q,ap,T⟩:=nonpin_relative_terminal reg cut core ab N
  have ns:¬Sparse p:=fun H=>lim q (H.triple_covBy T)
  exact ⟨p,q,ap.lt_of_ne (fun e=>ns (e ▸ cut.first.sparse)),T,ns⟩

#print axioms pin_of_relative_bare
#print axioms nonpin_at_limit
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
