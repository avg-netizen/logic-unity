import LogicUnity.CrossRepo.DotIClosureCorePredecessorFiniteOlder
import LogicUnity.CrossRepo.DotIClosureCorePredecessorBandBarrier
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {a b p q z x y:Ω} {F:Finset Ω} {f:Ω → Ω}

theorem restoreBand_wide (cut:Cut a) (core:PosCoreI b) (pin:Pin a b)
    (cl:BandClosed reg b F) (ia:a∈F) (ib:b∈F)
    (copy:PosCopy b F f) (high:b≤f b) (choice:RootChoice b (f b))
    (sparse:Sparse b) (noWide:∀ p,a < p → p < b → PosCoreI p → ∀ y,¬Wide reg p y) :
    PosCopy (stepUp reg b) F (restoreBand reg b f) := by
  classical
  let g:=restoreBand reg b f
  have mono:=restoreBand_mono reg cl copy high
  have before (x) (hx:x∈F) (xb:x < b):g x=x:=by
    unfold g restoreBand
    rw [if_neg (fun H => xb.not_ge (finiteBand_ge reg H)),copy.2.1 _ hx xb]
  have fixed (x) (H:FiniteBand reg b x):g x=x:=if_pos H
  have outside (x) (H:¬FiniteBand reg b x):g x=f x:=if_neg H
  have idb:g b=b:=fixed _ (finiteBand_base reg)
  refine ⟨mono,?_,?_⟩
  · intro x hx xb
    rcases (le_of_not_gt (fun H => (cov_step reg b).2 H xb)).lt_or_eq with h|h
    · exact before _ hx h
    exact h.symm ▸ idb
  intro W l onF T
  rcases lt_or_ge W.length (l+2) with sm|len
  · exact (fact_iff_shape_of_len_lt (by simpa using sm)).mpr
      ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape T))
  let p:=W[0]'(by omega)
  let y:=W[l]'(by omega)
  have ne:W≠[]:=by intro e;simp [e] at len
  let z:=W.getLast ne
  have ip:p∈F:=onF _ (List.getElem_mem _)
  have iy:y∈F:=onF _ (List.getElem_mem _)
  have iz:z∈F:=onF _ (List.getLast_mem ne)
  have last:W.getLast?=some z:=List.getLast?_eq_some_getLast ne
  have tri:Fact [p,y,z] 1:=pivot_triple T len last
  have shape:=fact_shape T
  have pl:p≤y:=(triple_shape tri).1.le
  by_cases D:∀ w∈W,g w=f w
  · rw [List.map_congr_left D]
    exact copy.2.2 _ _ onF T
  by_cases I:∀ w∈W,g w=w
  · rw [show W.map g=W from (List.map_congr_left (g:=id) I).trans (List.map_id _)]
    exact T
  push Not at D I
  obtain ⟨u,um,un⟩:=D
  have ub:FiniteBand reg b u:=by by_contra! H; exact un (outside _ H)
  have pU:p≤u:=by
    obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp um
    exact low_of_at shape.1 hi (Nat.zero_le _) le_rfl
  have pb:p≤b:=by
    by_contra! H
    have band:=finiteBand_interval reg ub H.le pU
    obtain ⟨w,E⟩:=finiteBand_strict_successor reg band H
    exact no_triple_succ E _ _ tri
  obtain ⟨v,vm,vn⟩:=I
  have vb:¬FiniteBand reg b v:=fun H => vn (fixed _ H)
  have vhigh:b < v:=lt_of_not_ge fun h => vn (by
    rcases h.lt_or_eq with h|rfl
    · exact before _ (onF _ vm) h
    exact idb)
  have uv:u < v:=lt_of_not_ge (fun h => vb (finiteBand_interval reg ub vhigh.le h))
  have up:u∈W.dropLast:=by
    rw [←List.dropLast_append_getLast ne] at um vm
    rcases List.mem_append.mp um with h|h
    · exact h
    obtain rfl:=List.mem_singleton.mp h
    rcases List.mem_append.mp vm with m|m
    · exact (uv.not_ge (before_last (xs:=W.dropLast) (d:=W.getLast ne) (l:=l)
        (by rw [List.dropLast_append_getLast ne];exact T) _ m).le).elim
    exact (uv.ne (List.mem_singleton.mp m).symm).elim
  have pc:PosCoreI p:=core_of_reach ((reach_member T (by omega) up).trim pb (finiteBand_ge reg ub)) core
  by_cases pp:p < b
  · have fin:∃ k,z=run reg y (k+1):=by
      rcases lt_trichotomy p a with pa|eq|ap
      · have cross:=cut T len ⟨p,List.getElem_mem _,pa⟩ u up
        exact False.elim (cross.not_ge (pin.lt.le.trans (finiteBand_ge reg ub)))
      · have sp:Sparse p:=eq.symm ▸ cut.first.sparse
        have adj:=sp.triple_covBy tri
        exact ⟨0,le_antisymm (le_of_not_gt fun k => adj.2 (run_cov reg y 0).1 k)
          (le_of_not_gt fun k => (run_cov reg y 0).2 adj.1 k)⟩
      by_contra! H
      apply noWide p ap pp pc y
      intro n
      refine ⟨z,lt_of_not_ge fun k => ?_,tri⟩
      obtain ⟨j,hj,E⟩:=run_index (triple_shape tri).2 k
      exact H j E.symm
    obtain ⟨k,E⟩:=fin
    have hd:W.dropLast.head?=some p:=by
      rw [List.head?_eq_getElem?,List.getElem?_dropLast,if_pos (by omega:0<W.length-1)]
      exact List.getElem?_eq_getElem (by omega)
    have ez:W=W.dropLast++[z]:=(List.dropLast_append_getLast ne).symm
    have past:l+1≤W.dropLast.length:=by simp;omega
    have yy:(W.dropLast)[l]'(by omega)=y:=by simp [y,List.getElem_dropLast]
    have t:Fact (W.dropLast++[z]) l:=ez ▸ T
    have sub:∀ x∈W.dropLast++[z],x∈F:=by rwa [←ez]
    have rr:=older_finite_roof_restore reg core pp cl copy high t past hd sub (k:=k) (by rw [yy];exact E)
    rw [←ez] at rr
    exact rr
  have bp:p=b:=pb.eq_of_not_lt pp
  have sp:Sparse p:=bp.symm ▸ sparse
  have sz:=sparse_row T len last sp
  have adj:=sz.2
  have one:W.length=l+2:=sz.1
  have eqLast:(W.map g).getLast?=some (g z):=by rw [List.getLast?_map,last];rfl
  apply (one_pin_iff ((shape_map_iff_of_strictMonoOn mono onF).mp shape)
    (by simpa using one) eqLast).mpr
  rw [List.getElem_map,List.getElem_map]
  change Fact [g p,g y,g z] 1
  have gp:g p=p:=pb.lt_or_eq.elim (before _ ip) (fun h => h.symm ▸ idb)
  rw [gp]
  by_cases Y:FiniteBand reg b y
  · rw [fixed _ Y,fixed _ (finiteBand_succ reg Y adj)];exact tri
  by_cases yb:y < b
  · have zb:z < b:=by
      rcases (le_of_not_gt (fun H => adj.2 yb H)).lt_or_eq with h|h
      · exact h
      exact False.elim (posCoreI_not_covBy reg core (h ▸ adj))
    rw [before _ iy yb,before _ iz zb]
    exact tri
  have by':b≤y:=le_of_not_gt yb
  have Z:¬FiniteBand reg b z:=fun H => Y (finiteBand_succ_back reg H adj by')
  rw [outside _ Y,outside _ Z]
  rcases pb.lt_or_eq with pp|rfl
  · have h:=copy.2.2 [p,y,z] 1 (by simp [ip,iy,iz]) tri
    simpa only [List.map_cons,List.map_nil,copy.2.1 _ ip pp] using h
  have adj':f y⋖f z:=sparse_ancestor_preserves_adjacent cut.first.sparse pin copy ia iy iz ⟨_,tri⟩ adj
  have h:=copy.2.2 [p,y,z] 1 (by simp [ip,iy,iz]) tri
  have lift:Pin (f p) (f y):=⟨f z,by simpa only [List.map_cons,List.map_nil] using h⟩
  exact (choice.elim (fun e => e.symm ▸ lift) (fun w => w.trans lift)).at_succ adj'


#print axioms restoreBand_wide
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
