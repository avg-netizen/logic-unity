import LogicUnity.CrossRepo.DotIClosureCorePredecessorImmediateRoof
import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidthTree
import LogicUnity.CrossRepo.ImageCoreCrestBlockExact
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownReach

/-! Restore the entire finite-successor band of a positive core at once.
The sparse incoming ancestor protects every outgoing adjacent pin even
when the anchor itself moves. All other affected nontrivial rows must
have an older core head, not merely an arbitrary head or a long tail. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {a b p q z x y:Ω} {F:Finset Ω} {f:Ω → Ω}

def FiniteBand (b x:Ω):Prop := ∃ n,x=run reg b n

def BandClosed (b:Ω) (F:Finset Ω):Prop :=
  ∀ n,run reg b n∈F → ∀ m≤n,run reg b m∈F

open Classical in
noncomputable def restoreBand (b:Ω) (f:Ω → Ω) (x:Ω):Ω :=
  if FiniteBand reg b x then x else f x

include reg in
theorem finiteBand_base : FiniteBand reg b b:=⟨0,rfl⟩

theorem finiteBand_ge (H:FiniteBand reg b x):b≤x:=by
  obtain ⟨n,rfl⟩:=H
  exact run_ge reg _ _

theorem finiteBand_interval (H:FiniteBand reg b y) (bx:b≤x) (xy:x≤y):FiniteBand reg b x:=by
  obtain ⟨n,rfl⟩:=H
  obtain ⟨m,_,e⟩:=run_member bx xy
  exact ⟨m,e.symm⟩

theorem finiteBand_succ (H:FiniteBand reg b x) (E:x⋖y):FiniteBand reg b y:=by
  obtain ⟨n,rfl⟩:=H
  exact ⟨n+1,le_antisymm (le_of_not_gt fun k => E.2 (run_cov reg b n).1 k)
    (le_of_not_gt fun k => (run_cov reg b n).2 E.1 k)⟩

theorem finiteBand_succ_back (H:FiniteBand reg b y) (E:x⋖y) (bx:b≤x):FiniteBand reg b x:=
  finiteBand_interval reg H bx E.1.le

theorem finiteBand_strict_successor (H:FiniteBand reg b x) (bx:b < x):∃ y,y⋖x:=by
  obtain ⟨n,E⟩:=H
  cases n with
  | zero =>
    have e:x=b:=by simpa [run] using E
    exact False.elim (bx.ne e.symm)
  | succ n => exact ⟨_,E.symm ▸ run_cov reg b n⟩

theorem bandCopy_lower (cl:BandClosed reg b F) (copy:PosCopy b F f) (high:b≤f b)
    (hx:x∈F) (band:FiniteBand reg b x):x≤f x:=by
  obtain ⟨n,rfl⟩:=band
  apply run_le_of_map reg (n:=n) ?_ high
  intro i hi
  exact copy.1 _ (cl n hx i hi.le) _ (cl n hx (i+1) (by omega)) (run_cov reg b i).1

theorem restoreBand_mono (cl:BandClosed reg b F) (copy:PosCopy b F f) (high:b≤f b) :
    ∀ x∈F,∀ y∈F,x < y → restoreBand reg b f x < restoreBand reg b f y := by
  classical
  intro x hx y hy xy
  unfold restoreBand
  by_cases X:FiniteBand reg b x <;> by_cases Y:FiniteBand reg b y
  · simp only [if_pos X,if_pos Y];exact xy
  · rw [if_pos X,if_neg Y]
    exact (bandCopy_lower reg cl copy high hx X).trans_lt (copy.1 _ hx _ hy xy)
  · rw [if_neg X,if_pos Y]
    have xb:x < b:=lt_of_not_ge (fun v => X (finiteBand_interval reg Y v xy.le))
    rw [copy.2.1 _ hx xb];exact xy
  · rw [if_neg X,if_neg Y];exact copy.1 _ hx _ hy xy

theorem sparse_ancestor_preserves_adjacent (sp:Sparse a) (pin:Pin a b)
    (copy:PosCopy b F f) (ia:a∈F) (iy:y∈F) (iz:z∈F)
    (p:Pin b y) (adj:y⋖z):f y⋖f z:=by
  have h:Fact [a,y,z] 1:=(pin.trans p).at_succ adj
  have T:=copy.2.2 [a,y,z] 1 (by simp [ia,iy,iz]) h
  simp only [List.map_cons,List.map_nil,copy.2.1 _ ia pin.lt] at T
  exact sp.triple_covBy T

theorem restoreBand_positive (cut:Cut a) (core:PosCoreI b) (pin:Pin a b)
    (cl:BandClosed reg b F) (ia:a∈F) (ib:b∈F)
    (copy:PosCopy b F f) (high:b≤f b) (choice:RootChoice b (f b))
    (sparse:∀ p,a < p → p≤b → PosCoreI p → Sparse p) :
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
  have sp:Sparse p:=by
    rcases lt_trichotomy p a with pa|rfl|ap
    · have cross:=cut T len ⟨p,List.getElem_mem _,pa⟩ u up
      exact False.elim (cross.not_ge (pin.lt.le.trans (finiteBand_ge reg ub)))
    · exact cut.first.sparse
    · exact sparse _ ap pb pc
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

#print axioms restoreBand_positive
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
