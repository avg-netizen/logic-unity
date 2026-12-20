import LogicUnity.CrossRepo.ImageCoreCofinalLiftOffsetAlignment

/-!
# Full signed copying after changing the offsets

Given a replacement of successor indices and a table of vertex
weights matching all observed triples, the construction gives an
actual signed copy provided there is no true completion. Neither
the old gap lengths nor their order need to be preserved in general.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


variable {reg : Reg Ω} {B : Ω → Ω} {i j w : Ω → ℕ} {P : Ω → Ω → Prop}

namespace OffsetMap
variable (o : OffsetMap G B i j) (s : FreeRuns reg G B i)
  (v : WeightedForest reg F (G.image B) a b d P w f)
  (t : Generated reg c G) (sep : Separates c Set.univ)
local notation "g" => placeSegments reg f B j
include o s v t sep

theorem signed (high : ∀ x ∈ G, d ≤ x) (table : RunTable G B j w)
    (eq : P = Desc) (no : ¬HasCompletion G) : Copy d G g := by
  subst P
  have mono := o.placed_strict s v
  refine ⟨mono,fun _ i e => (e.not_ge (high _ i)).elim,?_⟩
  intro zs l sub
  have sh := shape_map_iff_of_strictMonoOn (h:=g) (l:=l) mono sub
  rcases lt_or_ge zs.length (l+2) with e|e
  · rw [fact_iff_shape_of_len_lt e,fact_iff_shape_of_len_lt (by simpa using e)]
    exact sh
  by_cases h : ShapedFacts.Shape zs l
  case neg => exact iff_of_false (fun k => h (fact_shape k)) (fun k => h (sh.mpr (fact_shape k)))
  have ne : zs ≠ [] := by intro k; simp [k] at e
  let z := zs.getLast ne
  let x := zs[0]'(by omega)
  let y := zs[l]'(by omega)
  have last : zs.getLast? = some z := List.getLast?_eq_some_getLast ne
  have last' : (zs.map g).getLast? = some (g z) := by rw [List.getLast?_map,last]; rfl
  have e' : l+2 ≤ (zs.map g).length := by simpa using e
  have jz := sub _ (List.getLast_mem ne)
  have jx : x ∈ G := sub _ (List.getElem_mem _)
  have jy : y ∈ G := sub _ (List.getElem_mem _)
  have xy : x < y := List.pairwise_iff_getElem.mp h.1 _ _ _ _ h.2.1
  have yz : y < z := by
    unfold z;rw [List.getLast_eq_getElem ne]
    exact List.pairwise_iff_getElem.mp h.1 _ _ _ _ (by omega)
  have sign := (o.triple s v table.1 jx jy jz xy yz).trans (table.2 _ jx _ jy _ jz xy yz).symm
  by_cases p : Fact [x,y,z] 1
  case neg =>
    refine iff_of_false (fun q => p (pivot_triple q e last)) (fun q => p (sign.mp ?_))
    have u := pivot_triple q e' last'
    rw [List.getElem_map,List.getElem_map] at u
    exact u
  obtain ⟨m,q⟩ := s.finite.gap jx jy jz p
  obtain ⟨ey,ez⟩ := s.starts _ jx _ jy _ jz p
  have jpos : j z ≠ 0 := fun r => yz.ne (ez.symm.trans ((o.base s jz).mp r))
  obtain ⟨n,rj⟩ := Nat.exists_eq_succ_of_ne_zero jpos
  have q' : run reg (g y) (n+1) = g z := by
    rw [o.at_base s jy ey,placeSegments,ez,rj]
  have l₀ : zs.getLast? = some (run reg y (m+1)) := by rw [q];exact last
  have l₁ : (zs.map g).getLast? = some (run reg ((zs.map g)[l]'(by omega)) (n+1)) := by
    rw [List.getElem_map,q'];exact last'
  by_cases r : Suitable zs l
  · have w : Suitable (zs.map g) l := by simpa [Suitable] using r
    refine iff_of_false (fun k => no ⟨_,_,sub,k,r⟩) ?_
    intro k
    have j := finite_completion_adjacent k w l₁
    rw [List.getElem_map,List.getElem_map] at j
    have active (z) : ¬z ⋖ g y := by
      rw [o.at_base s jy ey,← ey]
      exact v.active (Finset.mem_image_of_mem _ jy) z
    exact (run_below reg (mono _ jx _ jy xy) active _).ne j
  have r' : ¬Suitable (zs.map g) l := by simpa [Suitable] using r
  rw [finite_row_iff h e l₀ r,finite_row_iff (sh.mp h) e' l₁ r',
    List.getElem_map,List.getElem_map]
  have u : Width reg n (g x) (g y) ↔ Width reg m x y := by
    rw [width_iff,width_iff,q,q'];exact sign
  exact and_congr u.symm (and_congr (o.aligned_iff s v t sep sub jx jy jz p q rj) (by simp))


end OffsetMap

local notation "D" => leastPosCoreI reg

theorem OffsetMap.clearLift (o : OffsetMap G B i j) (s : FreeRuns reg G B i)
    (t : Generated reg D G) (table : RunTable G B j w) (no : ¬HasCompletion G) :
    ClearLift D G := by
  intro F low b bd
  obtain ⟨p,v,l,r⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨a,f,u⟩ := (desc_forest (G.image B)).weighted reg w (fun _ i => (r _ i).1) v
  let g := placeSegments reg f B j
  have c : Copy D G g := o.signed s u t (separates_D reg) t.high table rfl no
  have e (x) (m : x ∈ G) : Inside F p D (g x) :=
    u.inside _ (Finset.mem_image_of_mem _ m) _ (table.1 _ m)
  have clear : Clear D (G.image g) := by
    intro x m y _ h
    obtain ⟨z,q,rfl⟩ := Finset.mem_image.mp m
    have h' : Cap reg (w (B z)) (g z) := by
      unfold g placeSegments
      cases j z with
      | zero => exact u.cap _ (Finset.mem_image_of_mem _ q)
      | succ z => exact fun _ t => t.pin.no_prev _ (run_cov reg _ z)
    apply h'.no_limit _ _ h
    intro r t
    obtain ⟨_,p,q⟩ := leastPosCoreI_isLimit reg t.1
    exact t.2 p q
  obtain ⟨h,q,m,y,z⟩ := clear_of_tests reg r v t.high c
    (fun _ o => ⟨(e _ o).1,(e _ o).2.1⟩) (fun _ o => (e _ o).2.2) clear
  exact ⟨h,q,m,fun _ o => ⟨l.trans_lt (y _ o).1,(y _ o).2⟩,z⟩

theorem FreeRuns.top_lift (s : FreeRuns reg G B i) (t : Generated reg D G)
    (bound : ∀ z ∈ G, i z ≤ n+1) (fill : Filled G B i n)
    (k : NestedWidth reg (G.image B) n) (no : ¬HasCompletion G) : ClearLift D G := by
  obtain ⟨_,_,h,r⟩ := s.top_table bound fill k
  exact (h.offsetMap s).clearLift s t r no


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.OffsetMap.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.OffsetMap.clearLift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.top_lift

