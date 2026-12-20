import LogicUnity.CrossRepo.ImageCoreCofinalLiftFreeRunPlacement

/-!
# The finite distances that a true row can actually test

After separating the free entries, every offset needed by a true
triple is still available at its head and pivot. In particular all
aligned rows have the same tests in both directions. A completion
cannot be created, because its pivot would have to be a successor
of its head in the target.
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


variable {reg : Reg Ω} {B : Ω → Ω} {i w : Ω → ℕ} {P : Ω → Ω → Prop}

def HasCompletion (G : Finset Ω) :=
  ∃ zs l, (∀ x ∈ zs, x ∈ G) ∧ Fact zs l ∧ Suitable zs l

namespace FreeRuns
variable (s : FreeRuns reg G B i) (v : WeightedForest reg F (G.image B) a b d P w f)
  (t : Generated reg c G) (sep : Separates c Set.univ)
local notation "g" => placeSegments reg f B i
include s

theorem upper_segment (jx : x ∈ G) (jy : y ∈ G) (jz : z ∈ G) (p : Fact [x,y,z] 1)
    (jr : r ∈ G) (l : y ≤ r) (u : r ≤ z) : B r = y := by
  obtain ⟨e,q⟩ := s.starts _ jx _ jy _ jz p
  exact ((s.mono jr jz u).trans_eq q).antisymm (e.ge.trans (s.mono jy jr l))

include v t sep

theorem aligned_iff (sub : ∀ x ∈ zs, x ∈ G) (jx : x ∈ G) (jy : y ∈ G)
    (jz : z ∈ G) (p : Fact [x,y,z] 1) (e : run reg y (m+1) = z) :
    Aligned reg zs l m x y ↔ Aligned reg (zs.map g) l m (g x) (g y) := by
  have mem (k q) (j : zs.dropLast[k]? = some q) :=
    sub _ (List.mem_of_mem_dropLast (List.mem_of_getElem? j))
  constructor
  · intro h k u r j q
    simp only [← List.map_dropLast,List.getElem?_map,Option.map_eq_some_iff] at j q
    obtain ⟨z',k',rfl⟩ := j
    obtain ⟨z'',k'',rfl⟩ := q
    obtain ⟨a,w,rfl,rfl⟩ := h k _ _ k' k''
    have va := mem _ _ k'
    have vb := mem _ _ k''
    have hxy : Width reg m x y := width_iff.mpr (e.symm ▸ p)
    have ux := s.lower_segment t sep jx hxy va (run_ge reg _ _)
      ((run_strict reg _).monotone w)
    have uy := s.upper_segment jx jy jz p vb (run_ge reg _ _)
      (((run_strict reg _).monotone (w.trans (Nat.le_succ _))).trans_eq e)
    exact ⟨_,w,(s.offset_same jx va (((s.base jx).mp (s.finite.free jx hxy.pin)).trans
      ux.symm)).mp rfl,(s.offset_same jy vb
        ((s.starts _ jx _ jy _ jz p).1.trans uy.symm)).mp rfl⟩
  intro h k q r j u
  obtain ⟨a,w,x',y'⟩ := h k (g q) (g r)
    (by rw [← List.map_dropLast,List.getElem?_map,j];rfl)
    (by rw [← List.map_dropLast,List.getElem?_map,u];rfl)
  exact ⟨_,w,s.reflect_offset v jx (mem _ _ j) x',s.reflect_offset v jy (mem _ _ u) y'⟩

theorem signed (high : ∀ x ∈ G, d ≤ x) (table : RunTable G B i w)
    (eq : P = Desc) (no : ¬HasCompletion G) : Copy d G g := by
  subst P
  have mono := s.strict v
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
  have sign := (s.triple v table.1 jx jy jz xy yz).trans (table.2 _ jx _ jy _ jz xy yz).symm
  by_cases p : Fact [x,y,z] 1
  case neg =>
    refine iff_of_false (fun q => p (pivot_triple q e last)) (fun q => p (sign.mp ?_))
    have u := pivot_triple q e' last'
    rw [List.getElem_map,List.getElem_map] at u
    exact u
  obtain ⟨m,q⟩ := s.finite.gap jx jy jz p
  obtain ⟨ey,ez⟩ := s.starts _ jx _ jy _ jz p
  have q' := ((s.offset_same (f:=f) jy jz (ey.trans ez.symm)).mp q.symm).symm
  have l₀ : zs.getLast? = some (run reg y (m+1)) := by rw [q];exact last
  have l₁ : (zs.map g).getLast? = some (run reg ((zs.map g)[l]'(by omega)) (m+1)) := by
    rw [List.getElem_map,q'];exact last'
  by_cases r : Suitable zs l
  · have w : Suitable (zs.map g) l := by simpa [Suitable] using r
    refine iff_of_false (fun k => no ⟨_,_,sub,k,r⟩) ?_
    intro k
    have j := finite_completion_adjacent k w l₁
    rw [List.getElem_map,List.getElem_map] at j
    have active (z) : ¬z ⋖ g y := by
      rw [s.at_base jy ey,← ey]
      exact v.active (Finset.mem_image_of_mem _ jy) z
    exact (run_below reg (mono _ jx _ jy xy) active _).ne j
  have r' : ¬Suitable (zs.map g) l := by simpa [Suitable] using r
  rw [finite_row_iff h e l₀ r,finite_row_iff (sh.mp h) e' l₁ r',
    List.getElem_map,List.getElem_map]
  have u : Width reg m (g x) (g y) ↔ Width reg m x y := by
    rw [width_iff,width_iff,q,q'];exact sign
  exact and_congr u.symm (and_congr (s.aligned_iff v t sep sub jx jy jz p q) (by simp))

end FreeRuns


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.aligned_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.signed
