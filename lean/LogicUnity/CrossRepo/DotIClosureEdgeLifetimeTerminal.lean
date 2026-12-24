
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeBase

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d : Ω} {F : Finset Ω} {g : Ω→Ω}

/-- Exact obstruction at the predecessor of the first failed roof:
all older tests can still be copied; every such copy of one finite
support loses a genuine nontrivial native fact ending at the new
test point d when d is left fixed. -/
def TerminalLoss (a b d : Ω) : Prop :=
  ∃ F : Finset Ω,b∈F ∧ (∀ x∈F,x<d) ∧
    ∀ g,PosCopy a F g → g b=a → (∀ x∈F,g x<d) →
      ∃ xs n,(∀ x∈xs,x∈F) ∧ n+2≤(xs++[d]).length ∧
        Fact (xs++[d]) n ∧ ¬Fact (xs.map g++[d]) n

theorem FirstLoss.terminal (H : FirstLoss a b c) (P : Pin a b)
    (bd : b<d) (dc : d⋖c) : TerminalLoss a b d := by
  classical
  have ab := P.lt
  have no := mt (triple_iff ab H.above).mpr H.absent
  push Not at no
  obtain ⟨G,hb,low,N⟩:=no
  let F := G.erase d
  have bF : b∈F := Finset.mem_erase.mpr ⟨bd.ne,hb⟩
  have lo (x) (hx : x∈F) : x<d := by
    obtain ⟨ne,inG⟩:=Finset.mem_erase.mp hx
    exact (le_of_not_gt (fun xd=>dc.2 xd (low _ inG))).lt_of_ne ne
  refine ⟨F,bF,lo,?_⟩
  intro g C gb gl
  let k (x : Ω) := if x=d then d else g x
  have kd : k d=d := if_pos rfl
  have kx (x) (hx : x∈F) : k x=g x := if_neg (lo _ hx).ne
  have lim (x) (hx : x∈G) : x≤d := le_of_not_gt fun q=>dc.2 q (low _ hx)
  have mem (x) (hx : x∈G) (xd : x≠d) : x∈F := Finset.mem_erase.mpr ⟨xd,hx⟩
  have mono (x) (hx : x∈G) (y) (hy : y∈G) (xy : x<y) : k x<k y := by
    have xd := xy.trans_le (lim _ hy)
    rw [kx _ (mem _ hx xd.ne)]
    rcases (lim _ hy).lt_or_eq with yd|rfl
    · rw [kx _ (mem _ hy yd.ne)]
      exact C.1 _ (mem _ hx xd.ne) _ (mem _ hy yd.ne) xy
    rw [kd]
    exact gl _ (mem _ hx xd.ne)
  have fix (x) (hx : x∈G) (xa : x<a) : k x=x := by
    have xd := xa.trans (ab.trans bd)
    rw [kx _ (mem _ hx xd.ne)]
    exact C.2.1 _ (mem _ hx xd.ne) xa
  have B : ∀ x∈G,k x<c := by
    intro x hx
    rcases (lim _ hx).lt_or_eq with xd|rfl
    · rw [kx _ (mem _ hx xd.ne)]
      exact (gl _ (mem _ hx xd.ne)).trans dc.1
    exact kd.trans_lt dc.1
  have kb : k b=a := (kx _ bF).trans gb
  have noCopy : ¬PosCopy a G k := fun Q=>by obtain ⟨x,hx,cx⟩:=N k Q kb; exact (B _ hx).not_ge cx
  have bad : ¬∀ zs n,(∀ x∈zs,x∈G) → Fact zs n → Fact (zs.map k) n :=
    fun Q=>noCopy ⟨mono,fix,Q⟩
  push Not at bad
  obtain ⟨zs,n,supp,T,neg⟩:=bad
  have dn : d∈zs := by
    by_contra h
    have sub (x) (hx : x∈zs) : x∈F := mem _ (supp _ hx) (fun e=>h (e ▸ hx))
    have eq : zs.map k=zs.map g := List.map_congr_left fun x hx=>kx _ (sub _ hx)
    exact neg (eq.symm ▸ C.2.2 zs n sub T)
  have ne : zs≠[] := List.ne_nil_of_mem dn
  have last : zs.getLast ne=d := by
    apply le_antisymm (lim _ (supp _ (List.getLast_mem ne)))
    have T' : Fact (zs.dropLast++[zs.getLast ne]) n := by
      rw [List.dropLast_append_getLast];exact T
    rw [←List.dropLast_append_getLast ne] at dn
    rcases List.mem_append.mp dn with h|h
    · exact (before_last T' _ h).le
    exact (List.mem_singleton.mp h).le
  have Z : zs.dropLast++[d]=zs := by rw [←last,List.dropLast_append_getLast]
  have T' : Fact (zs.dropLast++[d]) n := Z.symm ▸ T
  have sub (x) (hx : x∈zs.dropLast) : x∈F :=
    mem _ (supp _ (List.mem_of_mem_dropLast hx)) (before_last T' _ hx).ne
  have eq : zs.map k=zs.dropLast.map g++[d] := by
    conv_lhs => rw [←Z]
    rw [List.map_append,List.map_singleton,kd]
    congr 1
    exact List.map_congr_left fun x hx=>kx _ (sub _ hx)
  refine ⟨zs.dropLast,n,sub,?_,T',eq ▸ neg⟩
  by_contra! short
  apply neg
  apply (fact_iff_shape_of_len_lt (by simpa [Z] using short)).mpr
  have sh := fact_shape T
  refine ⟨?_,sh.2.1,by simpa using sh.2.2⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  rw [List.getElem_map,List.getElem_map]
  exact mono _ (supp _ (List.getElem_mem _)) _ (supp _ (List.getElem_mem _))
    (List.pairwise_iff_getElem.mp sh.1 _ _ _ _ ij)

theorem FirstLoss.live_boundary (H : FirstLoss a b c) (P : Pin a b) :
    ∃ d,b<d ∧ d⋖c ∧ Fact [a,b,d] 1 ∧ TerminalLoss a b d := by
  obtain ⟨d,bd,dc,T⟩:=H.successor P
  exact ⟨d,bd,dc,T,H.terminal P bd dc⟩

#print axioms FirstLoss.terminal
#print axioms FirstLoss.live_boundary
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
