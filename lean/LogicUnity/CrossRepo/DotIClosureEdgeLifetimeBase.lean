
import LogicUnity.CrossRepo.ImageCoreCrossingFullStep

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b p c d z : Ω}

/-- Compose actual triple reflections at the same roof, not merely
the pair relation obtained by forgetting the roof. -/
theorem triple_comp (H : Fact [a,b,c] 1) (J : Fact [b,p,c] 1) :
    Fact [a,p,c] 1 := by
  obtain ⟨ab,bc⟩:=triple_shape H
  obtain ⟨bp,pc⟩:=triple_shape J
  refine (triple_iff (ab.trans bp) pc).mpr ?_
  intro F hp low
  obtain ⟨f,Q,fp,B⟩:=(triple_iff bp pc).mp J F hp low
  have pf : b∈F.image f := fp ▸ Finset.mem_image_of_mem f hp
  have low' (x) (hx : x∈F.image f) : x<c := by
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact B _ hy
  obtain ⟨g,R,gb,C⟩:=(triple_iff ab bc).mp H (F.image f) pf low'
  have sub (x) (hx : x∈F) : f x∈F.image f := Finset.mem_image_of_mem _ hx
  exact ⟨g∘f,posCopy_comp ab.le Q sub R,by simp [fp,gb],fun x hx=>C _ (sub _ hx)⟩

/-- A genuine first disappearance of a pinned triple as the native
roof increases. Later recovery is not ruled out by this definition. -/
structure FirstLoss (a b c : Ω) : Prop where
  above : b<c
  absent : ¬Fact [a,b,c] 1
  prior : ∀ z,b<z→z<c→Fact [a,b,z] 1

theorem first_loss (ab : a<b) (bc : b<c) (N : ¬Fact [a,b,c] 1) :
    ∃ e≤c, FirstLoss a b e := by
  let X : Set Ω := {z|b<z ∧ ¬Fact [a,b,z] 1}
  have ne : X.Nonempty := ⟨c,bc,N⟩
  let e := wellFounded_lt.min X ne
  have M := wellFounded_lt.min_mem X ne
  exact ⟨e,wellFounded_lt.min_le (s:=X) ⟨bc,N⟩,M.1,M.2,
    fun z bz ze=>Classical.byContradiction (fun Q=>wellFounded_lt.not_lt_min X ⟨bz,Q⟩ ze)⟩

/-- The first obstruction cannot be a limit roof. Every finite
reflection test is already a test at a smaller true roof. -/
theorem FirstLoss.successor (H : FirstLoss a b c) (P : Pin a b) :
    ∃ d, b<d ∧ d⋖c ∧ Fact [a,b,d] 1 := by
  classical
  by_contra! h
  have np : ∀ x, ¬x⋖c := by
    intro x e
    have bx : b≤x := le_of_not_gt fun q=>e.2 q H.above
    rcases bx.eq_or_lt with k|k
    · exact H.absent (P.at_succ (k ▸ e))
    exact h x k e (H.prior x k e.1)
  apply H.absent
  refine (triple_iff P.lt H.above).mpr ?_
  intro F hb low
  have ne : F.Nonempty := ⟨b,hb⟩
  have md := low _ (F.max'_mem ne)
  obtain ⟨x,mc,xc⟩:=(not_preceded_iff c).mp np _ md
  have bx := (F.le_max' _ hb).trans_lt mc
  obtain ⟨f,Q,e,L⟩:=(triple_iff P.lt bx).mp (H.prior _ bx xc) F hb
    (fun z hz=>(F.le_max' _ hz).trans_lt mc)
  exact ⟨f,Q,e,fun z hz=>(L _ hz).trans xc⟩

/-- A missing triple over a common diagonal roof also cuts off
the root-to-root triple by that roof. -/
theorem pair_loss (P : Pin a b) (J : Fact [b,p,c] 1)
    (N : ¬Fact [a,p,c] 1) :
    ∃ e≤c, FirstLoss a b e ∧ ∃ d,b<d ∧ d⋖e ∧ Fact [a,b,d] 1 := by
  have bc := (triple_shape J).1.trans (triple_shape J).2
  obtain ⟨e,ec,E⟩:=first_loss P.lt bc (fun H=>N (triple_comp H J))
  exact ⟨e,ec,E,E.successor P⟩

#print axioms triple_comp
#print axioms first_loss
#print axioms FirstLoss.successor
#print axioms pair_loss
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
