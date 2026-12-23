import LogicUnity.CrossRepo.DotRankWidthUpperHigherLimits
import LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder

namespace LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics

open Ordinal Order
open scoped Ordinal
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA
open DotRankWidthUpperSelfIndex (O)
open DotRankWidthUpperMetaAlgebra DotRankWidthUpperHigherLimits
open DotRankWidthUpperOrdinalOrder
noncomputable section

/-- Semantic support of any Meta whose action enumerates simultaneous
fixed points of a countable family of semantically supported Metas.
The literal block construction is proved separately. -/
theorem family_sem {M : Meta} {f : ℕ→Meta}
    (E : ∀ Φ G,M.on Φ G=derivFamily (fun n=>(f n).on Φ G))
    (S : ∀ n,SemanticMeta (f n)) : SemanticMeta M := by
  refine ⟨?_,?_,?_⟩
  · intro Φ F
    refine ⟨?_,?_,?_⟩
    · intro G K
      change BaseOK (M.on Φ G)
      rw [E]
      refine ⟨isNormal_derivFamily _,?_⟩
      intro x
      let y := derivFamily (fun n=>(f n).on Φ G) x
      have R := (mem_range_derivFamily (fun n=>(((S n).preserve F).normal K).1)).mp
        (show y∈Set.range (derivFamily (fun n=>(f n).on Φ G)) from ⟨x,rfl⟩) 0
      change ω^y=y
      have X := (((S 0).preserve F).normal K).2 y
      exact R ▸ X
    · intro G K x
      change G (M.on Φ G x)=M.on Φ G x
      rw [E]
      let y := derivFamily (fun n=>(f n).on Φ G) x
      have R := (mem_range_derivFamily (fun n=>(((S n).preserve F).normal K).1)).mp
        (show y∈Set.range (derivFamily (fun n=>(f n).on Φ G)) from ⟨x,rfl⟩) 0
      change G y=y
      exact R ▸ ((S 0).preserve F).fixes K y
    · intro G H K L X
      change M.on Φ G≤M.on Φ H
      rw [E,E]
      exact family_order (fun n=>(((S n).preserve F).normal K).1)
        (fun n=>(((S n).preserve F).normal L).1)
        (fun n=>((S n).preserve F).mono K L X)
  · intro Φ Ψ F G D K B
    change M.on Φ K≤M.on Ψ K
    rw [E,E]
    exact family_order (fun n=>(((S n).preserve F).normal B).1)
      (fun n=>(((S n).preserve G).normal B).1)
      (fun n=>(S n).compare F G D B)
  · intro Φ F G K x
    change Φ.on G x≤M.on Φ G x
    rw [E]
    let y := derivFamily (fun n=>(f n).on Φ G) x
    have R := (mem_range_derivFamily (fun n=>(((S n).preserve F).normal K).1)).mp
      (show y∈Set.range (derivFamily (fun n=>(f n).on Φ G)) from ⟨x,rfl⟩) 0
    have D := ((S 0).above F) K y
    exact ((F.normal K).1.monotone ((isNormal_derivFamily (fun n=>(f n).on Φ G)).strictMono.le_apply)).trans
      (D.trans_eq R)

theorem family_meta_compare {M N : Meta} {f g : ℕ→Meta}
    (E : ∀ Φ G,M.on Φ G=derivFamily (fun n=>(f n).on Φ G))
    (D : ∀ Φ G,N.on Φ G=derivFamily (fun n=>(g n).on Φ G))
    (F : ∀ n,SemanticMeta (f n)) (G : ∀ n,SemanticMeta (g n))
    (H : ∀ n,MetaDom (f n) (g n)) : MetaDom M N := by
  intro Φ S K L
  change M.on Φ K≤N.on Φ K
  rw [E,D]
  exact family_order (fun n=>(((F n).preserve S).normal L).1)
    (fun n=>(((G n).preserve S).normal L).1)
    (fun n=>H n S L)

/-- Semantic monotonicity at the NEXT operator type. -/
structure SemHigher (H : Meta→Meta) : Prop where
  preserves : ∀ {M},SemanticMeta M→SemanticMeta (H M)
  compare : ∀ {M N},SemanticMeta M→SemanticMeta N→MetaDom M N→MetaDom (H M) (H N)

theorem limit_sem_higher : SemHigher limit := ⟨@limit_sem,@meta_limit_order⟩

theorem iterate_sem {H : Meta→Meta} (S : SemHigher H) {M : Meta}
    (A : SemanticMeta M) (n : ℕ) : SemanticMeta ((H^[n]) M) := by
  induction n with
  | zero => exact A
  | succ n IH => rw [Function.iterate_succ_apply']; exact S.preserves IH

theorem iterate_meta_dom {H : Meta→Meta} (S : SemHigher H) {M N : Meta}
    (A : SemanticMeta M) (B : SemanticMeta N) (D : MetaDom M N) (n : ℕ) :
    MetaDom ((H^[n]) M) ((H^[n]) N) := by
  induction n with
  | zero => exact D
  | succ n IH =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact S.compare (iterate_sem S A n) (iterate_sem S B n) IH

theorem hclose_sem_higher {H : Meta→Meta} (S : SemHigher H) (r : ℕ) :
    SemHigher (hclose r H) where
  preserves := by
    intro M A
    exact family_sem (f:=fun n=>(H^[n]) M) (fun _ _=>rfl) (iterate_sem S A)
  compare := by
    intro M N A B D
    exact family_meta_compare (f:=fun n=>(H^[n]) M) (g:=fun n=>(H^[n]) N)
      (fun _ _=>rfl) (fun _ _=>rfl) (iterate_sem S A) (iterate_sem S B)
      (iterate_meta_dom S A B D)

theorem higher_sem_higher (r : ℕ) : SemHigher (higher r) := by
  induction r with
  | zero => exact limit_sem_higher
  | succ r IH => exact hclose_sem_higher IH r

theorem omega_sem_higher : SemHigher omegaHigher where
  preserves := by
    intro M A
    exact family_sem (f:=fun n=>higher n M) (fun _ _=>rfl)
      (fun n=>(higher_sem_higher n).preserves A)
  compare := by
    intro M N A B D
    exact family_meta_compare (f:=fun n=>higher n M) (g:=fun n=>higher n N)
      (fun _ _=>rfl) (fun _ _=>rfl) (fun n=>(higher_sem_higher n).preserves A)
      (fun n=>(higher_sem_higher n).preserves B) (fun n=>(higher_sem_higher n).compare A B D)

theorem higher_sem (r : ℕ) {M : Meta} (S : SemanticMeta M) : SemanticMeta (higher r M) :=
  (higher_sem_higher r).preserves S

theorem omega_sem {M : Meta} (S : SemanticMeta M) : SemanticMeta (omegaHigher M) :=
  omega_sem_higher.preserves S

#print axioms higher_sem
#print axioms omega_sem
#print axioms omega_sem_higher

end
end LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics
