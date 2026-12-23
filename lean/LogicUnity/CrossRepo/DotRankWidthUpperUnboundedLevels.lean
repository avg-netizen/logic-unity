import LogicUnity.CrossRepo.DotRankWidthUpperOmegaTower
import LogicUnity.CrossRepo.DotRankWidthUpperCatalogObstruction

namespace LogicUnity.CrossRepo.DotRankWidthUpperUnboundedLevels
open Ordinal Order
open scoped Ordinal
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA
open PointerCover.Stack Script
open DotRankWidthUpperScriptBounds DotRankWidthUpperScalarClosure
open DotRankWidthUpperSelfIndex
open DotRankWidthUpperMetaAlgebra DotRankWidthUpperHigherLimits
open DotRankWidthUpperOrdinalOrder DotRankWidthUpperHigherSemantics
open DotRankWidthUpperCatalogObstruction
open DotRankWidthUpperLibraryClosure (next_below_fixed)
open OpusRankWidthMove (itr)
noncomputable section

theorem higher_below_omega {M : Meta} (S : SemanticMeta M) (r : ℕ) :
    MetaDom (higher r M) (omegaHigher M) := by
  intro Φ F G K x
  let y := derivFamily (higherFn M Φ G) x
  have E := (mem_range_derivFamily (fun n=>(((higher_sem n S).preserve F).normal K).1)).mp
    (show y∈Set.range (derivFamily (higherFn M Φ G)) from ⟨x,rfl⟩) r
  change higherFn M Φ G r x≤y
  exact ((((higher_sem r S).preserve F).normal K).1.monotone
    ((isNormal_derivFamily (higherFn M Φ G)).strictMono.le_apply)).trans_eq E

theorem meta_below_omega {M : Meta} (S : SemanticMeta M) : MetaDom M (omegaHigher M) :=
  meta_dom_trans (limit_dominates S) (higher_below_omega S 0)

abbrev tower := DotRankWidthUpperOmegaTower.tower
theorem tower_succ (M : Meta) (n : ℕ) : tower M (n+1)=omegaHigher (tower M n) := by
  simp only [tower,DotRankWidthUpperOmegaTower.tower,Function.iterate_succ_apply']

theorem tower_sem {M : Meta} (S : SemanticMeta M) (n : ℕ) : SemanticMeta (tower M n) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [tower_succ];exact omega_sem IH

theorem tower_dom {M : Meta} (S : SemanticMeta M) {i j : ℕ} (L : i≤j) :
    MetaDom (tower M i) (tower M j) := by
  induction j,L using Nat.le_induction with
  | base => exact fun S=>dom_refl _
  | succ j _ IH => rw [tower_succ];exact meta_dom_trans IH (meta_below_omega (tower_sem S j))

/-- Even the level r of the higher limit is a freely chosen
integer at every syntax node, and omegaHigher can itself be nested. -/
inductive PlusProgram (L : List Meta) where
  | primitive (m : Meta) (mem : m∈L)
  | feedback
  | diagonal
  | seq : PlusProgram L→PlusProgram L→PlusProgram L
  | higher (r : ℕ) : PlusProgram L→PlusProgram L
  | omega : PlusProgram L→PlusProgram L

def PlusProgram.compile {L : List Meta} : PlusProgram L→Meta
  | .primitive m _ => m
  | .feedback => DotRankWidthUpperMetaAlgebra.feedback
  | .diagonal => DotRankWidthUpperMetaAlgebra.diagonal
  | .seq p q => compose p.compile q.compile
  | .higher r p => DotRankWidthUpperHigherLimits.higher r p.compile
  | .omega p => omegaHigher p.compile

theorem plus_sound {L : List Meta} (S : CatalogSound L) (p : PlusProgram L) :
    Sound p.compile := by
  induction p with
  | primitive m M => exact S m M
  | feedback => exact feedback_sound
  | diagonal => exact diagonal_sound
  | seq p q IH JH => exact compose_sound IH JH
  | higher r p IH => exact higher_sound r IH
  | omega p IH => exact omega_sound IH

theorem plus_sem {L : List Meta} (S : CatalogSem L) (p : PlusProgram L) :
    SemanticMeta p.compile := by
  induction p with
  | primitive m M => exact S m M
  | feedback => exact feedback_sem
  | diagonal => exact diag_meta_sem
  | seq p q IH JH => exact compose_sem IH JH
  | higher r p IH => exact higher_sem r IH
  | omega p IH => exact omega_sem IH

theorem plus_canonical {L : List Meta} (S : CatalogSem L) (p : PlusProgram L) :
    ∃ n,MetaDom p.compile (tower (combined L) n) := by
  let B := combined_sem S
  induction p with
  | primitive m M => exact ⟨0,combined_atom S M⟩
  | feedback => exact ⟨0,combined_feedback S⟩
  | diagonal =>
    have D : MetaDom diagonal feedback := by
      intro Φ F
      rw [diagonal_apply,feedback_apply]
      exact diag_below_feedback F
    exact ⟨0,meta_dom_trans D (combined_feedback S)⟩
  | seq p q IH JH =>
    obtain ⟨i,I⟩ := IH
    obtain ⟨j,J⟩ := JH
    let n := max i j
    have A : MetaDom p.compile (tower (combined L) n) := meta_dom_trans I (tower_dom B (le_max_left i j))
    have C : MetaDom q.compile (tower (combined L) n) := meta_dom_trans J (tower_dom B (le_max_right i j))
    refine ⟨n+1,?_⟩
    intro Φ F
    change Dom ((compose p.compile q.compile).apply Φ) ((tower (combined L) (n+1)).apply Φ)
    rw [compose_apply,tower_succ]
    apply dom_trans (C ((plus_sem S p).preserve F))
    apply dom_trans ((tower_sem B n).compare ((plus_sem S p).preserve F)
      ((tower_sem B n).preserve F) (A F))
    have Q : Dom ((limit (tower (combined L) n)).apply Φ)
        ((omegaHigher (tower (combined L) n)).apply Φ) := higher_below_omega (tower_sem B n) 0 F
    have E : Dom (((tower (combined L) n).apply^[2]) Φ) ((limit (tower (combined L) n)).apply Φ) :=
      limit_dominates_iter (tower_sem B n) F 2
    intro G K
    have Z : ((tower (combined L) n).apply ((tower (combined L) n).apply Φ)).on G≤
        ((limit (tower (combined L) n)).apply Φ).on G := by
      simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using E K
    exact Z.trans (Q K)
  | higher r p IH =>
    obtain ⟨n,N⟩ := IH
    refine ⟨n+1,?_⟩
    change MetaDom (higher r p.compile) (tower (combined L) (n+1))
    rw [tower_succ]
    exact meta_dom_trans ((higher_sem_higher r).compare (plus_sem S p) (tower_sem B n) N)
      (higher_below_omega (tower_sem B n) r)
  | omega p IH =>
    obtain ⟨n,N⟩ := IH
    refine ⟨n+1,?_⟩
    change MetaDom (omegaHigher p.compile) (tower (combined L) (n+1))
    rw [tower_succ]
    exact omega_sem_higher.compare (plus_sem S p) (tower_sem B n) N

theorem plus_cofinal {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    (W : CatalogThin 6 L) {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6,u<e ∧ ω^e=e ∧
      ∀ p : PlusProgram L,SelfPoint (p.compile.apply large) (fun x=>ε_ x) e := by
  obtain ⟨e,M,E,EP,Y⟩ := DotRankWidthUpperOmegaTower.omega_tower_cofinal le_rfl
    (combined_sound A) (combined_thin le_rfl W) large_works (OpusRankWidthMove.wide_large le_rfl)
    eps_kernel (OpusRankWidthMove.wide_eps le_rfl) U
  have B0 : BaseOK (fun x=>ε_ x) := ⟨eps_kernel.normal,eps_kernel.eps⟩
  have Fixed (p : PlusProgram L) : (p.compile.apply large).on (fun x=>ε_ x) e=e := by
    obtain ⟨n,N⟩ := plus_canonical B p
    have D := N large_sem B0 e
    change (p.compile.apply large).on (fun x=>ε_ x) e≤
      DotRankWidthUpperOmegaTower.towerFn (combined L) large (fun x=>ε_ x) n e at D
    have F := (((plus_sem B p).preserve large_sem).normal B0).1
    exact le_antisymm (D.trans_eq (Y n)) F.strictMono.le_apply
  refine ⟨e,M,E,EP,fun p=>?_⟩
  have F := Fixed (.seq p .feedback)
  change selfEnum (p.compile.apply large) (fun x=>ε_ x) e=e at F
  have R : e∈Set.range (selfEnum (p.compile.apply large) (fun x=>ε_ x)) := ⟨e,F⟩
  rwa [self_range ((plus_sound A p).works large_works) eps_kernel] at R

/-- Entire expanded grammar, with freely chosen finite higher level
and freely nested omegaHigher, recursively generated indices and args. -/
inductive PlusGenerated (L : List Meta) (u : O) : O→Prop
  | seed {x : O} : x≤u → PlusGenerated L u x
  | script {s : Script} {ρ : ℕ→O} :
      (∀ i,has i s→PlusGenerated L u (ρ i)) → PlusGenerated L u (eval ρ s)
  | apply {β x : O} (p : PlusProgram L) : PlusGenerated L u β →
      PlusGenerated L u x → PlusGenerated L u (itr (p.compile.apply large) β (fun x=>ε_ x) x)
  | next {β x : O} (p : PlusProgram L) : PlusGenerated L u β →
      PlusGenerated L u x → PlusGenerated L u (nextOf (itr (p.compile.apply large) β (fun x=>ε_ x)) x)

theorem plus_generated_lt {L : List Meta} (A : CatalogSound L) {u x e : O}
    (U : u<e) (EP : ω^e=e)
    (F : ∀ p : PlusProgram L,SelfPoint (p.compile.apply large) (fun x=>ε_ x) e)
    (X : PlusGenerated L u x) : x<e := by
  induction X with
  | seed H => exact H.trans_lt U
  | script _ IH => exact script_below_fixed EP IH
  | @apply β x p _ _ B X =>
    have W := (plus_sound A p).works large_works
    have R : itr (p.compile.apply large) β (fun x=>ε_ x) e=e :=
      (mem_itr W eps_kernel (F p).1.ne').mp (F p).2 β B 1
    exact ((itr_normal W eps_kernel β).strictMono X).trans_eq R
  | @next β x p _ _ B X =>
    have W := (plus_sound A p).works large_works
    have R : itr (p.compile.apply large) β (fun x=>ε_ x) e=e :=
      (mem_itr W eps_kernel (F p).1.ne').mp (F p).2 β B 1
    exact next_below_fixed (itr_normal W eps_kernel β) EP R X

theorem plus_grammar_obstruction {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    (W : CatalogThin 6 L) {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6,u<e ∧ ∀ x,PlusGenerated L u x→x<e := by
  obtain ⟨e,M,E,EP,F⟩ := plus_cofinal A B W U
  exact ⟨e,M,E,fun _ X=>plus_generated_lt A E EP F X⟩

#print axioms plus_canonical
#print axioms plus_cofinal
#print axioms plus_grammar_obstruction

end
end LogicUnity.CrossRepo.DotRankWidthUpperUnboundedLevels
