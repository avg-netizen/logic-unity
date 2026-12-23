import LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder
import LogicUnity.CrossRepo.DotRankWidthUpperMetaTower
import LogicUnity.CrossRepo.DotRankWidthUpperLibraryClosure

namespace LogicUnity.CrossRepo.DotRankWidthUpperGrammarObstruction
open Ordinal Order
open scoped Ordinal
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA
open PointerCover.Stack Script
open DotRankWidthUpperScriptBounds DotRankWidthUpperScalarClosure
open DotRankWidthUpperSelfIndex
open DotRankWidthUpperMetaAlgebra DotRankWidthUpperMetaTower
open DotRankWidthUpperOrdinalOrder
open DotRankWidthUpperLibraryClosure (next_below_fixed)
open OpusRankWidthMove (Wide WideOp itr)
noncomputable section

/-- A single attained rank can simultaneously fix EVERY finite
heterogeneous higher-order program built from feedback, diagonal,
composition and arbitrary nested omega iteration. -/
theorem universal_program_cofinal {Φ : TailOp} {T : ℕ→LogicUnity.TrackA.Raw.Pat}
    {G : O→O} {n : ℕ} (N : 6≤n) (S : Works Φ) (SN : Sem Φ)
    (W : WideOp n Φ) (K : Kernel T G) (B : Wide n T) {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧ ∀ p : Program,(p.compile.apply Φ).on G e=e := by
  obtain ⟨e,M,L,E,F⟩ := super_cofinal N feedback_sound (feedback_thin N) S W K B U
  refine ⟨e,M,L,E,fun p=>?_⟩
  obtain ⟨k,D⟩ := program_canonical p
  have N0 : IsNormal ((p.compile.apply Φ).on G) :=
    (((Program_sem p).preserve SN).normal (show BaseOK G from ⟨K.normal,K.eps⟩)).1
  have H := D SN (show BaseOK G from ⟨K.normal,K.eps⟩) e
  change (p.compile.apply Φ).on G e≤towerFn feedback Φ G k e at H
  exact le_antisymm (H.trans_eq (F k)) N0.strictMono.le_apply

/-- In fact it simultaneously fixes ALL generated-index iterates
of EVERY such program, below the attained rank itself. -/
theorem all_program_selfpoints {Φ : TailOp} {T : ℕ→LogicUnity.TrackA.Raw.Pat}
    {G : O→O} {n : ℕ} (N : 6≤n) (S : Works Φ) (SN : Sem Φ)
    (W : WideOp n Φ) (K : Kernel T G) (B : Wide n T) {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧
      ∀ p : Program,SelfPoint (p.compile.apply Φ) G e := by
  obtain ⟨e,M,L,E,F⟩ := universal_program_cofinal N S SN W K B U
  refine ⟨e,M,L,E,fun p=>?_⟩
  have H := F (.seq p .feedback)
  change selfEnum (p.compile.apply Φ) G e=e at H
  have R : e∈Set.range (selfEnum (p.compile.apply Φ) G) := ⟨e,H⟩
  rwa [self_range (p.sound.works S) K] at R

/-- The library can now dynamically choose ANY finite meta-program
on each operation, not just a finite set of fixed transformations.
The scalar argument and index may themselves be recursively generated. -/
inductive GrammarGenerated (Φ : TailOp) (G : O→O) (u : O) : O→Prop
  | seed {x : O} : x≤u → GrammarGenerated Φ G u x
  | script {s : Script} {ρ : ℕ→O} :
      (∀ i,has i s→GrammarGenerated Φ G u (ρ i)) →
      GrammarGenerated Φ G u (eval ρ s)
  | apply {β x : O} (p : Program) : GrammarGenerated Φ G u β →
      GrammarGenerated Φ G u x → GrammarGenerated Φ G u (itr (p.compile.apply Φ) β G x)
  | next {β x : O} (p : Program) : GrammarGenerated Φ G u β →
      GrammarGenerated Φ G u x → GrammarGenerated Φ G u (nextOf (itr (p.compile.apply Φ) β G) x)

theorem grammar_generated_lt {Φ : TailOp} {T : ℕ→LogicUnity.TrackA.Raw.Pat}
    {G : O→O} (S : Works Φ) (K : Kernel T G) {u x e : O}
    (U : u<e) (E : ω^e=e) (F : ∀ p : Program,SelfPoint (p.compile.apply Φ) G e)
    (X : GrammarGenerated Φ G u x) : x<e := by
  induction X with
  | seed H => exact H.trans_lt U
  | script _ IH => exact script_below_fixed E IH
  | @apply β x p _ _ B X =>
    have W := p.sound.works S
    have A : itr (p.compile.apply Φ) β G e=e := (mem_itr W K (F p).1.ne').mp (F p).2 β B 1
    exact ((itr_normal W K β).strictMono X).trans_eq A
  | @next β x p _ _ B X =>
    have W := p.sound.works S
    have A : itr (p.compile.apply Φ) β G e=e := (mem_itr W K (F p).1.ne').mp (F p).2 β B 1
    exact next_below_fixed (itr_normal W K β) E A X

theorem whole_grammar_obstruction {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6, u<e ∧ ∀ x,GrammarGenerated large (fun x=>ε_ x) u x→x<e := by
  obtain ⟨e,M,L,E,F⟩ := all_program_selfpoints le_rfl large_works large_sem
    (OpusRankWidthMove.wide_large le_rfl) eps_kernel (OpusRankWidthMove.wide_eps le_rfl) U
  exact ⟨e,M,L,fun _ H=>grammar_generated_lt large_works eps_kernel L E F H⟩

#print axioms universal_program_cofinal
#print axioms whole_grammar_obstruction

end
end LogicUnity.CrossRepo.DotRankWidthUpperGrammarObstruction
