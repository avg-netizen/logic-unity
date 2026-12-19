import LogicUnity.CrossRepo.JointPinsBlockAgreement

/-!
# Simultaneous local evaluation of every reindexing

For a point x, a slot map needs only its restriction to the length
of a representative. We include all those tests, even if the reindexed
value itself was not prescribed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}

namespace Blocks

noncomputable def word (x : I) (σ : ℕ → ℕ) := (List.range (rep x).arity).map σ

theorem word_agree (x : I) {σ τ : ℕ → ℕ} (w : word x σ = word x τ)
    (t : ℕ → Ω) : val x (t ∘ σ) = val x (t ∘ τ) := by
  apply val_congr
  intro i hi
  have l := congrArg (fun z : List ℕ => z.getD i 0) w
  simp only [word,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hi,Option.map_some,Option.getD_some] at l
  exact congrArg t l

theorem word_shift (x : I) {σ τ : ℕ → ℕ} (a : StrictMono σ) (b : StrictMono τ)
    (w : word x σ = word x τ) : shift M σ a x = shift M τ b x := by
  apply (eq_iff_ae _ _).mpr
  exact ((val_shift a x).inter (val_shift b x)).mono
    fun t h => h.1.trans ((word_agree x w t).trans h.2.symm)

open Classical in
noncomputable def read (x : I) (w : List ℕ) : ℕ ↪o ℕ :=
  if b : ∃ a : ℕ ↪o ℕ, word x a = w then b.choose else RelEmbedding.refl _

theorem read_spec (x : I) {σ : ℕ → ℕ} (a : StrictMono σ) :
    word x (read x (word x σ)) = word x σ := by
  have v : ∃ f : ℕ ↪o ℕ, word x f = word x σ := ⟨OrderEmbedding.ofStrictMono σ a,rfl⟩
  rw [read,dif_pos v]
  exact v.choose_spec

theorem read_shift (x : I) {σ : ℕ → ℕ} (a : StrictMono σ) :
    shift M (read x (word x σ)) (read x (word x σ)).strictMono x = shift M σ a x :=
  word_shift _ _ _ (read_spec _ a)

variable {H : Set (IterUlt M)}

theorem signed_pull (h : Blocks p) (b : #H ≤ #Ω) {ι : Type u} (l : #ι ≤ #Ω)
    (T : ι → Set (ℕ → Ω)) (v : ∀ i, AE M (T i)) :
    ∃ u : Ω → Ω, ∃ g : I → I, DiagramOn H g ∧
      (∀ x, AE M {t | val (g x) t = val x (fill p u t)}) ∧
      (∀ i, AE M {t | fill p u t ∈ T i}) := by
  classical
  haveI := infinite_base M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have j : #(Indices Ω ⊕ ι) ≤ #Ω := by
    rw [mk_sum,lift_id,lift_id]
    exact add_le_of_le (aleph0_le_mk Ω) (code_tests M) l
  obtain ⟨e⟩ := j
  let B := {u : Ω → Ω // ∀ i, AE M {t | fill p u t ∈ T i}}
  have w (W : Indices Ω → Set (ℕ → Ω)) (V : ∀ i, AE M (W i)) :
      ∃ u : B, ∀ i, AE M {x | fill p u.val x ∈ W i} := by
    obtain ⟨u,R⟩ := h.pull e (Sum.elim W T) (by rintro (i|i); exact V i;exact v i)
    exact ⟨⟨u,fun i => R (.inr i)⟩,fun i => R (.inl i)⟩
  obtain ⟨u,_,fm,row⟩ := all_tests_with (β:=B) (fun u => fill p u.val) w b
    (fun _ => Set.univ) (fun _ => ae_univ)
  let g (x : I) := ofFn M (rep x).arity d (fun t => val x (fill p u.val t))
  have eq (x) : AE M {t | val (g x) t = val x (fill p u.val t)} :=
    val_ofFn d (fun _ _ r => val_congr x (supported p u.val r))
  refine ⟨u.val,g,⟨?_,?_⟩,eq,u.property⟩
  · exact fun φ x r => eval_fm (g:=fill p u.val) (fm _ _ r) (fun _ _ => eq _)
  · exact fun n x y r => eval_row (g:=fill p u.val) (row _ _ _ r)
      (fun _ _ => eq _) (fun _ _ => eq _)
end Blocks


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.word_agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.word_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.read_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.signed_pull
