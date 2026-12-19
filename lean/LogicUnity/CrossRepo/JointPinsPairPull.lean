import LogicUnity.CrossRepo.JointPinsPairFill

/-!
# One substitution passes all tests from a prescribed small family
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)


theorem supported (g : Ω → Ω → Ω → Ω) {t z : ℕ → Ω} (h : ∀ i < n, t i = z i) :
    ∀ i < n, fill g t i = fill g z i :=
  fun i l => depends g i fun j m =>
    h j (((below_top i j m).trans (Blocks.short P i)).trans_lt l)

theorem pull {ι : Type v} (e : ι ↪ Ω) (T : ι → Set (ℕ → Ω))
    (good : ∀ i, AE M (T i)) :
    ∃ g, ∀ i, AE M {t | fill g t ∈ T i} := by
  classical
  rcases isEmpty_or_nonempty ι with E|ne
  · exact ⟨fun z _ _ => z,fun i => (E.false i).elim⟩
  choose H B N V using fun i => large_box (good i)
  let D := {x : Ω | ∀ a < x, x ∈ H (Function.invFun e a)}
  have d : D ∈ M.U := M.diag _ fun _ => B _
  obtain ⟨g,u⟩ := ground M d
  refine ⟨g,fun i => ?_⟩
  let W := D ∩ (Set.Ioi (e i) ∩ {z | ClosedAt g z})
  have z : W ∈ M.U := M.U.inter_mem d (M.U.inter_mem (M.tail _) (closed_mem M g))
  refine ⟨N i,prodMem_mono M ?_ (prodMem_inter M (prodMem_all_mem z (N i))
    (prodMem_strictMono M (N i)))⟩
  rintro a ⟨w,t⟩ x r
  have mem (j : ℕ) (l : j < N i) : x j ∈ W := by rw [r ⟨j,l⟩]; exact w _
  have v : Prefix g x (N i) := by
    refine ⟨fun j l => (mem j l).2.2,fun j k h q => ?_⟩
    rw [r ⟨j,h.trans q⟩,r ⟨k,q⟩]
    exact t (show (⟨j,h.trans q⟩ : Fin (N i)) < ⟨k,q⟩ from h)
  refine V i _ ?_ fun j k h l => v.strict u j k h ((Blocks.short P k).trans_lt l)
  intro j l
  have a : level j < N i := (Blocks.short P j).trans_lt l
  have high : e i < fill g x j := lt_of_lt_of_le (mem _ a).2.1 (v.above u a)
  have q := v.mem u a (fun j l => (mem j l).1)
  simpa only [Function.leftInverse_invFun e.injective i] using q _ high

theorem signed (b : #H ≤ #Ω) {ι : Type u} (l : #ι ≤ #Ω)
    (T : ι → Set (ℕ → Ω)) (v : ∀ i, AE M (T i)) :
    ∃ g, ∃ f : I → I, DiagramOn H f ∧
      (∀ x, AE M {t | val (f x) t = val x (fill g t)}) ∧
      (∀ i, AE M {t | fill g t ∈ T i}) := by
  classical
  haveI := infinite_base M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have j : #(Indices Ω ⊕ ι) ≤ #Ω := by
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact add_le_of_le (aleph0_le_mk Ω) (code_tests M) l
  obtain ⟨e⟩ := j
  let B := {g : Ω → Ω → Ω → Ω // ∀ i, AE M {t | fill g t ∈ T i}}
  have w (W : Indices Ω → Set (ℕ → Ω)) (V : ∀ i, AE M (W i)) :
      ∃ g : B, ∀ i, AE M {x | fill g.val x ∈ W i} := by
    obtain ⟨g,Y⟩ := pull e (Sum.elim W T) (by rintro (i|i); exact V i;exact v i)
    exact ⟨⟨g,fun i => Y (.inr i)⟩,fun i => Y (.inl i)⟩
  obtain ⟨g,_,fm,row⟩ := all_tests_with (β:=B) (fun u => fill u.val) w b
    (fun _ => Set.univ) (fun _ => ae_univ)
  let f (x : I) := ofFn M (rep x).arity d (fun t => val x (fill g.val t))
  have eq (x) : AE M {t | val (f x) t = val x (fill g.val t)} :=
    val_ofFn d (fun _ _ r => val_congr x (supported g.val r))
  refine ⟨g.val,f,⟨?_,?_⟩,eq,g.property⟩
  · exact fun φ x r => eval_fm (g:=fill g.val) (fm _ _ r) (fun _ _ => eq _)
  · exact fun n x y r => eval_row (g:=fill g.val) (row _ _ _ r)
      (fun _ _ => eq _) (fun _ _ => eq _)


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.signed
