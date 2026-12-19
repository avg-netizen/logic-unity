import LogicUnity.CrossRepo.JointPinsSignedDiagram

/-!
# The first and second applications on prescribed supports

Everywhere in this file the diagram is tested in the original iterate.
A separate function may be chosen for each prescribed support.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "k" => kShift M
local notation "j" => up M

theorem signed_retraction {F : Set I} (b : #F ≤ #Ω) :
    ∃ g : I → I, Function.LeftInverse g k ∧ DiagramOn F g := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  haveI : Nonempty I := ⟨s 0⟩
  let a := Function.invFun k
  have inv : Function.LeftInverse a k :=
    Function.leftInverse_invFun (kShift_mover_at_second M).mono.injective
  let T (p : I) : Set (ℕ → Ω) :=
    {t | k (a p) = p → val p t = val (a p) (t ∘ skipSecond)}
  have good (p) : AE M (T p) := by
    apply (val_kShift (a p)).mono
    intro t e l
    exact (congrArg (fun z => val z t) l.symm).trans e
  obtain ⟨u,P,Q,R⟩ := all_tests b T good
  let g (p : I) := if k (a p) = p then a p
    else ofFn M (rep p).arity d (fun t => val p (insSecond u t))
  have left (p) : g (k p) = p := by simp only [g,inv p,if_true]
  have eval (p) (hp : p ∈ F) : AE M {t | val (g p) t = val p (insSecond u t)} := by
    by_cases w : k (a p) = p
    · have eg : g p = a p := if_pos w
      apply (P _ hp).mono
      intro t h
      have v : val p (insSecond u t) = val (a p) (insSecond u t ∘ skipSecond) := h w
      rw [insSecond_projects] at v
      exact (congrArg (fun x => val x t) eg).trans v.symm
    simp only [g,if_neg w]
    apply val_ofFn d
    exact fun _ _ h => val_congr p (insert_second_supported u h)
  refine ⟨g,left,?_,?_⟩
  · exact fun φ x w => eval_fm (g:=insSecond u) (Q φ x w) (fun i l => eval _ (w i l))
  · exact fun n x y w => eval_row (g:=insSecond u) (R n x y w)
      (fun i l => eval _ (w i l).1) (fun i l => eval _ (w i l).2)

theorem large_second_application {F : Set I} (b : #F ≤ #Ω) :
    ∃ r : I → I, (∀ x, r (k x) = k (j x)) ∧ DiagramOn F r := by
  obtain ⟨g,t,h⟩ := signed_retraction b
  have a : DiagramOn Set.univ j := DiagramOn.reindex succ_strict
  have c : DiagramOn Set.univ k := DiagramOn.reindex skipSecond_strict
  refine ⟨k ∘ j ∘ g,fun x => ?_,(h.comp a (fun _ _ => trivial)).comp c (fun _ _ => trivial)⟩
  simp only [Function.comp_apply,t x]

theorem small_insert {F : Set I} (b : #F ≤ #Ω) (p : I) : #(insert p F : Set I) ≤ #Ω := by
  haveI := infinite_base M
  have l : ℵ₀ ≤ #Ω := infinite_iff.mp inferInstance
  exact mk_insert_le.trans (add_le_of_le l b (one_le_aleph0.trans l))

theorem small_test (F : Finset I) : #(F : Set I) ≤ #Ω := by
  haveI := infinite_base M
  exact (lt_aleph0_of_finite _).le.trans (infinite_iff.mp inferInstance)

variable (M)

theorem skip_mover : Mover k (s 1) := by
  have v := kShift_mover_at_second M
  refine ⟨v.mono,v.fix,v.moves,fun n x y => (shift_rows skipSecond_strict n x y).mp,?_⟩
  intro c F w
  obtain ⟨g,t,h⟩ := signed_retraction (small_insert (small_test F) (k c))
  have b : DiagramOn (F : Set I) g := h.restrict (Set.subset_insert _ _)
  refine ⟨g,fun _ x _ y => (b.order x y).mp,fun a _ => t a,?_,
    fun n x y z i => (b.rows n x y i).mp z⟩
  intro p hp
  exact ((h.order (Set.mem_insert_of_mem _ hp) (Set.mem_insert _ _)).mp (w _ hp)).trans_eq (t c)

theorem old_application : LocalApplication j (s 0) := by
  intro F
  have m := skip_mover M
  refine ⟨k,fun _ _ _ _ e => m.mono e,fun n x y v _ => m.keep n x y v,?_,
    fun z _ => k_up_first_square M z⟩
  intro z _ h
  rw [up,shift_seed] at h
  exact m.fix z h

theorem old_application_rows : ApplicationRows j (s 0) :=
  (old_application M).rows (up_mover M)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.signed_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.large_second_application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.skip_mover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.old_application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.old_application_rows
