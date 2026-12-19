import LogicUnity.CrossRepo.JointPinsBlockProjection
import LogicUnity.CrossRepo.JointPinsMoverDescent

/-!
# Every increasing shift has the pullback property for E

When slot zero stays put we have signed pullbacks up to the base
cardinality. The remaining shifts factor through finitely many copies
of the shift by one.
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

theorem Blocks.inverse_on (h : Blocks p) {F : Set I} (b : #F ≤ #Ω) :
    ∃ g : I → I, Function.LeftInverse g (shift M p h.mono) ∧ DiagramOn F g := by
  classical
  haveI : Nonempty I := ⟨seed (M:=M) 0⟩
  haveI := infinite_base M
  let f := shift M p h.mono
  let a := Function.invFun f
  have v : Function.LeftInverse a f :=
    Function.leftInverse_invFun (shift_strictMono M p h.mono).injective
  have u : #(F ∪ a '' F : Set I) ≤ #Ω :=
    (mk_union_le _ _).trans (add_le_of_le (aleph0_le_mk Ω) b (mk_image_le.trans b))
  obtain ⟨_,g,t⟩ := h.projection u
  let r (x) := if x ∈ F then g x else a x
  have eq (x) (l : x ∈ F) : r x = g x := if_pos l
  refine ⟨r,?_,?_,?_⟩
  · intro x
    by_cases w : f x ∈ F
    · exact (eq _ w).trans (t.back h (.inr ⟨f x,w,v x⟩))
    exact (if_neg w).trans (v x)
  · intro φ x l
    exact (t.diagram.formulas φ x (fun i j => .inl (l i j))).trans
      (sat_congr _ (fun _ j => (eq _ (l _ j)).symm))
  intro n x y i
  have j := t.diagram.rows n x y (fun _ l => ⟨.inl (i _ l).1,.inl (i _ l).2⟩)
  exact j.trans ⟨fun q => q.congr (fun _ l => (eq _ (i _ l).1).symm)
      (fun _ l => (eq _ (i _ l).2).symm),
    fun q => E.congr q (fun _ l => eq _ (i _ l).1) (fun _ l => eq _ (i _ l).2)⟩

theorem Blocks.pulls (h : Blocks p) (M : NormalMeasure Ω) :
    Pulls (shift M p h.mono) := by
  intro c F low
  obtain ⟨g,v,t⟩ := h.inverse_on (small_insert (small_test F) (shift M p h.mono c))
  have u : DiagramOn (F : Set (IterUlt M)) g := t.restrict (Set.subset_insert _ _)
  refine ⟨g,fun _ x _ y => (u.order x y).mp,fun a _ => v a,?_,
    fun _ _ _ j i => (u.rows _ _ _ i).mp j⟩
  exact fun _ l => ((t.order (Set.mem_insert_of_mem _ l) (Set.mem_insert _ _)).mp
    (low _ l)).trans_eq (v c)

theorem shift_pulls (M : NormalMeasure Ω) (m : StrictMono p) : Pulls (shift M p m) := by
  suffices w : ∀ n, ∀ q : ℕ → ℕ, ∀ b : StrictMono q, q 0 = n → Pulls (shift M q b)
    from w _ p m rfl
  intro n
  induction n with
  | zero => exact fun q b e => (Blocks.mk b e).pulls M
  | succ n ih =>
    intro q b e
    let r (i : ℕ) := q i - 1
    have l (i) := b.monotone (Nat.zero_le i)
    have a : StrictMono r := by
      intro i j ij
      have u := l i
      have v := b ij
      unfold r
      omega
    have eq : q = (fun i : ℕ => i+1) ∘ r := by
      funext i
      have v := l i
      simp only [Function.comp_apply,r]
      omega
    have h : Pulls (up M) := up_back
    have v : shift M q b = up M ∘ shift M r a := by
      funext x
      exact (Blocks.word_shift x b (succ_strict.comp a) (congrArg (Blocks.word x) eq)).trans
        (shift_comp M _ _ succ_strict a x)
    rw [v]
    exact h.comp (ih r a (by simp [r,e]))

theorem shift_mover (M : NormalMeasure Ω) (m : StrictMono p) {n : ℕ}
    (l : ∀ i < n, p i = i) (v : n < p n) :
    Mover (shift M p m) (seed (M:=M) n) := by
  refine ⟨shift_strictMono M p m,fun _ z => shift_fix_lt_seed M p m n l z,
    ?_,fun _ _ _ => (shift_rows m _ _ _).mp,shift_pulls M m⟩
  rw [shift_seed]
  exact seed_strictMono M v


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.inverse_on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.pulls
#print axioms LogicUnity.CrossRepo.JointPinsRoom.shift_pulls
#print axioms LogicUnity.CrossRepo.JointPinsRoom.shift_mover
