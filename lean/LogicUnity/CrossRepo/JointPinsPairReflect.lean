import LogicUnity.CrossRepo.JointPinsPairRange

/-!
# One small native hull closed under all partial inverses

Only finite restrictions of increasing maps are needed. Use one
representative for each finite word, even to retrieve a preimage
which has not previously been placed in the hull.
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


open RealizePair (slots slot_agree)

structure Reflect (H : Set I) : Prop extends SeedHull H where
  reflects : ∀ {q : ℕ → ℕ} (u : StrictMono q) (x : I), shift M q u x ∈ H → x ∈ H

open Classical in
noncomputable def realize (w : List ℕ) : ℕ ↪o ℕ :=
  if b : ∃ q : ℕ ↪o ℕ, (List.range w.length).map q = w then b.choose
  else RelEmbedding.refl _

theorem realize_word (x : I) (u : StrictMono q) :
    shift M _ (realize (Blocks.word x q)).strictMono x = shift M q u x := by
  let w := Blocks.word x q
  have l : w.length = (rep x).arity := by simp [w,Blocks.word]
  have b : ∃ r : ℕ ↪o ℕ, (List.range w.length).map r = w :=
    ⟨OrderEmbedding.ofStrictMono q u,by rw [l];rfl⟩
  apply Blocks.word_shift
  change (List.range (rep x).arity).map (realize w) = w
  rw [←l,realize,dif_pos b]
  exact b.choose_spec

noncomputable def retract (M : NormalMeasure Ω) (w : List ℕ) : IterUlt M → IterUlt M :=
  haveI : Nonempty (IterUlt M) := ⟨seed (M:=M) 0⟩
  Function.invFun (shift M _ (realize w).strictMono)

theorem retract_word (x : I) (u : StrictMono q) :
    retract M (Blocks.word x q) (shift M q u x) = x := by
  haveI : Nonempty I := ⟨s 0⟩
  rw [←realize_word x u]
  exact Function.leftInverse_invFun (shift_strictMono M _ (realize _).strictMono).injective _

theorem reflect_hull {F : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ) (b : #F ≤ κ) :
    ∃ H : Set I, F ⊆ H ∧ #H ≤ κ ∧ Reflect H := by
  let op : ULift.{u} (ℕ ⊕ List ℕ) ⊕ ULift.{u} (List ℕ) → List I → List I → List I → List I :=
    Sum.elim (seedOp M) (fun w L _ _ => L.map (retract M w.down))
  obtain ⟨H,e,m,v,w⟩ := native_hull (s 0) l (mk_le_aleph0.trans l) op b
  refine ⟨H,e,m,⟨v,?_,?_⟩,?_⟩
  · intro n
    exact w (.inl ⟨.inl n⟩) [] [] [] (by simp) (by simp) (by simp) _ List.mem_cons_self
  · intro q a x hx
    apply w (.inl ⟨.inr (Blocks.word x q)⟩) [x] [] [] (by simpa using hx) (by simp) (by simp)
    simp [op,seedOp,Blocks.read_shift x a]
  intro q a x hx
  apply w (.inr ⟨Blocks.word x q⟩) [shift M _ a x] [] [] (by simpa using hx) (by simp) (by simp)
  simp [op,retract_word x a]


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.realize_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.retract_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.reflect_hull
