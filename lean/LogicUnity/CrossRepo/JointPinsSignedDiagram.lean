import LogicUnity.CrossRepo.JointPinsSupportCode

/-!
# A common signed diagram for the two systems

The formula test uses the ambient iterate for quantifiers. This gives
all completion facts and individual replies, including negative tests.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

local notation "I" => IterUlt M

structure DiagramOn (F : Set I) (f : I → I) : Prop where
  formulas : ∀ φ x, (∀ i < bd φ, x i ∈ F) → (Sat φ x ↔ Sat φ (f ∘ x))
  rows : ∀ n x y, (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
    (E n x y ↔ E n (f ∘ x) (f ∘ y))

namespace DiagramOn
variable {F G : Set (IterUlt M)} {f g : IterUlt M → IterUlt M}

theorem restrict (h : DiagramOn F f) (i : G ⊆ F) : DiagramOn G f :=
  ⟨fun _ _ v => h.formulas _ _ (fun _ l => i (v _ l)),
   fun _ _ _ w => h.rows _ _ _ (fun _ l => ⟨i (w _ l).1,i (w _ l).2⟩)⟩

theorem comp (h : DiagramOn F f) (v : DiagramOn G g) (j : Set.MapsTo f F G) :
    DiagramOn F (g ∘ f) :=
  ⟨fun _ _ u => (h.formulas _ _ u).trans (v.formulas _ _ (fun _ l => j (u _ l))),
   fun _ _ _ w => (h.rows _ _ _ w).trans (v.rows _ _ _
     (fun _ l => ⟨j (w _ l).1,j (w _ l).2⟩))⟩

theorem reindex {σ : ℕ → ℕ} (m : StrictMono σ) :
    DiagramOn F (shift M σ m) :=
  ⟨fun φ x _ => (sat_shift m φ x).symm,fun n x y _ => shift_rows m n x y⟩

theorem order (h : DiagramOn F f) {a b : I} (x : a ∈ F) (y : b ∈ F) :
    a < b ↔ f a < f b := by
  let v (i : ℕ) := if i = 0 then a else b
  exact h.formulas (.lt 0 1) v (fun i _ => by unfold v; split <;> assumption)

theorem facts (h : DiagramOn F f) (l : List I) (m : ℕ) (w : ∀ x ∈ l, x ∈ F) :
    SubtleOmega.Fact l m ↔ SubtleOmega.Fact (l.map f) m := by
  rcases l.eq_nil_or_concat with e|⟨t,d,rfl⟩
  · simp [e]
  rw [List.concat_eq_append] at w ⊢
  let zs := t ++ [d]
  let x (i : ℕ) := zs.getD i d
  have mbr (i : ℕ) : x i ∈ F := by
    apply w
    change zs.getD i d ∈ zs
    by_cases hi : i < zs.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),zs]
  have e : (List.range zs.length).map x = zs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp only [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem _ _ hi
  have a := h.formulas (.fact (List.range zs.length) m) x (fun i _ => mbr i)
  simp only [Sat,←List.map_map,e] at a
  exact a

theorem completion (h : DiagramOn F f) {c : I} (hc : c ∈ F) {xs us ys : List I} (l : ℕ)
    (X : ∀ x ∈ xs, x ∈ F) (U : ∀ u ∈ us, u ∈ F) (Y : ∀ y ∈ ys, y ∈ F) :
    (Answer (BelowR SubtleOmega.Fact (f c)) (xs.map f) l (us.map f) (ys.map f) ∧
      SubtleOmega.Fact (fList (xs.map f) (us.map f) (ys.map f) l) (l+us.length)) ↔
    (Answer (BelowR SubtleOmega.Fact c) xs l us ys ∧
      SubtleOmega.Fact (fList xs us ys l) (l+us.length)) := by
  classical
  let A := (c :: (xs ++ us ++ ys)).toFinset
  have k : ∀ p ∈ A, p ∈ F := by
    intro p j
    simp only [A,List.mem_toFinset,List.mem_cons,List.mem_append] at j
    rcases j with rfl|(a|a)|a
    · exact hc
    · exact X _ a
    · exact U _ a
    · exact Y _ a
  exact finite_completion_under_signed_map (F:=A) (h:=f)
    (fun _ x _ y => h.order (k _ x) (k _ y))
    (fun _ _ v => h.facts _ _ (fun _ j => k _ (v _ j))) (by simp [A]) l
    (fun _ j => by simp [A,j]) (fun _ j => by simp [A,j]) (fun _ j => by simp [A,j])
end DiagramOn


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.DiagramOn.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.DiagramOn.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.DiagramOn.order
#print axioms LogicUnity.CrossRepo.JointPinsRoom.DiagramOn.facts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.DiagramOn.completion
