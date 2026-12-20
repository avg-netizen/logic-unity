import LogicUnity.CrossRepo.JointPinsCardinalSections

/-!
# Joint tests at the selector bound

A common substitution for fewer than σ many sequence tests can be
required to preserve the entire signed diagram of a prescribed
support of size less than σ. No regularity of σ is needed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

variable {H : Set (IterUlt M)} {ι : Type u}

abbrev Tests (H : Set I) := (List H × Fm) ⊕ (List H × List H × ℕ)

theorem test_bound (b : #H < selectorSize M) : #(Tests H) < selectorSize M := by
  haveI := infinite_base M
  let c := max (#Ω) (#H)
  have v : c < selectorSize M := max_lt (selector_bounds M).1 b
  have m : ℵ₀ ≤ c := (aleph0_le_mk Ω).trans (le_max_left _ _)
  have l : #(List H) ≤ c := (mk_list_le_max H).trans (max_le m (le_max_right _ _))
  have f : Cardinal.lift.{u} (#Fm) ≤ c :=
    (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=Fm))).trans (by simpa using m)
  simp only [Tests,mk_sum,mk_prod,mk_nat,lift_id,lift_uzero,lift_aleph0]
  exact (add_le_of_le m (mul_le_of_le m l f) (mul_le_of_le m l (mul_le_of_le m l m))).trans_lt v

theorem word_bound (b : #H < selectorSize M) : #(H × List ℕ) < selectorSize M := by
  haveI := infinite_base M
  let c := max (#Ω) (#H)
  have v : c < selectorSize M := max_lt (selector_bounds M).1 b
  have m : ℵ₀ ≤ c := (aleph0_le_mk Ω).trans (le_max_left _ _)
  rw [mk_prod,lift_uzero,mk_list_eq_mk,mk_nat,lift_aleph0]
  exact (mul_le_of_le m (le_max_right _ _) m).trans_lt v

noncomputable def listed (l : List H) (i : ℕ) :=
  (l.map Subtype.val).getD i (seed (M:=M) 0)

theorem segment {x : ℕ → I} {n : ℕ} (v : ∀ i < n, x i ∈ H) :
    ∃ l : List H, ∀ i < n, listed l i = x i := by
  refine ⟨List.ofFn (fun j : Fin n => ⟨x j,v j j.isLt⟩),?_⟩
  intro i t
  simp [listed,List.getD_eq_getElem?_getD,t]

theorem row_congr {n : ℕ} {x y z w : ℕ → I}
    (a : ∀ i ≤ n, x i = z i) (b : ∀ i ≤ n, y i = w i) :
    E n x y ↔ E n z w :=
  ⟨fun h => h.congr a b,fun h => h.congr (fun i k => (a i k).symm) (fun i k => (b i k).symm)⟩

theorem signed_tests {β : Type v} (g : β → (ℕ → Ω) → ℕ → Ω)
    (pull : ∀ {α : Type u}, #α < selectorSize M → ∀ W : α → Set (ℕ → Ω),
      (∀ i, AE M (W i)) → ∃ p, ∀ i, AE M {t | g p t ∈ W i})
    (b : #H < selectorSize M) (l : #ι < selectorSize M)
    (T : ι → Set (ℕ → Ω)) (h : ∀ i, AE M (T i)) :
    ∃ p, (∀ i, AE M {t | g p t ∈ T i}) ∧
      ∀ f : I → I, (∀ x, AE M {t | val (f x) t = val x (g p t)}) → DiagramOn H f := by
  let W : Tests H → Set (ℕ → Ω)
    | .inl (L,φ) => fmTest φ (listed L)
    | .inr (L,K,n) => rowTest n (listed L) (listed K)
  have v : ∀ i, AE M (W i) := by
    rintro (⟨L,φ⟩|⟨L,K,n⟩)
    · exact ae_fm _ _
    exact ae_row _ _ _
  obtain ⟨p,d⟩ := pull (selector_sum (test_bound b) l) (Sum.elim W T) (by
    rintro (i|i)
    · exact v i
    exact h i)
  refine ⟨p,fun i => d (.inr i),fun f u => ⟨?_,?_⟩⟩
  · intro φ x r
    obtain ⟨L,e⟩ := segment r
    have a := eval_fm (g:=g p) (f:=f) (φ:=φ) (x:=listed L)
      (d (.inl (.inl (L,φ)))) (fun _ _ => u _)
    exact (sat_congr _ e).symm.trans (a.trans (sat_congr _ fun i k => congrArg f (e i k)))
  intro n x y r
  obtain ⟨L,e⟩ := segment (x:=x) (n:=n+1) (fun i k => (r i (Nat.le_of_lt_succ k)).1)
  obtain ⟨K,t⟩ := segment (x:=y) (n:=n+1) (fun i k => (r i (Nat.le_of_lt_succ k)).2)
  have a := eval_row (g:=g p) (f:=f) (n:=n) (x:=listed L) (y:=listed K)
    (d (.inl (.inr (L,K,n)))) (fun _ _ => u _) (fun _ _ => u _)
  have X (i) (k : i ≤ n) := e i (Nat.lt_succ_of_le k)
  have Y (i) (k : i ≤ n) := t i (Nat.lt_succ_of_le k)
  exact (row_congr X Y).symm.trans (a.trans (row_congr
    (fun i k => congrArg f (X i k)) (fun i k => congrArg f (Y i k))))

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.test_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.word_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_tests
