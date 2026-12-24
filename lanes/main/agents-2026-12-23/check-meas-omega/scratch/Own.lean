import LogicUnity.CrossRepo.GeminiMeasBothOmega
import LogicUnity.CrossRepo.GeminiMeasBothNewMovers
import LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec
/-! Second reading of `GeminiMeasBothOmega`: the statement with all definitions of patterns written out, and what the last theorems are worth as statements. Scratch, no module. -/
namespace CheckMeasOmega
open Cardinal Ordinal Set
open LogicUnity.CrossRepo
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.GeminiMeasBothOmega
universe u v
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- P occurs along J, written out: points of the iterate along J that give every fact its sign, and for every mover one increasing map J → J whose shift gives its facts their signs. -/
theorem occurs_iff {J : Type v} [LinearOrder J] {n : ℕ} (P : JPat n) (x : Fin n → (plus r h).Iter J) : JCop r h P x ↔
    (∀ f ∈ P.facts, (match f.1 with
      | .base (.lt a b) => x a < x b
      | .base (.sum a b c) => iadd r h (x a) (x b) = x c
      | .base (.closed a) => ∀ j, ∀ q < x a, imul r h j q < x a
      | .base (.one a) => x a = pt r h [(none, [])]
      | .ind a => pt r h [] < x a ∧ ∀ q < x a, ∀ q' < x a, iadd r h q q' < x a
      | .mul j a b => imul r h j (x a) = x b) ↔ f.2 = true) ∧
    ∀ l ∈ P.movs, ∃ (σ : J → J) (hσ : StrictMono σ), ∀ q ∈ l, (plus r h).ext hσ (x q.1) = x q.2.1 ↔ q.2.2 = true := by
  refine and_congr (forall₂_congr fun f _ => iff_congr ?_ Iff.rfl) Iff.rfl
  rcases f with ⟨(_ | _ | _ | _) | _ | _, b⟩ <;> exact Iff.rfl

/-- **What is proved**: for every list of equations v i = 1, v i + v j = v k, v i · v j = v k, a solution in positive integers exists iff the pattern `compile S` occurs along ω, and iff it occurs along any given infinite ordinal. For every regular uncountable θ. -/
theorem own (S : DiophSys) : ((∃ w : Fin S.vars → ℕ, (∀ i, 0 < w i) ∧ ∀ e ∈ S.eqs, match e with
      | .one i => w i = 1
      | .add i j k => w i + w j = w k
      | .mul i j k => w i * w j = w k) ↔ ∃ x : Fin (compile S).1 → (plus r h).Iter ℕ, JCop r h (compile S).2 x) ∧
    ∀ α : Ordinal.{v}, ω ≤ α → (S.HasPosSol ↔ ∃ x : Fin (compile S).1 → (plus r h).Iter (Set.Iio α), JCop r h (compile S).2 x) := by
  refine ⟨?_,fun α hα => compile_iff_ord r h hα S⟩
  rw [show (∃ x : Fin (compile S).1 → (plus r h).Iter ℕ, JCop r h (compile S).2 x) ↔ _ from (compile_iff_nat r h S).symm]
  refine exists_congr fun w => and_congr_right fun _ => forall₂_congr fun e _ => ?_
  cases e <;> exact Iff.rfl

/-- **The list of minimal copies**: a complete finite list for `compile S` is empty iff S has no solution. This is the same reduction, not a second one. -/
theorem list_empty (S : DiophSys) (L : List (Fin (compile S).1 → Tm ℕ))
    (H : ∀ x : Fin (compile S).1 → (plus r h).Iter ℕ, Minimal (JCop r h (compile S).2) x ↔ ∃ v ∈ L, x = fun a => pt r h (v a)) : L = [] ↔ ¬ S.HasPosSol := by
  have e : S.HasPosSol ↔ ∃ x : Fin (compile S).1 → (plus r h).Iter ℕ, Minimal (JCop r h (compile S).2) x :=
    (compile_iff_nat r h S).trans (occurs_iff_exists_minimal r h (compile S).2)
  rw [e]
  constructor
  · rintro rfl ⟨x,hx⟩
    obtain ⟨v,hv,_⟩ := (H x).mp hx
    exact List.not_mem_nil hv
  · intro no
    by_contra ne
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
    exact no ⟨_,(H _).mpr ⟨v,hv,rfl⟩⟩

/-- **The conclusion of the last three definitions is empty as a statement**: `Decidable` is inhabited for every proposition by the axiom of choice. They are programs relative to a given program, and say nothing about computable functions. -/
theorem conclusion_free : Nonempty (∀ S : DiophSys, Decidable S.HasPosSol) := ⟨fun _ => Classical.propDecidable _⟩
theorem hypothesis_free : Nonempty (∀ (n : ℕ) (P : JPat n), Decidable (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x)) := ⟨fun _ _ => Classical.propDecidable _⟩

/-! Small cases -/
theorem no_vars : (⟨0,[]⟩ : DiophSys).HasPosSol := ⟨fun i => i.elim0,fun i => i.elim0,fun _ h => absurd h List.not_mem_nil⟩
theorem one_plus_one : ¬ (⟨1,[.add 0 0 0]⟩ : DiophSys).HasPosSol := by
  rintro ⟨v,p,H⟩
  have a := H _ (List.mem_singleton_self _)
  have b := p 0
  change v 0+v 0 = v 0 at a
  omega
/-- So this pattern of 14 points occurs nowhere, and this one of 1 point occurs. -/
theorem small : (¬ ∃ x : Fin _ → (plus r h).Iter ℕ, JCop r h (compile ⟨1,[.add 0 0 0]⟩).2 x) ∧ ∃ x : Fin _ → (plus r h).Iter ℕ, JCop r h (compile ⟨0,[]⟩).2 x :=
  ⟨fun e => one_plus_one ((compile_iff_nat r h _).mpr e),(compile_iff_nat r h _).mp no_vars⟩
end CheckMeasOmega
#print axioms CheckMeasOmega.occurs_iff
#print axioms CheckMeasOmega.own
#print axioms CheckMeasOmega.list_empty
#print axioms CheckMeasOmega.small
open LogicUnity.CrossRepo.GeminiMeasBothOmega in
#eval ((compile ⟨1,[.add 0 0 0]⟩).1,(compile ⟨1,[.add 0 0 0]⟩).2.facts.length,(compile ⟨1,[.add 0 0 0]⟩).2.movs.map (List.map fun q => (q.1.val,q.2.1.val,q.2.2)))
#check @LogicUnity.CrossRepo.GeminiMeasBothOmega.min_list_implies_h10
#check @LogicUnity.CrossRepo.GeminiMeasBothNewMovers.gen_in_no_new_movers_lt_omega_mul_two
#check @LogicUnity.CrossRepo.GeminiMeasBothNewMovers.jpat_new_movers_unavoidable_ge_omega_mul_two
#check @LogicUnity.CrossRepo.GeminiMeasBothNewMovers.gen_in_three_new_movers
#check @LogicUnity.CrossRepo.GeminiMeasBothNewMovers.fill_no_new_movers_lt_omega_mul_two
#check @LogicUnity.CrossRepo.GeminiMeasBothNewMovers.new_movers_unavoidable_ge_omega_mul_two
#print axioms LogicUnity.CrossRepo.GeminiMeasBothNewMovers.gen_in_three_new_movers
#print axioms LogicUnity.CrossRepo.GeminiMeasBothNewMovers.jpat_new_movers_unavoidable_ge_omega_mul_two
#check @LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_least
#check @LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_in
#check @LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.gen_closedJ
#check @LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_along
#check @LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_high
#check @LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_occA_primrec
#print axioms LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_primrec
#print axioms LogicUnity.CrossRepo.GeminiMeasBothClosedPrimrec.closedJ_in
