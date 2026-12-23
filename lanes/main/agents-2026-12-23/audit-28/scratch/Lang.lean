import LogicUnity.CrossRepo.RoadCrossRootMainBenchSumLang
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOccFront

/-!
# Checks for audit 28, part B

* `trail_exact`: the copies of `trail` are the same if every fact about the points is asserted or denied. So exact copies in a
  finite language do not stop the trick either.
* `one_world`: in a level with one world, part 4 says only that least copies exist (`agree_self`).
* `front_nat`: with points in ℕ, the second score is a computable list of the minimal copies; the names say nothing.
-/

namespace LogicUnity.CrossRepo.MainBench.Audit28

set_option autoImplicit false
universe a b

/-- With exact copies `trail` has the same copies. -/
theorem trail_exact {X : Type b} [LinearOrder X] {x : ℕ → X} (inj : Function.Injective x) (m : ℕ) (c : Fin (m+1) → X) :
    (trail x).Copy m () c ↔ (∀ i : Fin (m+1), c i = x 0 ↔ i.val = 0) ∧
      ∀ i j : Fin (m+1), (∃ k, c i = x k ∧ c j = x (k+1)) ↔ i.val + 1 = j.val := by
  constructor
  · intro h
    obtain rfl := (trail_copy inj m c).mp h
    refine ⟨fun i => inj.eq_iff, fun i j => ⟨?_, fun e => ⟨i.val, rfl, congrArg x e.symm⟩⟩⟩
    rintro ⟨k, e, e'⟩
    have := inj e; have := inj e'; omega
  · rintro ⟨h, k⟩
    exact ⟨fun i e => (h i).mpr e, fun i j e => (k i j).mpr e⟩

theorem one_world (L : Level.{a, b}) [Subsingleton L.World] (w w' : L.World) : L.Agree w w' ↔ L.Least w := by
  rw [Subsingleton.elim w' w]; exact Level.agree_self w

/-- The charts: the second score is a computable list of the minimal charts. -/
theorem front_nat (K : TrackA.Raw.Pat → Prop) (E : (ℕ → ℕ) → Prop) (F : TrackA.Raw.Pat → List (List ℕ)) (hF : Computable F)
    (h : ∀ P v, v ∈ F P ↔ ∃ c, Minimal ((charts K E).Copy P ()) c ∧ v = List.ofFn c) : (charts K E).Front () := by
  have lt : Computable fun n : ℕ × ℕ => decide (n.1 ≤ n.2) := (Primrec.nat_le.comp Primrec.fst Primrec.snd).decide.to_comp
  refine ⟨ℕ, inferInstance, fun n : ℕ => some n, fun n => decide (n.1 ≤ n.2), F, lt, hF, ?_, fun P => ⟨fun v hv => ?_, fun d hd => ?_⟩⟩
  · rintro a b x y ⟨⟩ ⟨⟩; exact decide_eq_true_iff
  · obtain ⟨c, m, rfl⟩ := (h P v).mp hv
    exact ⟨c, m, rfl⟩
  · obtain ⟨c, l, m⟩ := exists_minimal_le_of_wellFoundedLT (α := Fin (P.length + 2) → ℕ) ((charts K E).Copy P ()) d hd
    exact ⟨c, l, m, _, (h P _).mpr ⟨c, m, rfl⟩, rfl⟩

end LogicUnity.CrossRepo.MainBench.Audit28

#print axioms LogicUnity.CrossRepo.MainBench.Audit28.trail_exact
#print axioms LogicUnity.CrossRepo.MainBench.Audit28.one_world
#print axioms LogicUnity.CrossRepo.MainBench.Audit28.front_nat
#print axioms LogicUnity.CrossRepo.MainBench.mixedOcc
#print axioms LogicUnity.CrossRepo.MainBench.valid_front
#print axioms LogicUnity.CrossRepo.MainBench.mixed_front
#print axioms LogicUnity.CrossRepo.MainBench.order_not_lang
#print axioms LogicUnity.CrossRepo.MainBench.trail_passes
#print axioms LogicUnity.CrossRepo.MainBench.sums_front
