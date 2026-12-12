import LogicUnity.CrossRepo.SeedTower
import Proofs.III25.DyadicProjection

/-!
The observation quotient also preserves the two operations. A successor
cycle has a canonical origin for application, the predecessor of the
generator. Rotating to that origin recovers the literal source table of
Lineages III25 without a hypothesis about row growth or the generator's
original label. Rotation preserves every dyadic residue partition.
-/

namespace LogicUnity.CrossRepo.Seed
namespace CriticalCycle

open Proofs.III25

variable {A X : Type} {T : CriticalAction A X} {n : ℕ} (C : CriticalCycle T n)

/-- The observable code from `residue_code`, now as a map. -/
noncomputable def project (k : ℕ) (x : A) : Fin (2^k) :=
  ⟨Function.surjInv C.onto x % 2^k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem project_row {k : ℕ} (hk : k ≤ n) (a : ℕ) :
    (C.project k (C.row a)).val = a % 2^k :=
  ((C.row_iff _ _).mp (Function.surjInv_eq C.onto (C.row a))).of_dvd (Nat.pow_dvd_pow _ hk)

theorem project_lift {k : ℕ} (hk : k ≤ n) (x : Fin (2^k)) :
    C.project k (C.row x.val) = x :=
  Fin.ext ((C.project_row hk _).trans (Nat.mod_eq_of_lt x.isLt))

theorem project_surjective {k : ℕ} (hk : k ≤ n) : Function.Surjective (C.project k) :=
  fun x => ⟨_, C.project_lift hk x⟩

private theorem positive_iff {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PositiveResidue m a = PositiveResidue m b ↔ a ≡ b [MOD m] := by
  have e : a ≡ b [MOD m] ↔ a-1 ≡ b-1 [MOD m] := by
    symm
    rw [← Nat.ModEq.add_iff_right (Nat.ModEq.refl (n := m) 1),
      Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
  rw [e]
  exact Nat.add_right_cancel_iff

/-- The original label of the generator need not be one. Starting with
its predecessor puts application in the positive coordinates of III25. -/
theorem literal_coordinates :
    ∃ (p : ℕ) (L : A → ℕ), C.row (p+1) = C.gen ∧
      (∀ x, 0 < L x ∧ L x ≤ 2^n ∧ C.row (p + L x) = x) ∧
      ∀ x y, L (T.app x y) = value (2^n) (L x) (L y) := by
  have pos := Nat.two_pow_pos n
  obtain ⟨g,hg⟩ := C.onto C.gen
  let p := (g + 2^n - 1) % 2^n
  have hp : p < 2^n := Nat.mod_lt _ pos
  have gen : C.row (p+1) = C.gen := by
    refine (C.period _ g ?_).trans hg
    unfold Nat.ModEq p
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
  have coords (x : A) : ∃ i, 0 < i ∧ i ≤ 2^n ∧ C.row (p+i) = x := by
    obtain ⟨b,rfl⟩ := C.onto x
    refine ⟨(b+2^n-p-1) % 2^n + 1, Nat.succ_pos _, Nat.mod_lt _ pos, C.period _ _ ?_⟩
    unfold Nat.ModEq
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod,
      show p + (b+2^n-p-1) + 1 = b+2^n by omega, Nat.add_mod_right]
  choose L spec using coords
  let R := fun i => C.row (p+i)
  have inverse {i : ℕ} (hi : 0 < i) (hi' : i ≤ 2^n) : L (R i) = i := by
    obtain ⟨hl,hu,e⟩ := spec (R i)
    have h := (positive_iff hl hi).mpr (Nat.ModEq.add_left_cancel' p ((C.row_iff _ _).mp e))
    rwa [positiveResidue_identity hl hu, positiveResidue_identity hi hi'] at h
  have step (i : ℕ) : T.app (R i) C.gen = R (i+1) := by
    unfold R
    rw [C.next, Nat.add_assoc]
  have idGen : T.app (R (2^n)) C.gen = C.gen := by
    rw [step]
    refine (C.period _ (p+1) ?_).trans gen
    apply Nat.ModEq.add_left p
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).add_right 1 |>.trans (by simp [Nat.ModEq])
  have fixed (b : ℕ) : T.app (R (2^n)) (R (b+1)) = R (b+1) := by
    induction b with
    | zero => rw [show R (0+1) = C.gen from gen, idGen]
    | succ b ih => rw [← step, T.ld, ih, idGen]
  let mul := fun a b => L (T.app (R a) (R b))
  have laws : SourceTable (2^n) mul := by
    constructor
    · intro b hb hu
      cases b with
      | zero => omega
      | succ j =>
        unfold mul
        rw [fixed, inverse hb hu]
    · intro a _ ha
      unfold mul
      rw [show R 1 = C.gen from gen, step, inverse (by omega) ha]
    · intro a b _ _ _ _
      unfold mul
      rw [← step b, T.ld, step a, show R (L (T.app (R a) (R b))) = _ from
        (spec (T.app (R a) (R b))).2.2]
  refine ⟨p, L, gen, spec, ?_⟩
  intro x y
  obtain ⟨hx,hx',ex⟩ := spec x
  obtain ⟨hy,hy',ey⟩ := spec y
  have e := value_unique laws hx hx' hy hy'
  unfold mul R at e
  rwa [ex, ey] at e

/-- At every cutoff, equality of observations is a congruence for application. -/
theorem project_app {k : ℕ} (hk : k ≤ n) {a b c d : A}
    (h : C.project k a = C.project k b) (g : C.project k c = C.project k d) :
    C.project k (T.app a c) = C.project k (T.app b d) := by
  obtain ⟨p,L,_,spec,mul⟩ := C.literal_coordinates
  have test (x y : A) :
      C.project k x = C.project k y ↔ PositiveResidue (2^k) (L x) = PositiveResidue (2^k) (L y) := by
    rw [positive_iff (spec x).1 (spec y).1, ← Nat.ModEq.add_iff_left (Nat.ModEq.refl p)]
    rw [Fin.ext_iff, Nat.ModEq, ← C.project_row hk, ← C.project_row hk, (spec x).2.2, (spec y).2.2]
  have rule (x y : A) :
      PositiveResidue (2^k) (L (T.app x y)) =
        value (2^k) (PositiveResidue (2^k) (L x)) (PositiveResidue (2^k) (L y)) := by
    rw [mul]
    exact dyadic_projection k (Nat.pow_dvd_pow _ hk) _ _ (spec x).1 (spec x).2.1
      (spec y).1 (spec y).2.1
  rw [test, rule, rule, (test a b).mp h, (test c d).mp g]

theorem project_next {k : ℕ} (hk : k ≤ n) (a : A) :
    (C.project k (T.app a C.gen)).val = ((C.project k a).val + 1) % 2^k := by
  obtain ⟨i,rfl⟩ := C.onto a
  rw [C.next, C.project_row hk, C.project_row hk, Nat.mod_add_mod]

/-- Composition is determined by its application to the generator.
Successor stays cancellative even after projection. -/
theorem project_comp {k : ℕ} (hk : k ≤ n) {a b c d : A}
    (h : C.project k a = C.project k b) (g : C.project k c = C.project k d) :
    C.project k (T.comp a c) = C.project k (T.comp b d) := by
  have e := C.project_app hk h (C.project_app hk g (rfl : C.project k C.gen = C.project k C.gen))
  rw [← T.compose, ← T.compose, Fin.ext_iff, C.project_next hk, C.project_next hk] at e
  have m := Nat.ModEq.add_right_cancel' 1 (n := 2^k) e
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (C.project k _).isLt, Nat.mod_eq_of_lt (C.project k _).isLt] at m
  exact Fin.ext m

end CriticalCycle

namespace A4

/-- The concrete sixteen rows, with zero representing the top. Both
operations descend to all five precisions by the same structural argument. -/
theorem quotient {k : ℕ} (hk : k ≤ 4) {a b c d : Fin 16}
    (h : a.val ≡ b.val [MOD 2^k]) (g : c.val ≡ d.val [MOD 2^k]) :
    (app a c).val ≡ (app b d).val [MOD 2^k] ∧
    (comp a c).val ≡ (comp b d).val [MOD 2^k] := by
  have projected (x : Fin 16) : (cycle.project k x).val = x.val % 2^k := by
    have e : cycle.row x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    simpa only [e] using cycle.project_row hk x.val
  have test (x y : Fin 16) : cycle.project k x = cycle.project k y ↔ x.val ≡ y.val [MOD 2^k] := by
    rw [Fin.ext_iff, projected, projected, Nat.ModEq]
  have l := (test a b).mpr h
  have r := (test c d).mpr g
  exact ⟨(test _ _).mp (cycle.project_app hk l r), (test _ _).mp (cycle.project_comp hk l r)⟩

end A4
end LogicUnity.CrossRepo.Seed
