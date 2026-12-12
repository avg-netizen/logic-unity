import LogicUnity.CrossRepo.SeedLD
import Mathlib.Data.Nat.ModEq

/-!
Generator probes of finite critical actions. A probe reads only the
generator column of the action after a prescribed number of steps.
At cutoff k+1 the exact criterion for a fixed family of probes is coverage
modulo 2^k. We allow arbitrary natural labels for the same cyclic row.
-/

namespace LogicUnity.CrossRepo.Seed

/-- Numbering a critical action by a successor cycle. The critical height
is the truncated dyadic valuation, including height n for residue zero. -/
structure CriticalCycle {A X : Type} (T : CriticalAction A X) (n : ℕ) where
  row : ℕ → A
  onto : Function.Surjective row
  period : ∀ a b, a ≡ b [MOD 2^n] → row a = row b
  gen : A
  next : ∀ a, T.app (row a) gen = row (a+1)
  height : X → ℕ
  valuation : ∀ a j, j ≤ n → (j ≤ height (T.crit (row a)) ↔ 2^j ∣ a)

namespace CriticalCycle

variable {A X : Type} {T : CriticalAction A X} {n : ℕ} (C : CriticalCycle T n)

/-- Read the generator column after i right applications to the generator. -/
def probe (k a i : ℕ) := min k (C.height (T.act (C.row (a+i)) (T.crit C.gen)))

theorem probe_iff {k j : ℕ} (hk : k ≤ n) (hj : j ≤ k) (a i : ℕ) :
    j ≤ C.probe k a i ↔ 2^j ∣ a+i+1 := by
  unfold probe CriticalAction.act
  rw [← T.descent, C.next, le_min_iff, and_iff_right hj, C.valuation _ _ (hj.trans hk)]

theorem truncate {k l : ℕ} (h : k ≤ l) (a i : ℕ) :
    min k (C.probe l a i) = C.probe k a i := by
  unfold probe
  rw [← min_assoc, min_eq_left h]

theorem probe_congr {k a b : ℕ} (hk : k ≤ n) (h : a ≡ b [MOD 2^k]) (i : ℕ) :
    C.probe k a i = C.probe k b i := by
  have eq (j : ℕ) (hj : j ≤ k) : j ≤ C.probe k a i ↔ j ≤ C.probe k b i := by
    rw [C.probe_iff hk hj, C.probe_iff hk hj]
    exact ((h.add_right i).add_right 1).dvd_iff (Nat.pow_dvd_pow _ hj)
  exact le_antisymm ((eq _ (min_le_left _ _)).mp le_rfl) ((eq _ (min_le_left _ _)).mpr le_rfl)

private theorem twice_or_once {h a : ℕ} (d : h ∣ a) :
    a ≡ 0 [MOD h*2] ∨ a ≡ h [MOD h*2] := by
  obtain ⟨x,rfl⟩ := d
  let y := x / 2
  have split : x = 2*y ∨ x = 2*y+1 := by unfold y; omega
  rcases split with hy | hy
  · left
    rw [Nat.modEq_zero_iff_dvd]
    exact ⟨y, by rw [hy, ← Nat.mul_assoc]⟩
  · right
    rw [hy, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ y)).add_right h |>.trans (by simp [Nat.ModEq])

private theorem distinguish {k a b i : ℕ} (hk : k+1 ≤ n)
    (d : 2^k ∣ a+i+1) (e : C.probe (k+1) a i = C.probe (k+1) b i) :
    a ≡ b [MOD 2^(k+1)] := by
  have eq (j : ℕ) (hj : j ≤ k+1) : 2^j ∣ a+i+1 ↔ 2^j ∣ b+i+1 := by
    rw [← C.probe_iff hk hj, ← C.probe_iff hk hj, e]
  have f := eq (k+1) le_rfl
  rw [pow_succ, ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd] at f
  rw [pow_succ]
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl i)
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  rcases twice_or_once d with l | l
  · exact l.trans (f.mp l).symm
  rcases twice_or_once ((eq k (by omega)).mp d) with r | r
  · exact (f.mpr r).trans r.symm
  · exact l.trans r.symm

/-- Indistinguishable sibling labels whenever a probe misses their phase. -/
theorem sibling {k a i : ℕ} (hk : k+1 ≤ n) (miss : ¬ 2^k ∣ a+i+1) :
    C.probe (k+1) a i = C.probe (k+1) (a+2^k) i := by
  have same := C.probe_congr (by omega : k ≤ n)
    (show a ≡ a+2^k [MOD 2^k] from by simp [Nat.ModEq]) i
  have lt : ¬ k ≤ C.probe k a i := mt (C.probe_iff (by omega : k ≤ n) le_rfl a i).mp miss
  rw [← C.truncate (show k ≤ k+1 by omega), ← C.truncate (show k ≤ k+1 by omega) (a+2^k)] at same
  rw [← C.truncate (show k ≤ k+1 by omega)] at lt
  omega

/-- A fixed family of offsets determines the residue at the requested
level iff it hits each phase modulo half the period. -/
theorem separates_iff {k : ℕ} (hk : k+1 ≤ n) (P : ℕ → Prop) :
    (∀ a b, (∀ i, P i → C.probe (k+1) a i = C.probe (k+1) b i) →
      a ≡ b [MOD 2^(k+1)]) ↔ ∀ a, ∃ i, P i ∧ 2^k ∣ a+i+1 := by
  constructor
  · intro h a
    by_contra! miss
    have e := h a (a+2^k) fun i hi => C.sibling hk (miss i hi)
    have d := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp e
    rw [Nat.add_sub_cancel_left, pow_succ] at d
    have p := Nat.two_pow_pos k
    have := Nat.le_of_dvd p d
    omega
  · intro cover a b e
    obtain ⟨i,hi,d⟩ := cover a
    exact C.distinguish hk d (e i hi)

/-- The exact length for consecutive probes, at every positive cutoff. -/
theorem window_iff {k : ℕ} (hk : k+1 ≤ n) (w : ℕ) :
    (∀ a b, (∀ i < w, C.probe (k+1) a i = C.probe (k+1) b i) →
      a ≡ b [MOD 2^(k+1)]) ↔ 2^k ≤ w := by
  rw [C.separates_iff hk (fun i => i < w)]
  constructor
  · intro h
    obtain ⟨i,hi,d⟩ := h 0
    have := Nat.le_of_dvd (by omega : 0 < 0+i+1) d
    omega
  · intro h a
    have p := Nat.two_pow_pos k
    have lt := Nat.mod_lt a p
    let i := 2^k - a % 2^k - 1
    refine ⟨i, by unfold i; omega, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_assoc, ← Nat.mod_add_mod,
      show a % 2^k + (i+1) = 2^k by unfold i; omega, Nat.mod_self]

/-- Any representation supporting the generator transition and the
generator column at cutoff k+1 has to distinguish residues at this level. -/
theorem code_reflects {k : ℕ} (hk : k+1 ≤ n) {B : Type}
    (code : A → B) (read : B → ℕ) (step : B → B)
    (observe : ∀ a, read (code a) = min (k+1) (C.height (T.act a (T.crit C.gen))))
    (next : ∀ a, step (code a) = code (T.app a C.gen)) {a b : ℕ}
    (e : code (C.row a) = code (C.row b)) : a ≡ b [MOD 2^(k+1)] := by
  have eq (i : ℕ) : code (C.row (a+i)) = code (C.row (b+i)) := by
    induction i with
    | zero => exact e
    | succ i ih => rw [Nat.add_succ, Nat.add_succ b, ← C.next, ← C.next, ← next, ← next, ih]
  apply (C.window_iff hk _).mpr le_rfl
  intro i _
  unfold probe
  rw [← observe, ← observe, eq]

theorem code_injective {B : Type} (code : A → B) (read : B → ℕ) (step : B → B)
    (observe : ∀ a, read (code a) = C.height (T.act a (T.crit C.gen)))
    (next : ∀ a, step (code a) = code (T.app a C.gen)) : Function.Injective code := by
  intro x y e
  obtain ⟨a,rfl⟩ := C.onto x
  obtain ⟨b,rfl⟩ := C.onto y
  apply C.period
  cases n with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k =>
    exact C.code_reflects le_rfl code (fun z => min (k+1) (read z)) step
      (fun a => by rw [observe]) next e

theorem row_iff (a b : ℕ) : C.row a = C.row b ↔ a ≡ b [MOD 2^n] := by
  refine ⟨fun e => ?_, C.period a b⟩
  cases n with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k =>
    exact C.code_reflects le_rfl id
      (fun z => min (k+1) (C.height (T.act z (T.crit C.gen)))) (fun z => T.app z C.gen)
      (fun _ => rfl) (fun _ => rfl) e

/-- The matching quotient for the generator transition and its observation.
The row number chosen in the proof drops out of the residue by row_iff. -/
theorem residue_code {k : ℕ} (hk : k ≤ n) :
    ∃ code : A → Fin (2^k), (∀ a, (code (C.row a)).val = a % 2^k) ∧
      (∀ x, C.probe k (code x).val 0 = min k (C.height (T.act x (T.crit C.gen)))) ∧
      ∀ x, (code (T.app x C.gen)).val = ((code x).val + 1) % 2^k := by
  let code (x : A) : Fin (2^k) :=
    ⟨Function.surjInv C.onto x % 2^k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have spec (a : ℕ) : (code (C.row a)).val = a % 2^k :=
    ((C.row_iff _ _).mp (Function.surjInv_eq C.onto (C.row a))).of_dvd (Nat.pow_dvd_pow _ hk)
  refine ⟨code, spec, ?_, ?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := C.onto x
    rw [spec]
    exact C.probe_congr hk (show a % 2^k ≡ a [MOD 2^k] from Nat.mod_mod _ _) 0
  · intro x
    obtain ⟨a,rfl⟩ := C.onto x
    rw [C.next, spec, spec, Nat.mod_add_mod]

end CriticalCycle

namespace A4

def cycle : CriticalCycle model 4 where
  row a := ⟨a % 16, Nat.mod_lt _ (by decide)⟩
  onto x := ⟨x.val, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  period _ _ h := Fin.ext h
  gen := 1
  next a := by
    change app _ 1 = _
    rw [successor]
    exact Fin.ext (Nat.mod_add_mod a 16 1)
  height := Fin.val
  valuation a j hj := by
    have test : ∀ x : Fin 16, ∀ t : Fin 5, t.val ≤ (crit x).val ↔ 2^t.val ∣ x.val := by
      decide +kernel
    exact (test ⟨a % 16, Nat.mod_lt _ (by decide)⟩ ⟨j, by omega⟩).trans
      ((show a % 16 ≡ a [MOD 2^4] from Nat.mod_mod _ _).dvd_iff (Nat.pow_dvd_pow _ hj))

/-- Contrast the three whole actions in two_steps with eight observations
when restricted to the generator column. -/
theorem generator_window (w : ℕ) :
    (∀ a b, (∀ i < w, cycle.probe 4 a i = cycle.probe 4 b i) →
      a ≡ b [MOD 16]) ↔ 8 ≤ w :=
  cycle.window_iff (k := 3) le_rfl w

end A4
end LogicUnity.CrossRepo.Seed
