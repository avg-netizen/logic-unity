import LogicUnity.CrossRepo.SeedTower

/-! Adaptive generator observations. Each query may select any offset
from the original row. We count readings, without charging for offset size. -/
namespace LogicUnity.CrossRepo.Seed

inductive Query : ℕ → Type where
  | out (x : ℕ) : Query 0
  | ask {d : ℕ} (i : ℕ) (child : ℕ → Query d) : Query (d+1)

namespace CriticalCycle
variable {A X : Type} {T : CriticalAction A X} {n : ℕ} (C : CriticalCycle T n)

def run (k a : ℕ) : {d : ℕ} → Query d → ℕ
  | _, .out x => x
  | _, .ask i f => run k a (f (C.probe k a i))

/-- r is the residue already known at precision l. Query the unique
offset testing whether the next higher bit is zero. -/
def recover (l r : ℕ) : (d : ℕ) → Query d
  | 0 => .out r
  | d+1 => .ask (2^(l+1)-r-1) fun j =>
    recover (l+1) (if l+1 ≤ j then r else r+2^l) d

private theorem split_bit (a l : ℕ) :
    a % 2^(l+1) = a % 2^l ∨ a % 2^(l+1) = a % 2^l + 2^l := by
  let b := a % 2^(l+1)
  have e := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show l ≤ l+1 by omega))
  change b % 2^l = a % 2^l at e
  change b = _ ∨ b = _
  have h : b < 2^l * 2 := by rw [← pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases lt : b < 2^l
  · exact .inl ((Nat.mod_eq_of_lt lt).symm.trans e)
  · rw [Nat.mod_eq_sub_mod (by omega : 2^l ≤ b), Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem recover_correct {k : ℕ} (hk : k ≤ n) (a : ℕ) {l r d : ℕ}
    (hr : a % 2^l = r) (bound : l+d ≤ k) :
    C.run k a (recover l r d) = a % 2^(l+d) := by
  induction d generalizing l r with
  | zero => exact hr.symm
  | succ d ih =>
    have pos := Nat.two_pow_pos l
    have small : r < 2^l := hr ▸ Nat.mod_lt a pos
    let i := 2^(l+1)-r-1
    have e : r+i+1 = 2^(l+1) := by unfold i; rw [pow_succ]; omega
    have test : l+1 ≤ C.probe k a i ↔ a % 2^(l+1) = r := by
      rw [C.probe_iff hk (by omega), ← Nat.modEq_zero_iff_dvd]
      have hit : r+i+1 ≡ 0 [MOD 2^(l+1)] := by rw [e]; simp [Nat.ModEq]
      have lt : r < 2^(l+1) := by omega
      constructor
      · intro h
        have eq := Nat.ModEq.add_right_cancel (Nat.ModEq.refl i)
          (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h.trans hit.symm))
        exact Eq.trans eq (Nat.mod_eq_of_lt lt)
      · intro h
        have eq : a ≡ r [MOD 2^(l+1)] := h.trans (Nat.mod_eq_of_lt lt).symm
        exact ((eq.add_right i).add_right 1).trans hit
    rw [recover,run,show l+(d+1) = l+1+d by omega]
    apply ih _ (by omega)
    change a % 2^(l+1) = if l+1 ≤ C.probe k a i then r else r+2^l
    simp only [test]
    have alt := split_bit a l
    rw [hr] at alt
    split <;> omega

private theorem different (r l : ℕ) : ¬ r ≡ r+2^l [MOD 2^(l+1)] := by
  intro h
  have d := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h
  rw [Nat.add_sub_cancel_left,pow_succ] at d
  have p := Nat.two_pow_pos l
  have := Nat.le_of_dvd p d
  omega

/-- On a suitable half of any residue class the full answer is
constant. Thus even branching on the entire reading can be forced
to leave a residue class after each query. -/
theorem adversary {k : ℕ} (hk : k ≤ n) {d : ℕ} (q : Query d) (r l : ℕ)
    (bound : l+d ≤ k) :
    ∃ s, s ≡ r [MOD 2^l] ∧ ∀ a, a ≡ s [MOD 2^(l+d)] → C.run k a q = C.run k s q := by
  induction q generalizing r l with
  | out x => exact ⟨r,Nat.ModEq.refl _,fun _ _ => rfl⟩
  | @ask d i f ih =>
    obtain ⟨t,base,miss⟩ : ∃ t, t ≡ r [MOD 2^l] ∧ ¬ 2^(l+1) ∣ t+i+1 := by
      by_cases hit : 2^(l+1) ∣ r+i+1
      · refine ⟨r+2^l,by simp [Nat.ModEq],fun h => different r l ?_⟩
        exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl i)
          (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
            ((Nat.modEq_zero_iff_dvd.mpr hit).trans (Nat.modEq_zero_iff_dvd.mpr h).symm))
      exact ⟨r,Nat.ModEq.refl _,hit⟩
    have p : l+1 ≤ k := by omega
    have constant (a : ℕ) (h : a ≡ t [MOD 2^(l+1)]) : C.probe k a i = C.probe k t i := by
      have lt := mt (C.probe_iff (p.trans hk) le_rfl t i).mp miss
      have eq := C.probe_congr (p.trans hk) h i
      rw [← C.truncate p] at lt
      rw [← C.truncate p, ← C.truncate p t] at eq
      omega
    obtain ⟨s,st,rest⟩ := ih (C.probe k t i) t (l+1) (by omega)
    rw [show l+(d+1) = l+1+d by omega]
    refine ⟨s,(st.of_dvd (Nat.pow_dvd_pow _ (by omega))).trans base,?_⟩
    intro a h
    have at' := (h.of_dvd (Nat.pow_dvd_pow 2 (show l+1 ≤ l+1+d by omega))).trans st
    rw [run,run,constant a at',constant s st]
    exact rest a h

theorem adaptive_iff {k : ℕ} (hk : k ≤ n) (d : ℕ) :
    (∃ q : Query d, ∀ a, C.run k a q = a % 2^k) ↔ k ≤ d := by
  constructor
  · rintro ⟨q,h⟩
    by_contra! lt
    obtain ⟨s,_,same⟩ := C.adversary hk q 0 0 (by omega)
    rw [zero_add] at same
    have eq : s+2^d ≡ s [MOD 2^k] := by
      have e := same (s+2^d) (by simp [Nat.ModEq])
      rwa [h,h] at e
    exact different s d (eq.symm.of_dvd (Nat.pow_dvd_pow _ lt))
  · intro h
    induction d, h using Nat.le_induction with
    | base =>
      refine ⟨recover 0 0 k,fun a => ?_⟩
      simpa using C.recover_correct hk a (l:=0) (r:=0) (d:=k) (by simp [Nat.mod_one]) (by omega)
    | succ d _ ih =>
      obtain ⟨q,e⟩ := ih
      exact ⟨.ask 0 (fun _ => q),fun a => by rw [run,e]⟩

end CriticalCycle

theorem A4.adaptive (d : ℕ) :
    (∃ q : Query d, ∀ a, A4.cycle.run 4 a q = a % 16) ↔ 4 ≤ d :=
  A4.cycle.adaptive_iff le_rfl d

end LogicUnity.CrossRepo.Seed
