import LogicUnity.CrossRepo.WindowEnumerated

/-! A fully computable supplier with a genuinely infinite exact cut rank.
The proof uses the coverage of all natural codes, not a large finite run. -/
namespace LogicUnity.CrossRepo.Window.Enumerated

open Ordinal
open scoped Ordinal

/-- Put a top code in the initial window, then enumerate natural codes
below it. The fixed code at width zero has rank omega. -/
def omegaAtlas : Atlas (WithTop ℕ) := ofEnumeration {⊤} fun n => ↑n

noncomputable def omegaValue : WithTop ℕ ↪o Ordinal.{0} where
  toFun := WithTop.recTopCoe ω fun n => ↑n
  inj' := by
    intro x y eq
    induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe
    · rfl
    · exact ((natCast_lt_omega0 _).ne eq.symm).elim
    · exact ((natCast_lt_omega0 _).ne eq).elim
    · rename_i a b
      change (a : Ordinal.{0}) = b at eq
      exact congrArg WithTop.some (by exact_mod_cast eq : a = b)
  map_rel_iff' := by
    intro x y
    induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe
    · change (ω : Ordinal.{0}) ≤ ω ↔ (⊤ : WithTop ℕ) ≤ ⊤
      simp
    · rename_i n
      change (ω : Ordinal.{0}) ≤ n ↔ (⊤ : WithTop ℕ) ≤ (n : WithTop ℕ)
      simp [(natCast_lt_omega0 n).not_ge]
    · rename_i n
      change (n : Ordinal.{0}) ≤ ω ↔ (n : WithTop ℕ) ≤ ⊤
      exact ⟨fun _ => le_top, fun _ => (natCast_lt_omega0 _).le⟩
    · rename_i a b
      change (a : Ordinal.{0}) ≤ b ↔ (a : WithTop ℕ) ≤ (b : WithTop ℕ)
      simp

theorem omega_read0 : omegaAtlas.read 0 ⟨0,by decide⟩ = ⊤ :=
  Finset.mem_singleton.mp (omegaAtlas.read_mem 0 ⟨0,by decide⟩)

theorem omega_start_rank :
    omegaAtlas.machine.Rank (.cut 0 0) (ω : Ordinal.{0}) := by
  let i : Fin (omegaAtlas.size 0) := ⟨0,by decide⟩
  have e : omegaValue (omegaAtlas.read 0 i) = ω := by rw [omega_read0]; rfl
  have r : omegaAtlas.machine.Rank (.cut 0 i) (omegaValue (omegaAtlas.read 0 i)) := by
    apply Atlas.rank_of_enum_cover
    intro b hb
    change b < omegaValue (omegaAtlas.read 0 i) at hb
    rw [e] at hb
    obtain ⟨n,rfl⟩ := lt_omega0.1 hb
    exact ⟨(n : WithTop ℕ), Or.inr ⟨n,rfl⟩, rfl⟩
  rwa [e] at r

-- Position computation is executable, even where the rank is infinite.
/-- info: 5 -/
#guard_msgs in
#eval omegaAtlas.machine.lift 0 0 5

/-- info: 1 -/
#guard_msgs in
#eval omegaAtlas.machine.lift 3 1 4

end LogicUnity.CrossRepo.Window.Enumerated
