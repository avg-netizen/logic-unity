import LogicUnity.CrossRepo.Gain2TowerBlind
import LogicUnity.CrossRepo.Gain2RelativeReader

/-! The tower data of `Gain2RelativeReader` are A-R1041's (`Gain2TowerBlind`), by `rfl`
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-RELATIVE-draft.md`). -/
namespace LogicUnity.CrossRepo.Gain2RelativeBridge
open LogicUnity.CrossRepo

theorem T_eq : Gain2Relative.T = Gain2TowerBlind.T := rfl
theorem B_eq : Gain2Relative.B = Gain2TowerBlind.B := rfl
theorem Z_eq : Gain2Relative.Z = Gain2TowerBlind.Z := rfl
theorem Sc_eq : Gain2Relative.Sc = Gain2TowerBlind.Sc := rfl
theorem μ_eq : Gain2Relative.μ = Gain2TowerBlind.μ := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih =>
    funext N
    change Gain2Relative.μ r _ = Gain2TowerBlind.μ r _
    rw [ih, Sc_eq, Z_eq]

theorem dg_eq (r : ℕ) : @Gain2Relative.dg r = @Gain2TowerBlind.dg r := by
  funext e
  induction e with
  | zero => rfl
  | succ e ih =>
    funext h
    change (fun a => Gain2Relative.dg e (fun y => h y a)) =
      (fun a => Gain2TowerBlind.dg e (fun y => h y a))
    rw [ih]

theorem DAt_eq : Gain2Relative.DAt = Gain2TowerBlind.DAt := by
  unfold Gain2Relative.DAt Gain2TowerBlind.DAt
  rw [dg_eq, μ_eq]

/-- `readAll`'s one-level case is A-R1041's `dg`, one base down. -/
theorem readAll_dg (k : ℕ) (φ : Gain2TowerBlind.T k → Gain2TowerBlind.T (k+1)) (e : ℕ) :
    Gain2Relative.readAll k 0 0 φ e = Gain2TowerBlind.dg (e+1) (fun y => φ y e) := by
  rw [Gain2Relative.readAll_zero, dg_eq]

end LogicUnity.CrossRepo.Gain2RelativeBridge
