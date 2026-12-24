import LogicUnity.CrossRepo.RoadWeakBaseFnfPa
/-! Second reading of `RoadWeakBaseFnfPa`: what `paArSent` says, and that it is a formula of number theory. -/
set_option autoImplicit false
namespace AudPa
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Uni RCA0

/-- The formulas of pure number theory, as a type of their own: no clause for sets. -/
inductive Num : ℕ → Type
  | eq {n : ℕ} (s t : Syn.Tm n) : Num n
  | lt {n : ℕ} (s t : Syn.Tm n) : Num n
  | not {n : ℕ} (φ : Num n) : Num n
  | and {n : ℕ} (φ ψ : Num n) : Num n
  | all {n : ℕ} (φ : Num (n+1)) : Num n
def Num.toFml {k : ℕ} : {n : ℕ} → Num n → Fml Syn.Tm n k
  | _, .eq s t => .eq s t
  | _, .lt s t => .lt s t
  | _, .not φ => .not φ.toFml
  | _, .and φ ψ => .and φ.toFml ψ.toFml
  | _, .all φ => .all φ.toFml
theorem ar_num {k : ℕ} : ∀ {n : ℕ} (φ : Num n), Ar (φ.toFml (k := k)) = true
  | _, .eq _ _ => rfl
  | _, .lt _ _ => rfl
  | _, .not φ => ar_num φ
  | _, .and φ ψ => Bool.and_eq_true_iff.mpr ⟨ar_num φ, ar_num ψ⟩
  | _, .all φ => ar_num φ
/-- **`Ar` holds exactly for the formulas of number theory.** -/
theorem ar_iff : ∀ {n k : ℕ} (φ : Fml Syn.Tm n k), Ar φ = true ↔ ∃ ψ : Num n, φ = ψ.toFml
  | _, _, .eq s t => ⟨fun _ => ⟨.eq s t, rfl⟩, fun _ => rfl⟩
  | _, _, .lt s t => ⟨fun _ => ⟨.lt s t, rfl⟩, fun _ => rfl⟩
  | _, _, .mem t X => ⟨fun h => by simp [Ar] at h, fun ⟨ψ, h⟩ => by cases ψ <;> simp [Num.toFml] at h⟩
  | _, _, .not φ => ⟨fun h => by obtain ⟨ψ, e⟩ := (ar_iff φ).mp h; exact ⟨.not ψ, by rw [e]; rfl⟩, fun ⟨ψ, h⟩ => h ▸ ar_num ψ⟩
  | _, _, .and φ χ => ⟨fun h => by
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ψ, e⟩ := (ar_iff φ).mp a; obtain ⟨ψ', e'⟩ := (ar_iff χ).mp b; exact ⟨.and ψ ψ', by rw [e, e']; rfl⟩, fun ⟨ψ, h⟩ => h ▸ ar_num ψ⟩
  | _, _, .all φ => ⟨fun h => by obtain ⟨ψ, e⟩ := (ar_iff φ).mp h; exact ⟨.all ψ, by rw [e]; rfl⟩, fun ⟨ψ, h⟩ => h ▸ ar_num ψ⟩
  | _, _, .allS φ => ⟨fun h => by simp [Ar] at h, fun ⟨ψ, h⟩ => by cases ψ <;> simp [Num.toFml] at h⟩



theorem pa_num : ∃ ψ : Num 0, Fnf.paArSent = ψ.toFml := (ar_iff _).mp Fnf.ar_pa
theorem imp_num : ∃ ψ : Num 0, (Fnf.ffmArSent ⟹ Fnf.paArSent) = ψ.toFml := (ar_iff _).mp Fnf.ar_impPa
/-- The same truth as `paSent`, in every model. -/
theorem same (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 Fnf.paArSent ↔ Syn.Tru 𝔐 Hil.paSent := (Fnf.tru_paArSent 𝔐).trans (Hil.tru_paSent 𝔐).symm
theorem closed : Prv RCA (Hil.paSent ⟺ Fnf.paArSent) ∧ Prv RCA (Fnf.ffmArSent ⟹ Fnf.paArSent) ∧ Prv RCA (Uni.ndSent ⟹ Fnf.paArSent) ∧ Syn.Tru standard Fnf.paArSent :=
  ⟨Fnf.pa_ar_prv, Fnf.ffmAr_paAr_prv, Fnf.nd_paAr_prv, Fnf.paArSent_nat⟩
#print axioms pa_num
#print axioms imp_num
#print axioms same
#print axioms closed
end AudPa
