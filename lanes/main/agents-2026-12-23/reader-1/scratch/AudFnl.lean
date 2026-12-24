import LogicUnity.CrossRepo.RoadWeakBaseFnlStd
/-! Second reading of `RoadWeakBaseFnl*`: the sentence as a formula of number theory, its meaning, the slow descent and the example of the page. -/
set_option autoImplicit false
namespace AudFnl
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



theorem flm_num : ∃ ψ : Num 0, Fnl.flmArSent = ψ.toFml := (ar_iff _).mp Fnl.ar_flm
theorem imp_num : (∃ ψ : Num 0, (Fnl.flmArSent ⟹ patArSent) = ψ.toFml) ∧ (∃ ψ : Num 0, (Fnl.flmArSent ⟹ Fnf.paArSent) = ψ.toFml) ∧ ∃ ψ : Num 0, (Fnf.ffmArSent ⟹ Fnl.flmArSent) = ψ.toFml :=
  ⟨(ar_iff _).mp Fnl.ar_impFl.1, (ar_iff _).mp Fnl.ar_impFl.2.1, (ar_iff _).mp Fnl.ar_impFl.2.2⟩
/-- What the sentence says, with "recognized" and "covered" unfolded. -/
theorem flm_unf (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 Fnl.flmArSent ↔ ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N,
    (∀ i, i < n → Ls (ent s i) ∧ prs (ent s i) ≠ 0 ∧ leng (ent s i) ≤ k + i) →
    ∃ i j, i < j ∧ j < n ∧ (prs (ent s i) ≠ 0 ∧ prs (ent s j) ≠ 0 ∧ Emb (sh (srcT (ent s i))) (sh (srcT (ent s j)))) := by
  rw [Fnl.tru_flmArSent]; rfl
theorem closed : Prv RCA (Fnl.flmArSent ⟹ patArSent) ∧ Prv RCA (Fnl.flmArSent ⟹ Fnf.paArSent) ∧ Prv RCA (Fnf.ffmArSent ⟹ Fnl.flmArSent) ∧ Syn.Tru standard Fnl.flmArSent :=
  ⟨Fnl.flmAr_patAr_prv, Fnl.flmAr_paAr_prv, Fnl.ffmAr_flmAr_prv, Fnl.flmArSent_nat⟩
/-- The two controls of the statement: n = 0 and n = 1 never work for k = 8, since a sequence of one tape has no pair. -/
theorem one_not : ∃ f : ℕ → _, (∀ i, i < 1 → LogicUnity.CrossRepo.RoadFiniteProof.Reduce.Recognized (f i) ∧ (f i).length ≤ 8 + i) ∧ ¬ ∃ i j, i < j ∧ j < 1 ∧ LogicUnity.CrossRepo.RoadFiniteProof.Reduce.Covers (f i) (f j) :=
  ⟨fun _ => Fnl.smallT, fun i _ => ⟨Fnl.ex_rec.1, Fnl.ex_rows.1.le.trans (Nat.le_add_right _ _)⟩, fun ⟨i, j, a, b, _⟩ => by omega⟩
#check @Fnl.slow
#check @Fnl.flm_tapes
#check @Fnl.cN_sf
#check @Fnl.lw_sf
#eval Fnl.smallT
#eval Fnl.bigT
#eval Fnl.bigT.length
#print axioms flm_num
#print axioms imp_num
#print axioms flm_unf
#print axioms closed
#print axioms one_not
#print axioms Fnl.slow
#print axioms Fnl.pat_of_flm
#print axioms Fnl.flm_tapes
#print axioms Fnl.ex_two
end AudFnl
