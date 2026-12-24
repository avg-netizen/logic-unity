import LogicUnity.CrossRepo.RoadWeakBaseGtzAri
/-! Second reading of `RoadWeakBaseGtzAri`: does `Ar` say "no set variable, free or bound"? -/
set_option autoImplicit false
namespace AudAri
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Uni
universe u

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

/-- The same numbers with other sets. -/
abbrev sw (𝔐 : Model.{u}) (S : Set (Set 𝔐.N)) : Model.{u} := { 𝔐 with sets := S }
theorem num_sat {𝔐 : Model.{u}} (S : Set (Set 𝔐.N)) {k l : ℕ} : ∀ {n : ℕ} (φ : Num n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) (W : Fin l → S),
    Sat (𝔐 := 𝔐) (φ.toFml (k := k)) v V ↔ Sat (𝔐 := sw 𝔐 S) (φ.toFml (k := l)) v W
  | _, .eq s t, v, V, W => by
      have e (t : Syn.Tm _) : (Syn.Tm.val (𝔐 := 𝔐) v t : 𝔐.N) = Syn.Tm.val (𝔐 := sw 𝔐 S) v t := by
        induction t with
        | var => rfl
        | zero => rfl
        | one => rfl
        | add a b x y => exact congrArg₂ (· + ·) x y
        | mul a b x y => exact congrArg₂ (· * ·) x y
      exact iff_of_eq (congrArg₂ (· = ·) (e s) (e t))
  | _, .lt s t, v, V, W => by
      have e (t : Syn.Tm _) : (Syn.Tm.val (𝔐 := 𝔐) v t : 𝔐.N) = Syn.Tm.val (𝔐 := sw 𝔐 S) v t := by
        induction t with
        | var => rfl
        | zero => rfl
        | one => rfl
        | add a b x y => exact congrArg₂ (· + ·) x y
        | mul a b x y => exact congrArg₂ (· * ·) x y
      exact iff_of_eq (congrArg₂ (· < ·) (e s) (e t))
  | _, .not φ, v, V, W => not_congr (num_sat S φ v V W)
  | _, .and φ ψ, v, V, W => and_congr (num_sat S φ v V W) (num_sat S ψ v V W)
  | _, .all φ, v, V, W => forall_congr' fun x => num_sat S φ _ V W

/-- **`patArSent` is a sentence of number theory**, and its truth does not depend on the sets of the structure. -/
theorem pat_num : ∃ ψ : Num 0, patArSent = ψ.toFml := (ar_iff _).mp ar_pat
theorem pat_sets (𝔐 : Model.{u}) (S : Set (Set 𝔐.N)) : Syn.Tru 𝔐 patArSent ↔ Syn.Tru (sw 𝔐 S) patArSent := by
  obtain ⟨ψ, e⟩ := pat_num
  rw [e]; exact num_sat S ψ _ _ _
/-- Both sentences say the same, in the same words. -/
example (𝔐 : Model.{0}) [RCA0 𝔐] : (Syn.Tru 𝔐 patSent ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0) ∧ (Syn.Tru 𝔐 patArSent ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0) := ⟨tru_patSent 𝔐, tru_patArSent 𝔐⟩
/-- `pat_ar_prv` unfolded: a derivation from finitely many axioms of RCA₀; no hypothesis. -/
example : ∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (patSent ⟺ patArSent) := pat_ar_prv
/-- So it holds in models of every universe. -/
example (𝔐 : Model.{u}) (h : RCA0 𝔐) : Syn.Tru 𝔐 patSent ↔ Syn.Tru 𝔐 patArSent := sat_iff.mp (pat_ar_prv.sound 𝔐 (rca_iff.mpr h))
end AudAri
#print axioms AudAri.pat_num
#print axioms AudAri.pat_sets
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.pat_ar_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ar_pat
