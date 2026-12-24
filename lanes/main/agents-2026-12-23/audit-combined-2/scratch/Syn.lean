import LogicUnity.CrossRepo.RoadWeakBaseModel

/-! Audit, scratch: the predicates `Sig0` are exactly those given by bounded formulas (syntax) with parameters. -/

namespace AuditTwo
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase
universe u
variable (𝔐 : Model.{u})

inductive Tm (n : ℕ) | var (i : Fin n) | par (a : 𝔐.N) | add (s t : Tm n) | mul (s t : Tm n)
inductive Fm : ℕ → Type u
  | eq {n} (s t : Tm 𝔐 n) : Fm n
  | lt {n} (s t : Tm 𝔐 n) : Fm n
  | mem {n} (t : Tm 𝔐 n) (X : 𝔐.sets) : Fm n
  | not {n} (φ : Fm n) : Fm n
  | and {n} (φ ψ : Fm n) : Fm n
  | ball {n} (t : Tm 𝔐 n) (φ : Fm (n+1)) : Fm n
variable {𝔐}
def Tm.val {n} : Tm 𝔐 n → (Fin n → 𝔐.N) → 𝔐.N
  | .var i, v => v i
  | .par a, _ => a
  | .add s t, v => s.val v + t.val v
  | .mul s t, v => s.val v * t.val v
def Fm.holds : ∀ {n}, Fm 𝔐 n → (Fin n → 𝔐.N) → Prop
  | _, .eq s t, v => s.val v = t.val v
  | _, .lt s t, v => s.val v < t.val v
  | _, .mem t X, v => t.val v ∈ X.1
  | _, .not φ, v => ¬ φ.holds v
  | _, .and φ ψ, v => φ.holds v ∧ ψ.holds v
  | _, .ball t φ, v => ∀ x, x < t.val v → φ.holds (Fin.cons x v)

theorem tm_iff {n} (f : (Fin n → 𝔐.N) → 𝔐.N) : TermFn 𝔐 f ↔ ∃ t : Tm 𝔐 n, t.val = f := by
  constructor
  · intro h
    induction h with
    | var i => exact ⟨.var i, rfl⟩
    | const a => exact ⟨.par a, rfl⟩
    | add _ _ h k => obtain ⟨s, rfl⟩ := h; obtain ⟨t, rfl⟩ := k; exact ⟨.add s t, rfl⟩
    | mul _ _ h k => obtain ⟨s, rfl⟩ := h; obtain ⟨t, rfl⟩ := k; exact ⟨.mul s t, rfl⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | var i => exact .var i
    | par a => exact .const a
    | add s t h k => exact .add h k
    | mul s t h k => exact .mul h k

theorem fm_iff {n} (P : (Fin n → 𝔐.N) → Prop) : Sig0 𝔐 P ↔ ∃ φ : Fm 𝔐 n, φ.holds = P := by
  constructor
  · intro h
    induction h with
    | eq h k => obtain ⟨s, rfl⟩ := (tm_iff _).mp h; obtain ⟨t, rfl⟩ := (tm_iff _).mp k; exact ⟨.eq s t, rfl⟩
    | lt h k => obtain ⟨s, rfl⟩ := (tm_iff _).mp h; obtain ⟨t, rfl⟩ := (tm_iff _).mp k; exact ⟨.lt s t, rfl⟩
    | mem hX h => obtain ⟨t, rfl⟩ := (tm_iff _).mp h; exact ⟨.mem t ⟨_, hX⟩, rfl⟩
    | not _ h => obtain ⟨φ, rfl⟩ := h; exact ⟨.not φ, rfl⟩
    | and _ _ h k => obtain ⟨φ, rfl⟩ := h; obtain ⟨ψ, rfl⟩ := k; exact ⟨.and φ ψ, rfl⟩
    | ball h _ k => obtain ⟨t, rfl⟩ := (tm_iff _).mp h; obtain ⟨φ, rfl⟩ := k; exact ⟨.ball t φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    induction φ with
    | eq s t => exact .eq ((tm_iff _).mpr ⟨s, rfl⟩) ((tm_iff _).mpr ⟨t, rfl⟩)
    | lt s t => exact .lt ((tm_iff _).mpr ⟨s, rfl⟩) ((tm_iff _).mpr ⟨t, rfl⟩)
    | mem t X => exact .mem X.2 ((tm_iff _).mpr ⟨t, rfl⟩)
    | not φ h => exact .not h
    | and φ ψ h k => exact .and h k
    | ball t φ h => exact .ball ((tm_iff _).mpr ⟨t, rfl⟩) h
end AuditTwo
#print axioms AuditTwo.fm_iff
