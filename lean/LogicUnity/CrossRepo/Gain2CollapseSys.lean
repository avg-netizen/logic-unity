import Mathlib

/-! An abstract Buchholz-style collapsing system with closure-set ("hull") bookkeeping
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §1).

`Om s` are the levels `Ω_s` (`s ≥ 1` uncountable in the intended model, each closed under
`+` and `ω^·`). `psi v α I` is a collapse at level `v` of the argument `α` above the
parameter `I`, with values in `[Ω_v, Ω_(v+1))` when `I < Ω_(v+1)`. `Hull v α γ` is the
closure set `C_v(α)` of Buchholz, relativized to the initial segment `γ`: it contains every
ordinal below `γ`, every `Ω_k`, and is closed under `+`, `·`, `ω^·` and every collapse
`psi w ξ η` whose argument `ξ` is generated and below `α`. The defining property of a
collapse is `psi_closed`: the hull at the collapse's own value meets `Ω_(v+1)` inside that
value. `psi` is only *non-strictly* monotone in `α`; strict growth holds only on generated
arguments (`absorb`). This is what lets a collapse map arguments `≥ Ω_(v+2)` below
`Ω_(v+1)` (A-R1041's remark).

The existence of such a system (the usual cardinality argument, with `Ω_s = ℵ_s`) is
**not** proved here; it is the stated structural input `CollapseExists`. -/
namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal

abbrev O := Ordinal.{0}

structure CollapseSys where
  Om : ℕ → O
  Om_strictMono : StrictMono Om
  Om_add : ∀ s (x y : O), x < Om (s+1) → y < Om (s+1) → x + y < Om (s+1)
  Om_opow : ∀ s (x : O), x < Om (s+1) → ω ^ x < Om (s+1)
  psi : ℕ → O → O → O
  Hull : ℕ → O → O → Set O
  hull_base : ∀ {v α γ x}, x < γ → x ∈ Hull v α γ
  hull_om : ∀ {v α γ} k, Om k ∈ Hull v α γ
  hull_add : ∀ {v α γ x y}, x ∈ Hull v α γ → y ∈ Hull v α γ → x + y ∈ Hull v α γ
  hull_mul : ∀ {v α γ x y}, x ∈ Hull v α γ → y ∈ Hull v α γ → x * y ∈ Hull v α γ
  hull_opow : ∀ {v α γ x}, x ∈ Hull v α γ → ω ^ x ∈ Hull v α γ
  hull_psi : ∀ {v α γ} w {ξ η}, ξ < α → ξ ∈ Hull v α γ → η ∈ Hull v α γ →
    psi w ξ η ∈ Hull v α γ
  psi_closed : ∀ {v α I x}, x ∈ Hull v α (psi v α I) → x < Om (v+1) → x < psi v α I
  psi_ge : ∀ v α I, Om v ≤ psi v α I
  psi_gt : ∀ v α I, I < psi v α I
  psi_lt : ∀ {v α I}, I < Om (v+1) → psi v α I < Om (v+1)
  psi_mono : ∀ {v α α' I I'}, α ≤ α' → I ≤ I' → psi v α I ≤ psi v α' I'

/-- **The structural input.** A collapsing system exists. CONJECTURE in this repository
(standard: Buchholz 1986 / Rathjen; `Ω_s = (ℵ_s).ord`, hull = closure of `Iio γ ∪ {Ω_k}`
under countably many finitary operations, `psi v α I` = least `γ ≥ Ω_v`, `γ > I`, with
`Hull v α γ ∩ Ω_(v+1) ⊆ γ`, defined by recursion on `α`). -/
def CollapseExists : Prop := Nonempty CollapseSys

namespace CollapseSys
variable (S : CollapseSys)

theorem Om_lt_succ (s : ℕ) : S.Om s < S.Om (s+1) := S.Om_strictMono (Nat.lt_succ_self s)

theorem Om_mono {s t : ℕ} (h : s ≤ t) : S.Om s ≤ S.Om t := S.Om_strictMono.monotone h

theorem Om_pos (s : ℕ) : 0 < S.Om (s+1) :=
  lt_of_le_of_lt (zero_le) (S.Om_lt_succ s)

theorem one_lt_Om (s : ℕ) : 1 < S.Om (s+1) := by
  have h0 := S.Om_pos s
  have := S.Om_opow s 0 h0
  rw [opow_zero] at this
  exact this

/-- `Ω_v` lies strictly below every collapse at level `v`. -/
theorem Om_lt_psi (v : ℕ) (α I : O) : S.Om v < S.psi v α I :=
  S.psi_closed (S.hull_om v) (S.Om_lt_succ v)

/-- Values of collapses are closed under `+`. -/
theorem psi_add {α I x y : O} {v : ℕ} (hI : I < S.Om (v+1)) (hx : x < S.psi v α I)
    (hy : y < S.psi v α I) : x + y < S.psi v α I := by
  have hlt := S.psi_lt (α := α) hI
  exact S.psi_closed (S.hull_add (S.hull_base hx) (S.hull_base hy))
    (S.Om_add v _ _ (hx.trans hlt) (hy.trans hlt))

/-- Values of collapses are closed under `ω^·`. -/
theorem psi_opow {α I x : O} {v : ℕ} (hI : I < S.Om (v+1)) (hx : x < S.psi v α I) :
    ω ^ x < S.psi v α I := by
  have hlt := S.psi_lt (α := α) hI
  exact S.psi_closed (S.hull_opow (S.hull_base hx)) (S.Om_opow v _ (hx.trans hlt))

/-- A collapse at a lower level lies below every collapse at a higher level. -/
theorem psi_lt_psi_of_lt {v w : ℕ} (h : v < w) {α β I J : O} (hI : I < S.Om (v+1)) :
    S.psi v α I < S.psi w β J :=
  lt_of_lt_of_le (S.psi_lt hI) ((S.Om_mono h).trans (S.psi_ge w β J))

/-- **Absorption.** A generated smaller argument collapses below, with any parameter below
the value. -/
theorem absorb {v : ℕ} {ξ α I η : O} (hI : I < S.Om (v+1)) (hξ : ξ < α)
    (hg : ξ ∈ S.Hull v α (S.psi v α I)) (hη : η < S.psi v α I) :
    S.psi v ξ η < S.psi v α I := by
  have hlt := S.psi_lt (α := α) hI
  exact S.psi_closed (S.hull_psi v hξ hg (S.hull_base hη)) (S.psi_lt (hη.trans hlt))

/-- **Iterated absorption** (the core of `unitLeaf`): iterating a collapse at a generated
smaller argument from the parameter stays below. -/
theorem iterate_absorb {v : ℕ} {ξ α I : O} (hI : I < S.Om (v+1)) (hξ : ξ < α)
    (hg : ξ ∈ S.Hull v α (S.psi v α I)) :
    ∀ m : ℕ, (S.psi v ξ)^[m] I < S.psi v α I
  | 0 => S.psi_gt v α I
  | m+1 => by
    rw [Function.iterate_succ_apply']
    exact S.absorb hI hξ hg (iterate_absorb hI hξ hg m)

/-- The level of an ordinal: the least `v` with `x < Ω_(v+1)` (0 if none). -/
noncomputable def lev (x : O) : ℕ := by
  classical
  exact if h : ∃ v, x < S.Om (v+1) then Nat.find h else 0

theorem lt_Om_lev {x : O} (h : ∃ v, x < S.Om (v+1)) : x < S.Om (S.lev x + 1) := by
  classical
  unfold lev; rw [dif_pos h]; exact Nat.find_spec h

theorem lev_le {x : O} {v : ℕ} (h : x < S.Om (v+1)) : S.lev x ≤ v := by
  classical
  have h' : ∃ v, x < S.Om (v+1) := ⟨v,h⟩
  unfold lev; rw [dif_pos h']; exact Nat.find_min' h' h

theorem lev_mono {x y : O} (hxy : x ≤ y) (hy : ∃ v, y < S.Om (v+1)) : S.lev x ≤ S.lev y :=
  S.lev_le (lt_of_le_of_lt hxy (S.lt_Om_lev hy))

end CollapseSys
end LogicUnity.CrossRepo.Gain2Collapse
