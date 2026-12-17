import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnNodeFaithfulUnitFree
import LogicUnity.CrossRepo.RnFirstPairWitnessBase
import R1Calculator.Correctness

/-!
# Carlson (1999) Global Pure-`R₁` Arithmetic Characterization on `Ord`, Closed-Form `κ`-Enumeration, and Computable `(ε₀ · ω, <, ≤₁)`

Formalizes unconditionally in Lean 4 Timothy J. Carlson (1999),
*Ordinal Arithmetic and `Σ₁`-Elementarity* (§§2–3), against both
`OriginalProblems.Patterns.presents (· ≤ 1) false` and `R1Calculator.PureR1.R1`:

1. **Global Carlson depth `carlsonD : Ordinal → WithTop Ordinal` (Def. 2.3 & Lemma 2.4):**
   `carlsonD 0 = 0`, `carlsonD (α + 1) = 0`, `carlsonD (ε₀ * ν) = ⊤` (`0 < ν`),
   `carlsonD (α + β) = carlsonD β` (`0 < β`), and below `ε₀` agreement with
   `R1Calculator.endpointNF` (`a.repr + carlsonDFin a.repr = (endpointNF a).repr`).
2. **Shift isomorphism above unbounded `R₁` points & `ε₀ · η ≤₁ ∞` (Lemmas 2.9, 2.10, 2.15, 2.20):**
   `shift_iso_of_unbounded`, `unbounded_add_eps0`, and `epsilon_mul_unbounded`
   (`∀ η > 0, ∀ β ≥ ε₀ * η, PureR1.R1 (ε₀ * η) β`).
3. **Global Theorem 2.5 on all of `Ord`:**
   `global_pureR1_iff` and `global_presents_r1_iff`:
   `rows 1 α β ↔ α ≤ β ∧ (carlsonD α = ⊤ ∨ β ≤ α + carlsonDFin α)`.
4. **Complete pure-`R₁` `κ`-enumeration arithmetic on `ε₀` (Lemmas 2.7, 2.21(1–3), 2.22, Claim):**
   `kappaR1_isKappaIndex`, `kappaR1_succ`, `kappaR1_opow` (`κ_{ω^α} = ω^α`),
   `carlsonDFin_kappaR1_add`, `kappaR1_add`, `carlsonDFin_kappaR1_eq_logend`, `carlsonDFin_kappaR1_lt`.
5. **Carlson §3 computable structure `(ε₀ · ω, <, ≤₁)`:**
   `EpsMulNote`, `epsMulNote_ltBool_iff`, `epsMulNote_leBool_iff`, `epsMulNote_surj`,
   `epsMulNote_r1Check_iff`, and `by decide` checks below and above `ε₀`.
-/

namespace LogicUnity.CrossRepo.RnCarlson1999GlobalR1

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open R1Calculator R1Calculator.PureR1 R1Calculator.OrderedForest
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnNodeFaithfulUnitFree
open LogicUnity.CrossRepo.RnFirstPairWitness
open LogicUnity.CrossRepo.RnEpsilonLowerBound
open LogicUnity.CrossRepo.RnLowChains
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 0. Basic ordinal arithmetic helpers for `ε₀` -/

theorem eps0_pos : (0 : O) < ε₀ := Ordinal.epsilon_pos 0

theorem eps0_ne_zero : (ε₀ : O) ≠ 0 := eps0_pos.ne'

theorem eps0_add_principal : IsPrincipal (· + ·) (ε₀ : O) := by
  have h : (ω : O) ^ (ε₀ : O) = ε₀ := Ordinal.omega0_opow_epsilon 0
  rw [← h]
  exact Ordinal.isPrincipal_add_omega0_opow ε₀

theorem mod_eps0_lt (α : O) : α % ε₀ < ε₀ :=
  Ordinal.mod_lt α eps0_ne_zero

theorem div_add_mod_eps0 (α : O) : ε₀ * (α / ε₀) + α % ε₀ = α :=
  Ordinal.div_add_mod α ε₀

theorem eps0_mul_add_div {ν μ : O} (hμ : μ < ε₀) : (ε₀ * ν + μ) / ε₀ = ν := by
  have h1 : (ε₀ * ν + μ) / ε₀ = ν + μ / ε₀ := Ordinal.mul_add_div ν eps0_ne_zero μ
  rw [h1, Ordinal.div_eq_zero_of_lt hμ, add_zero]

theorem eps0_mul_add_mod {ν μ : O} (hμ : μ < ε₀) : (ε₀ * ν + μ) % ε₀ = μ := by
  have h := Ordinal.div_add_mod (ε₀ * ν + μ) ε₀
  rw [eps0_mul_add_div hμ] at h
  exact add_left_cancel h

theorem one_add_eq_self_of_omega_le {x : O} (hx : ω ≤ x) : 1 + x = x := by
  rw [← Ordinal.add_sub_cancel_of_le hx, ← add_assoc, Ordinal.one_add_omega0]

theorem add_eps0_eq_of_lt {μ : O} (hμ : μ < ε₀) : μ + ε₀ = ε₀ := by
  refine le_antisymm ?_ le_add_self
  by_contra h
  have hlt : ε₀ < μ + ε₀ := lt_of_not_ge h
  have hsub : ε₀ - μ < ε₀ := by
    by_contra hge
    have hle : ε₀ ≤ ε₀ - μ := not_lt.1 hge
    have : μ + ε₀ ≤ μ + (ε₀ - μ) := add_le_add_right hle μ
    rw [Ordinal.add_sub_cancel_of_le hμ.le] at this
    exact hlt.not_ge this
  have hsum : μ + (ε₀ - μ) < ε₀ := eps0_add_principal hμ hsub
  rw [Ordinal.add_sub_cancel_of_le hμ.le] at hsum
  exact hsum.false

theorem add_eps0_mul_eq_of_lt {μ ν : O} (hμ : μ < ε₀) (hν : 0 < ν) :
    μ + ε₀ * ν = ε₀ * ν := by
  have h1 : (1 : O) ≤ ν := Order.one_le_iff_pos.2 hν
  rw [← Ordinal.add_sub_cancel_of_le h1, mul_add, mul_one, ← add_assoc, add_eps0_eq_of_lt hμ]

theorem add_eps0_mul_add_eq {μ ν r : O} (hμ : μ < ε₀) (hν : 0 < ν) :
    μ + (ε₀ * ν + r) = ε₀ * ν + r := by
  rw [← add_assoc, add_eps0_mul_eq_of_lt hμ hν]

/-! ### 1. Carlson's Global Depth Function `carlsonD` & `carlsonDFin` (Def. 2.3 & Lemma 2.4) -/

/-- Auxiliary finite depth on `[0, ε₀)` defined via `R1Calculator.principalSum ∘ lastExponent`. -/
noncomputable def carlsonDFinBelow (α : O) : O :=
  if h : α < ε₀ then
    (R1Calculator.principalSum (R1Calculator.lastExponent (exists_note_of_lt_epsilon h).choose.val)).repr
  else 0

/-- Finite part of Carlson's depth function `d(α)` (returns `0` when `ε₀ ∣ α` and `0 < α`). -/
noncomputable def carlsonDFin (α : O) : O :=
  carlsonDFinBelow (α % ε₀)

/-- Carlson (1999) Definition 2.3: global depth `d : Ordinal → WithTop Ordinal`
(`d(α) = ⊤` iff `α = ε₀ * ν` for some `ν > 0`). -/
noncomputable def carlsonD (α : O) : WithTop O :=
  if 0 < α ∧ α % ε₀ = 0 then ⊤ else (carlsonDFin α : WithTop O)

theorem carlsonDFinBelow_note (a : NONote) :
    carlsonDFinBelow a.repr = (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr := by
  have ha : a.repr < ε₀ := note_repr_lt_epsilon a.val
  unfold carlsonDFinBelow
  rw [dif_pos ha]
  set b := (exists_note_of_lt_epsilon ha).choose
  have hb : b.repr = a.repr := (exists_note_of_lt_epsilon ha).choose_spec
  have h1 := PureR1.endpoint_isGreatest b
  have h2 := PureR1.endpoint_isGreatest a
  rw [hb] at h1
  have heq : (endpointNF b).repr = (endpointNF a).repr := h1.unique h2
  haveI : ONote.NF b.val := b.property
  haveI : ONote.NF a.val := a.property
  haveI : ONote.NF (R1Calculator.principalSum (R1Calculator.lastExponent b.val)) :=
    principalSum_nf (lastExponent_nf b.property)
  haveI : ONote.NF (R1Calculator.principalSum (R1Calculator.lastExponent a.val)) :=
    principalSum_nf (lastExponent_nf a.property)
  have hsum_b : (endpointNF b).repr =
      b.repr + (R1Calculator.principalSum (R1Calculator.lastExponent b.val)).repr := by
    change (b.val + R1Calculator.principalSum (R1Calculator.lastExponent b.val)).repr = _
    exact ONote.repr_add _ _
  have hsum_a : (endpointNF a).repr =
      a.repr + (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr := by
    change (a.val + R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr = _
    exact ONote.repr_add _ _
  rw [hsum_b, hsum_a, hb] at heq
  exact add_left_cancel heq

theorem carlsonDFin_of_lt_eps0 {α : O} (hα : α < ε₀) :
    carlsonDFin α = carlsonDFinBelow α := by
  unfold carlsonDFin
  rw [Ordinal.mod_eq_of_lt hα]

theorem carlsonDFin_note (a : NONote) :
    carlsonDFin a.repr = (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr := by
  have ha : a.repr < ε₀ := note_repr_lt_epsilon a.val
  rw [carlsonDFin_of_lt_eps0 ha]
  exact carlsonDFinBelow_note a

theorem add_carlsonDFin_note (a : NONote) :
    a.repr + carlsonDFin a.repr = (endpointNF a).repr := by
  rw [carlsonDFin_note a]
  haveI : ONote.NF a.val := a.property
  haveI : ONote.NF (R1Calculator.principalSum (R1Calculator.lastExponent a.val)) :=
    principalSum_nf (lastExponent_nf a.property)
  change a.val.repr + (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr =
    (a.val + R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr
  exact (ONote.repr_add _ _).symm

theorem carlsonDFin_zero : carlsonDFin 0 = 0 := by
  let z : NONote := ⟨0, ONote.NF.zero⟩
  have hz : z.repr = 0 := rfl
  rw [← hz, carlsonDFin_note z]
  rfl

theorem carlsonD_zero : carlsonD 0 = 0 := by
  unfold carlsonD
  simp [carlsonDFin_zero]

theorem carlsonD_eq_top_iff (α : O) :
    carlsonD α = ⊤ ↔ ∃ ν : O, 0 < ν ∧ α = ε₀ * ν := by
  unfold carlsonD
  constructor
  · intro h
    by_cases hc : 0 < α ∧ α % ε₀ = 0
    · refine ⟨α / ε₀, ?_, ?_⟩
      · by_contra h0
        have hq : α / ε₀ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
        have hα := div_add_mod_eps0 α
        rw [hq, mul_zero, zero_add, hc.2] at hα
        exact hc.1.ne' hα.symm
      · have hα := div_add_mod_eps0 α
        rw [hc.2, add_zero] at hα
        exact hα.symm
    · rw [if_neg hc] at h
      exact absurd h (WithTop.coe_ne_top)
  · rintro ⟨ν, hν, rfl⟩
    have hpos : 0 < ε₀ * ν := mul_pos eps0_pos hν
    have hmod : (ε₀ * ν) % ε₀ = 0 := by
      have h := eps0_mul_add_mod (ν := ν) (μ := 0) eps0_pos
      simp only [add_zero] at h
      exact h
    rw [if_pos ⟨hpos, hmod⟩]

theorem carlsonD_eps0_mul {ν : O} (hν : 0 < ν) : carlsonD (ε₀ * ν) = ⊤ :=
  (carlsonD_eq_top_iff _).2 ⟨ν, hν, rfl⟩

theorem carlsonDFin_eps0_mul_add {ν μ : O} (hμ : μ < ε₀) :
    carlsonDFin (ε₀ * ν + μ) = carlsonDFin μ := by
  unfold carlsonDFin
  rw [eps0_mul_add_mod hμ, Ordinal.mod_eq_of_lt hμ]

theorem carlsonD_eps0_mul_add {ν μ : O} (hμ0 : 0 < μ) (hμ : μ < ε₀) :
    carlsonD (ε₀ * ν + μ) = (carlsonDFin μ : WithTop O) := by
  unfold carlsonD
  have hmod : (ε₀ * ν + μ) % ε₀ = μ := eps0_mul_add_mod hμ
  rw [if_neg (fun h => hμ0.ne' (hmod ▸ h.2)), carlsonDFin_eps0_mul_add hμ]

theorem carlsonDFin_of_nat (n : ℕ) : carlsonDFin (n : O) = 0 := by
  cases n with
  | zero => simp [carlsonDFin_zero]
  | succ k =>
    let a : NONote := ⟨ONote.ofNat (k + 1), ONote.nf_ofNat (k + 1)⟩
    have ha : a.repr = ((k + 1 : ℕ) : O) := ONote.repr_ofNat (k + 1)
    rw [← ha, carlsonDFin_note a]
    rfl

theorem carlsonDFin_lt_eps0 (α : O) : carlsonDFin α < ε₀ := by
  unfold carlsonDFin carlsonDFinBelow
  rw [dif_pos (mod_eps0_lt α)]
  exact note_repr_lt_epsilon _

private theorem addAux_ne_zero (e : ONote) (n : ℕ+) (b : ONote) : ONote.addAux e n b ≠ 0 := by
  cases b with
  | zero => simp [ONote.addAux]
  | oadd e' n' b' =>
    simp only [ONote.addAux]
    cases h : ONote.cmp e e' <;> simp

private theorem lastExponent_addAux_repr {e : ONote} (he : ONote.NF e) (n : ℕ+)
    {b : ONote} (hb_nf : ONote.NF b) (hb : b ≠ 0) :
    (R1Calculator.lastExponent (ONote.addAux e n b)).repr = (R1Calculator.lastExponent b).repr := by
  cases b with
  | zero => exact absurd rfl hb
  | oadd e' n' b' =>
    simp only [ONote.addAux]
    cases hcmp : ONote.cmp e e'
    · rfl
    · cases b' with
      | zero =>
        change e.repr = e'.repr
        haveI : ONote.NF e := he
        haveI : ONote.NF e' := hb_nf.fst
        have h := ONote.cmp_compares e e'
        rw [hcmp] at h
        exact congrArg ONote.repr h
      | oadd e₃ n₃ a₃ => rfl
    · rfl

private theorem lastExponent_add_repr : ∀ {a b : ONote}, ONote.NF a → ONote.NF b → b ≠ 0 →
    (R1Calculator.lastExponent (a + b)).repr = (R1Calculator.lastExponent b).repr
  | .zero, b, _, _, _ => by simp
  | .oadd e₁ n₁ a₁, .zero, _, _, hb => absurd rfl hb
  | .oadd e₁ n₁ a₁, .oadd e₂ n₂ a₂, ha, hb, _ => by
    haveI : ONote.NF a₁ := ha.snd
    haveI : ONote.NF (ONote.oadd e₂ n₂ a₂) := hb
    have hne : a₁ + ONote.oadd e₂ n₂ a₂ ≠ 0 := by
      cases a₁ with
      | zero => simp
      | oadd e₃ n₃ a₃ => exact addAux_ne_zero e₃ n₃ _
    have h1 := lastExponent_addAux_repr ha.fst n₁ (inferInstance : ONote.NF (a₁ + ONote.oadd e₂ n₂ a₂)) hne
    have h2 := lastExponent_add_repr ha.snd hb (by simp)
    exact h1.trans h2

theorem carlsonDFin_add_below {α β : O} (hα : α < ε₀) (hβ0 : 0 < β) (hβ : β < ε₀) :
    carlsonDFin (α + β) = carlsonDFin β := by
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hα
  obtain ⟨b, hb⟩ := exists_note_of_lt_epsilon hβ
  have hbne : b.val ≠ 0 := by
    intro h0
    have : β = 0 := by rw [← hb]; change b.val.repr = 0; rw [h0]; rfl
    exact hβ0.ne' this
  haveI : ONote.NF a.val := a.property
  haveI : ONote.NF b.val := b.property
  let ab : NONote := ⟨a.val + b.val, inferInstance⟩
  have hab : ab.repr = α + β := by
    change (a.val + b.val).repr = α + β
    rw [ONote.repr_add]
    exact congrArg₂ (· + ·) ha hb
  rw [← hab, ← hb, carlsonDFin_note ab, carlsonDFin_note b]
  have hle_eq : (R1Calculator.lastExponent ab.val).repr = (R1Calculator.lastExponent b.val).repr :=
    lastExponent_add_repr a.property b.property hbne
  have hnf1 : ONote.NF (R1Calculator.lastExponent ab.val) := lastExponent_nf ab.property
  have hnf2 : ONote.NF (R1Calculator.lastExponent b.val) := lastExponent_nf b.property
  exact le_antisymm
    ((principalSum_le_iff hnf1 hnf2).2 hle_eq.le)
    ((principalSum_le_iff hnf2 hnf1).2 hle_eq.symm.le)

/-- Carlson (1999) Lemma 2.4: `d(α + β) = d(β)` for all `α` and all `β > 0`. -/
theorem carlsonD_add (α : O) {β : O} (hβ : 0 < β) :
    carlsonD (α + β) = carlsonD β := by
  set ν₁ := α / ε₀
  set μ₁ := α % ε₀
  set ν₂ := β / ε₀
  set μ₂ := β % ε₀
  have hμ₁ : μ₁ < ε₀ := mod_eps0_lt α
  have hμ₂ : μ₂ < ε₀ := mod_eps0_lt β
  have hαeq : ε₀ * ν₁ + μ₁ = α := div_add_mod_eps0 α
  have hβeq : ε₀ * ν₂ + μ₂ = β := div_add_mod_eps0 β
  rw [← hαeq, ← hβeq]
  by_cases hν₂ : ν₂ = 0
  · rw [hν₂, mul_zero, zero_add] at hβeq ⊢
    have hμ₂pos : 0 < μ₂ := by rwa [hβeq]
    have hsum : μ₁ + μ₂ < ε₀ := eps0_add_principal hμ₁ hμ₂
    have hsumpos : 0 < μ₁ + μ₂ := lt_of_lt_of_le hμ₂pos le_add_self
    rw [add_assoc, carlsonD_eps0_mul_add hsumpos hsum,
        show carlsonD μ₂ = (carlsonDFin μ₂ : WithTop O) by
          simpa using carlsonD_eps0_mul_add (ν := 0) hμ₂pos hμ₂]
    congr 1
    exact carlsonDFin_add_below hμ₁ hμ₂pos hμ₂
  · have hν₂pos : 0 < ν₂ := pos_iff_ne_zero.2 hν₂
    rw [add_assoc, add_eps0_mul_add_eq hμ₁ hν₂pos, ← add_assoc, ← mul_add]
    by_cases hμ₂0 : μ₂ = 0
    · rw [hμ₂0, add_zero, add_zero]
      rw [carlsonD_eps0_mul (lt_of_lt_of_le hν₂pos le_add_self),
          carlsonD_eps0_mul hν₂pos]
    · have hμ₂pos : 0 < μ₂ := pos_iff_ne_zero.2 hμ₂0
      rw [carlsonD_eps0_mul_add hμ₂pos hμ₂, carlsonD_eps0_mul_add hμ₂pos hμ₂]

theorem carlsonDFin_add (α : O) {β : O} (hβ : 0 < β) :
    carlsonDFin (α + β) = carlsonDFin β := by
  by_cases htop : carlsonD β = ⊤
  · obtain ⟨ν, hν, rfl⟩ := (carlsonD_eq_top_iff β).1 htop
    have htop' : carlsonD (α + ε₀ * ν) = ⊤ := by rwa [carlsonD_add α hβ]
    obtain ⟨ν', hν', hαβ⟩ := (carlsonD_eq_top_iff _).1 htop'
    rw [hαβ]
    unfold carlsonDFin
    have h1 : (ε₀ * ν') % ε₀ = 0 := by
      have h := eps0_mul_add_mod (ν := ν') (μ := 0) eps0_pos
      simp only [add_zero] at h
      exact h
    have h2 : (ε₀ * ν) % ε₀ = 0 := by
      have h := eps0_mul_add_mod (ν := ν) (μ := 0) eps0_pos
      simp only [add_zero] at h
      exact h
    rw [h1, h2]
  · have h1 : carlsonD (α + β) = (carlsonDFin (α + β) : WithTop O) := by
      unfold carlsonD
      rw [if_neg]
      intro hc
      have : carlsonD (α + β) = ⊤ := by unfold carlsonD; rw [if_pos hc]
      rw [carlsonD_add α hβ] at this
      exact htop this
    have h2 : carlsonD β = (carlsonDFin β : WithTop O) := by
      unfold carlsonD
      rw [if_neg]
      intro hc
      exact htop (by unfold carlsonD; rw [if_pos hc])
    have heq := carlsonD_add α hβ
    rw [h1, h2] at heq
    exact WithTop.coe_inj.1 heq

theorem carlsonDFin_one : carlsonDFin 1 = 0 := by
  simpa using carlsonDFin_of_nat 1

theorem carlsonD_succ (α : O) : carlsonD (α + 1) = 0 := by
  rw [carlsonD_add α one_pos]
  have h1lt : (1 : O) < ε₀ := Ordinal.one_lt_omega0.trans (by
    have hω : (ONote.oadd (ONote.oadd .zero 1 .zero) 1 .zero).repr = ω := by simp [ONote.repr]
    rw [← hω]; exact note_repr_lt_epsilon _)
  have h := carlsonD_eps0_mul_add (ν := 0) (μ := 1) one_pos h1lt
  rw [mul_zero, zero_add, carlsonDFin_one] at h
  exact h

theorem carlsonDFin_succ (α : O) : carlsonDFin (α + 1) = 0 := by
  rw [carlsonDFin_add α one_pos, carlsonDFin_one]

/-- Below `ε₀`, `carlsonDFin (ω ^ β) = lhVal β = (principalSum b).repr` (Def. 2.3). -/
theorem carlsonDFin_omega_opow {β : O} (hβ : β < ε₀) :
    carlsonDFin (ω ^ β) = lhVal β := by
  obtain ⟨b, hb⟩ := exists_note_of_lt_epsilon hβ
  let w : NONote := ⟨ONote.oadd b.val 1 .zero, ONote.NF.oadd b.property 1 ONote.NFBelow.zero⟩
  have hw : w.repr = ω ^ β := by
    change ω ^ b.val.repr * (1 : ℕ) + 0 = ω ^ β
    have hb' : b.val.repr = β := hb
    simp [hb']
  rw [← hw, carlsonDFin_note w]
  have hle : R1Calculator.lastExponent w.val = b.val := rfl
  rw [hle, ← hb]
  exact (lhVal_eq_principalSum b).symm

/-! ### 2. Shift Isomorphism Above Unbounded `R₁` Points & `ε₀ · η ≤₁ ∞` (Lemmas 2.9, 2.10, 2.15, 2.20) -/

/-- `α ≤₁ ∞` in Carlson (1999): `α` reaches every ordinal `β ≥ α` under pure `R₁`. -/
def UnboundedR1 (α : O) : Prop :=
  ∀ β : O, α ≤ β → R1 α β

theorem unboundedR1_eps0 : UnboundedR1 ε₀ :=
  fun _ h => epsilon_reaches h

/-- Carlson (1999) Lemma 2.9 (pure `R₁` core): if `α ≤₁ ∞`, then for any `u < α`
and any `v ≥ α`, `R1 u v ↔ R1 u α`. -/
theorem r1_cross_unbounded_iff {α u v : O} (hα : UnboundedR1 α) (hu : u < α) (hv : α ≤ v) :
    R1 u v ↔ R1 u α :=
  ⟨fun huv => R1_between huv hu.le hv, fun huα => R1_trans huα (hα v hv)⟩

/-- Carlson (1999) Lemmas 2.10 & 2.15: if `α ≤₁ ∞`, then `τ ↦ α + 1 + τ` is an
isomorphism `(Ord; <, ≤₁) ≃ ([α + 1, ∞); <, ≤₁)`. -/
theorem shift_iso_of_unbounded {α : O} (hα : UnboundedR1 α) :
    ∀ y x : O, R1 x y ↔ R1 (α + 1 + x) (α + 1 + y) := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro x
    rw [R1_iff_finiteReflection, R1_iff_finiteReflection]
    have hle_iff : x ≤ y ↔ α + 1 + x ≤ α + 1 + y := by
      constructor
      · intro h; exact add_le_add_right h (α + 1)
      · intro h; exact (add_le_add_iff_left (α + 1)).1 h
    constructor
    · rintro ⟨hxy, href⟩
      refine ⟨hle_iff.1 hxy, ?_⟩
      intro G hG
      let G_hi := G.filter (fun u => α < u)
      let F := G_hi.image (fun u => u - (α + 1))
      have hF : ∀ z ∈ F, z < y := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨u, hu, rfl⟩
        have huG : u ∈ G := (Finset.mem_filter.1 hu).1
        have huα : α < u := (Finset.mem_filter.1 hu).2
        have hu1 : α + 1 ≤ u := Order.add_one_le_of_lt huα
        have hlt : α + 1 + (u - (α + 1)) < α + 1 + y := by
          rw [Ordinal.add_sub_cancel_of_le hu1]
          exact hG u huG
        exact (add_lt_add_iff_left (α + 1)).1 hlt
      obtain ⟨f, hfx, hffix, hfpres⟩ := href F hF
      let g : O → O := fun u => if α < u then α + 1 + f (u - (α + 1)) else u
      have hg_hi {u : O} (hu : u ∈ G) (hαu : α < u) :
          u - (α + 1) ∈ F ∧ α + 1 + (u - (α + 1)) = u ∧ g u = α + 1 + f (u - (α + 1)) := by
        refine ⟨Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, hαu⟩, rfl⟩,
          Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hαu), if_pos hαu⟩
      have hg_lo {u : O} (hαu : ¬ α < u) : g u = u := if_neg hαu
      have hα_lt_gu {u : O} (hαu : α < u) : α < g u := by
        dsimp only [g]
        rw [if_pos hαu]
        exact lt_of_lt_of_le (Order.lt_succ α) le_self_add
      refine ⟨g, ?_, ?_, ?_⟩
      · intro u hu
        by_cases hαu : α < u
        · obtain ⟨hmem, _, hgu⟩ := hg_hi hu hαu
          rw [hgu]
          exact (add_lt_add_iff_left (α + 1)).2 (hfx _ hmem)
        · rw [hg_lo hαu]
          have hle : u ≤ α := not_lt.1 hαu
          exact lt_of_le_of_lt hle (lt_of_lt_of_le (Order.lt_succ α) le_self_add)
      · intro u hu hux
        by_cases hαu : α < u
        · obtain ⟨hmem, hsub, hgu⟩ := hg_hi hu hαu
          have hzx : u - (α + 1) < x := by
            have : α + 1 + (u - (α + 1)) < α + 1 + x := by rwa [hsub]
            exact (add_lt_add_iff_left (α + 1)).1 this
          rw [hgu, hffix _ hmem hzx, hsub]
        · exact hg_lo hαu
      · refine ⟨?_, ?_, ?_⟩
        · intro u hu v hv
          by_cases hαu : α < u <;> by_cases hαv : α < v
          · obtain ⟨hmu, hsu, hgu⟩ := hg_hi hu hαu
            obtain ⟨hmv, hsv, hgv⟩ := hg_hi hv hαv
            rw [hgu, hgv]
            constructor
            · intro heq
              have hfeq : f (u - (α + 1)) = f (v - (α + 1)) := add_left_cancel heq
              have hsubeq : u - (α + 1) = v - (α + 1) := (hfpres.1 _ hmu _ hmv).1 hfeq
              rw [← hsu, ← hsv, hsubeq]
            · intro heq
              rw [heq]
          · rw [hg_lo hαv]
            have hvle : v ≤ α := not_lt.1 hαv
            exact iff_of_false (ne_of_gt (lt_of_le_of_lt hvle (hα_lt_gu hαu)))
              (ne_of_gt (lt_of_le_of_lt hvle hαu))
          · rw [hg_lo hαu]
            have hule : u ≤ α := not_lt.1 hαu
            exact iff_of_false (ne_of_lt (lt_of_le_of_lt hule (hα_lt_gu hαv)))
              (ne_of_lt (lt_of_le_of_lt hule hαv))
          · rw [hg_lo hαu, hg_lo hαv]
        · intro u hu v hv
          by_cases hαu : α < u <;> by_cases hαv : α < v
          · obtain ⟨hmu, hsu, hgu⟩ := hg_hi hu hαu
            obtain ⟨hmv, hsv, hgv⟩ := hg_hi hv hαv
            rw [hgu, hgv, add_lt_add_iff_left, hfpres.2.1 _ hmu _ hmv]
            constructor
            · intro hlt
              rw [← hsu, ← hsv]
              exact (add_lt_add_iff_left (α + 1)).2 hlt
            · intro hlt
              rw [← hsu, ← hsv] at hlt
              exact (add_lt_add_iff_left (α + 1)).1 hlt
          · rw [hg_lo hαv]
            have hvle : v ≤ α := not_lt.1 hαv
            exact iff_of_false (not_lt_of_ge (lt_of_le_of_lt hvle (hα_lt_gu hαu)).le)
              (not_lt_of_ge (lt_of_le_of_lt hvle hαu).le)
          · rw [hg_lo hαu]
            have hule : u ≤ α := not_lt.1 hαu
            exact iff_of_true (lt_of_le_of_lt hule (hα_lt_gu hαv))
              (lt_of_le_of_lt hule hαv)
          · rw [hg_lo hαu, hg_lo hαv]
        · intro u hu v hv
          by_cases hαu : α < u <;> by_cases hαv : α < v
          · obtain ⟨hmu, hsu, hgu⟩ := hg_hi hu hαu
            obtain ⟨hmv, hsv, hgv⟩ := hg_hi hv hαv
            have hvlt : v - (α + 1) < y := hF _ hmv
            have hfvlt : f (v - (α + 1)) < y := (hfx _ hmv).trans_le hxy
            rw [hgu, hgv, ← ih _ hfvlt, hfpres.2.2 _ hmu _ hmv, ih _ hvlt, hsu, hsv]
          · rw [hg_lo hαv]
            have hvle : v ≤ α := not_lt.1 hαv
            exact iff_of_false
              (fun h => (not_le_of_gt (lt_of_le_of_lt hvle (hα_lt_gu hαu))) (R1_le h))
              (fun h => (not_le_of_gt (lt_of_le_of_lt hvle hαu)) (R1_le h))
          · rw [hg_lo hαu]
            have hule : u ≤ α := not_lt.1 hαu
            rcases lt_or_eq_of_le hule with hult | rfl
            · rw [r1_cross_unbounded_iff hα hult (hα_lt_gu hαv).le,
                  r1_cross_unbounded_iff hα hult hαv.le]
            · exact iff_of_true (hα _ (hα_lt_gu hαv).le) (hα _ hαv.le)
          · rw [hg_lo hαu, hg_lo hαv]
    · rintro ⟨hxy', href⟩
      have hxy : x ≤ y := hle_iff.2 hxy'
      refine ⟨hxy, ?_⟩
      intro F hF
      let G := insert α (F.image (fun z => α + 1 + z))
      have hG : ∀ u ∈ G, u < α + 1 + y := by
        intro u hu
        rcases Finset.mem_insert.1 hu with huα | hmem
        · rw [huα]
          exact lt_of_lt_of_le (Order.lt_succ α) le_self_add
        · rcases Finset.mem_image.1 hmem with ⟨z, hz, rfl⟩
          exact (add_lt_add_iff_left (α + 1)).2 (hF z hz)
      obtain ⟨g, hgx, hgfix, hgpres⟩ := href G hG
      have hαG : α ∈ G := Finset.mem_insert_self _ _
      have hgα : g α = α := hgfix α hαG (lt_of_lt_of_le (Order.lt_succ α) le_self_add)
      have hmemG {z : O} (hz : z ∈ F) : α + 1 + z ∈ G :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hz, rfl⟩)
      have hg_gt {z : O} (hz : z ∈ F) : α + 1 ≤ g (α + 1 + z) := by
        have hlt : α < α + 1 + z := lt_of_lt_of_le (Order.lt_succ α) le_self_add
        have hglt : g α < g (α + 1 + z) := (hgpres.2.1 α hαG _ (hmemG hz)).2 hlt
        rw [hgα] at hglt
        exact Order.add_one_le_of_lt hglt
      let f : O → O := fun z => g (α + 1 + z) - (α + 1)
      have hf_eq {z : O} (hz : z ∈ F) : α + 1 + f z = g (α + 1 + z) :=
        Ordinal.add_sub_cancel_of_le (hg_gt hz)
      refine ⟨f, ?_, ?_, ?_⟩
      · intro z hz
        have hlt : α + 1 + f z < α + 1 + x := by
          rw [hf_eq hz]
          exact hgx _ (hmemG hz)
        exact (add_lt_add_iff_left (α + 1)).1 hlt
      · intro z hz hzx
        have hfix : g (α + 1 + z) = α + 1 + z :=
          hgfix _ (hmemG hz) ((add_lt_add_iff_left (α + 1)).2 hzx)
        have : α + 1 + f z = α + 1 + z := by rw [hf_eq hz, hfix]
        exact add_left_cancel this
      · refine ⟨?_, ?_, ?_⟩
        · intro z₁ hz₁ z₂ hz₂
          constructor
          · intro hfeq
            have hgeq : g (α + 1 + z₁) = g (α + 1 + z₂) := by
              rw [← hf_eq hz₁, ← hf_eq hz₂, hfeq]
            have heq := (hgpres.1 _ (hmemG hz₁) _ (hmemG hz₂)).1 hgeq
            exact add_left_cancel heq
          · intro heq; rw [heq]
        · intro z₁ hz₁ z₂ hz₂
          rw [← add_lt_add_iff_left (α + 1), hf_eq hz₁, hf_eq hz₂,
              hgpres.2.1 _ (hmemG hz₁) _ (hmemG hz₂), add_lt_add_iff_left]
        · intro z₁ hz₁ z₂ hz₂
          have hfz₂ : f z₂ < y := by
            have hlt : α + 1 + f z₂ < α + 1 + x := by
              rw [hf_eq hz₂]; exact hgx _ (hmemG hz₂)
            exact ((add_lt_add_iff_left (α + 1)).1 hlt).trans_le hxy
          rw [ih _ hfz₂, hf_eq hz₁, hf_eq hz₂,
              hgpres.2.2 _ (hmemG hz₁) _ (hmemG hz₂), ← ih _ (hF z₂ hz₂)]

/-- If `α ≤₁ ∞`, then `α + ε₀ ≤₁ ∞`. -/
theorem unbounded_add_eps0 {α : O} (hα : UnboundedR1 α) : UnboundedR1 (α + ε₀) := by
  intro β hβ
  have h1eps : (1 : O) + ε₀ = ε₀ :=
    one_add_eq_self_of_omega_le (by
      have hω : (ONote.oadd (ONote.oadd .zero 1 .zero) 1 .zero).repr = ω := by simp [ONote.repr]
      rw [← hω]; exact (note_repr_lt_epsilon _).le)
  have hα1 : α + 1 ≤ β := by
    have : α + 1 ≤ α + ε₀ := add_le_add_right (Order.one_le_iff_pos.2 eps0_pos) α
    exact this.trans hβ
  have hsub : ε₀ ≤ β - (α + 1) := by
    have : α + 1 + ε₀ ≤ α + 1 + (β - (α + 1)) := by
      rw [add_assoc, h1eps, Ordinal.add_sub_cancel_of_le hα1]
      exact hβ
    exact (add_le_add_iff_left (α + 1)).1 this
  have hr : R1 ε₀ (β - (α + 1)) := unboundedR1_eps0 _ hsub
  have hr' := (shift_iso_of_unbounded hα (β - (α + 1)) ε₀).1 hr
  rwa [add_assoc, h1eps, Ordinal.add_sub_cancel_of_le hα1] at hr'

/-- Carlson (1999) Lemma 2.20: `ε₀ · η ≤₁ ∞` for every ordinal `η > 0`. -/
theorem epsilon_mul_unbounded : ∀ {η : O}, 0 < η → UnboundedR1 (ε₀ * η) := by
  intro η
  induction η using Ordinal.limitRecOn with
  | zero => intro h0; exact absurd h0 (lt_irrefl 0)
  | add_one η ih =>
    intro _
    by_cases hη : η = 0
    · subst hη
      simpa using unboundedR1_eps0
    · have hηpos : 0 < η := pos_iff_ne_zero.2 hη
      rw [mul_add, mul_one]
      exact unbounded_add_eps0 (ih hηpos)
  | limit η hlim ih =>
    intro _ β hβ
    rw [R1_iff_finiteReflection]
    refine ⟨hβ, ?_⟩
    intro F hF
    let F_lo := F.filter (fun x => x < ε₀ * η)
    have hex : ∀ x : F_lo, ∃ ξ : O, ξ < η ∧ x.1 < ε₀ * ξ := by
      intro x
      have hx : x.1 < ε₀ * η := (Finset.mem_filter.1 x.2).2
      have hq : x.1 / ε₀ < η := (Ordinal.lt_mul_iff_div_lt eps0_ne_zero).1 hx
      refine ⟨Order.succ (x.1 / ε₀), hlim.succ_lt hq, ?_⟩
      have hdiv := Ordinal.lt_mul_succ_div x.1 eps0_ne_zero
      rwa [Order.succ_eq_add_one]
    choose ξf hξlt hξbound using hex
    have hsup_lt : (F_lo.attach.sup ξf) < η := by
      by_cases hempty : F_lo.attach.Nonempty
      · have hmem : ∃ x ∈ F_lo.attach, F_lo.attach.sup ξf = ξf x := by
          obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image F_lo.attach ξf hempty
          refine ⟨x, hx, le_antisymm (Finset.sup_le hmax) (Finset.le_sup hx)⟩
        rcases hmem with ⟨x, _, heq⟩
        rw [heq]
        exact hξlt x
      · rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sup_empty]
        exact hlim.pos
    let ξ := max 1 (F_lo.attach.sup ξf)
    have hξpos : 0 < ξ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1lt : (1 : O) < η := by
      have h := hlim.succ_lt hlim.pos
      rwa [Order.succ_eq_add_one, zero_add] at h
    have hξ_lt_η : ξ < η := max_lt h1lt hsup_lt
    have hξ_bound : ∀ x ∈ F, x < ε₀ * η → x < ε₀ * ξ := by
      intro x hxF hxlt
      have hxmem : x ∈ F_lo := Finset.mem_filter.2 ⟨hxF, hxlt⟩
      have hle : ξf ⟨x, hxmem⟩ ≤ ξ :=
        le_trans (Finset.le_sup (Finset.mem_attach F_lo ⟨x, hxmem⟩)) (le_max_right _ _)
      exact lt_of_lt_of_le (hξbound ⟨x, hxmem⟩) (mul_le_mul_right hle ε₀)
    have hR1 : R1 (ε₀ * ξ) β :=
      ih ξ hξ_lt_η hξpos β ((mul_le_mul_right hξ_lt_η.le ε₀).trans hβ)
    obtain ⟨f, hfx, hffix, hfpres⟩ := finiteReflection_of_R1 hR1 F hF
    refine ⟨f, ?_, ?_, hfpres⟩
    · intro x hx
      exact (hfx x hx).trans (mul_lt_mul_of_pos_left hξ_lt_η eps0_pos)
    · intro x hx hxlt
      exact hffix x hx (hξ_bound x hx hxlt)

/-! ### 3. Carlson (1999) Global Theorem 2.5 on All of `Ord` -/

/-- Carlson (1999) Theorem 2.5 (for `R1Calculator.PureR1.R1`):
for **all** ordinals `α, β : Ordinal.{0}`,
`R1 α β ↔ α ≤ β ∧ (carlsonD α = ⊤ ∨ β ≤ α + carlsonDFin α)`. -/
theorem global_pureR1_iff (α β : O) :
    R1 α β ↔ α ≤ β ∧ (carlsonD α = ⊤ ∨ β ≤ α + carlsonDFin α) := by
  set ν := α / ε₀
  set μ := α % ε₀
  have hμ : μ < ε₀ := mod_eps0_lt α
  have hαeq : ε₀ * ν + μ = α := div_add_mod_eps0 α
  rw [← hαeq]
  by_cases hν : ν = 0
  · rw [hν, mul_zero, zero_add]
    obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hμ
    rw [← ha, PureR1.endpoint_semantic a β, ← add_carlsonDFin_note a]
    have hnot_top : carlsonD a.repr ≠ ⊤ := by
      intro htop
      obtain ⟨ν', hν', heq⟩ := (carlsonD_eq_top_iff _).1 htop
      have hge : ε₀ ≤ a.repr := by
        rw [heq]
        simpa using mul_le_mul_right (Order.one_le_iff_pos.2 hν') ε₀
      exact (note_repr_lt_epsilon a.val).not_ge hge
    simp [hnot_top]
  · have hνpos : 0 < ν := pos_iff_ne_zero.2 hν
    by_cases hμ0 : μ = 0
    · rw [hμ0, add_zero, carlsonD_eps0_mul hνpos]
      simp only [true_or, and_true]
      exact ⟨R1_le, epsilon_mul_unbounded hνpos β⟩
    · have hμpos : 0 < μ := pos_iff_ne_zero.2 hμ0
      have hnot_top : carlsonD (ε₀ * ν + μ) ≠ ⊤ := by
        rw [carlsonD_eps0_mul_add hμpos hμ]
        exact WithTop.coe_ne_top
      simp only [hnot_top, false_or]
      rw [carlsonDFin_eps0_mul_add hμ]
      by_cases hle : ε₀ * ν + μ ≤ β
      · have h1 : ε₀ * ν + 1 ≤ ε₀ * ν + μ :=
          add_le_add_right (Order.one_le_iff_pos.2 hμpos) (ε₀ * ν)
        have h1β : ε₀ * ν + 1 ≤ β := h1.trans hle
        set β' := β - (ε₀ * ν + 1)
        have hβeq : ε₀ * ν + 1 + β' = β := Ordinal.add_sub_cancel_of_le h1β
        by_cases hω : ω ≤ μ
        · have h1μ : 1 + μ = μ := one_add_eq_self_of_omega_le hω
          have hα1 : ε₀ * ν + 1 + μ = ε₀ * ν + μ := by rw [add_assoc, h1μ]
          rw [← hα1, ← hβeq, ← shift_iso_of_unbounded (epsilon_mul_unbounded hνpos) β' μ]
          obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hμ
          rw [← ha, PureR1.endpoint_semantic a β', ← add_carlsonDFin_note a]
          simp [add_assoc]
        · have hμltω : μ < ω := not_le.1 hω
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hμltω
          cases n with
          | zero =>
            rw [hn, Nat.cast_zero] at hμpos
            exact absurd hμpos (lt_irrefl 0)
          | succ k =>
            have hμeq : μ = 1 + (k : O) := by
              rw [hn, show ((k + 1 : ℕ) : O) = ((1 + k : ℕ) : O) by rw [Nat.add_comm],
                  Nat.cast_add, Nat.cast_one]
            have hα1 : ε₀ * ν + 1 + (k : O) = ε₀ * ν + μ := by rw [add_assoc, ← hμeq]
            have hdk : carlsonDFin (k : O) = 0 := carlsonDFin_of_nat k
            have hdμ : carlsonDFin μ = 0 := by rw [hn]; exact carlsonDFin_of_nat (k + 1)
            rw [← hα1, ← hβeq, ← shift_iso_of_unbounded (epsilon_mul_unbounded hνpos) β' (k : O)]
            let a : NONote := ⟨ONote.ofNat k, ONote.nf_ofNat k⟩
            have ha : a.repr = (k : O) := ONote.repr_ofNat k
            rw [← ha, PureR1.endpoint_semantic a β', ← add_carlsonDFin_note a, ha, hdk, hdμ]
            simp [add_assoc]
      · refine iff_of_false (fun h => hle (R1_le h)) (fun h => hle h.1)

/-- Carlson (1999) Theorem 2.5 against `OriginalProblems.Patterns.presents (· ≤ 1) false`. -/
theorem global_presents_r1_iff {rows : Rows} (hp : presents (· ≤ 1) false rows) (α β : O) :
    rows 1 α β ↔
      α ≤ β ∧ (carlsonD α = ⊤ ∨ β ≤ α + carlsonDFin α) := by
  rw [pureR1_rows1_iff hp, global_pureR1_iff]

theorem global_isGreatest_of_ne_top {α : O} (h : carlsonD α ≠ ⊤) :
    IsGreatest {β : O | R1 α β} (α + carlsonDFin α) := by
  refine ⟨?_, ?_⟩
  · exact (global_pureR1_iff α (α + carlsonDFin α)).2 ⟨le_self_add, Or.inr le_rfl⟩
  · intro β hβ
    rcases ((global_pureR1_iff α β).1 hβ).2 with htop | hle
    · exact absurd htop h
    · exact hle

theorem global_unbounded_iff (α : O) :
    UnboundedR1 α ↔ carlsonD α = ⊤ := by
  constructor
  · intro h
    by_contra hnt
    have hgt := global_isGreatest_of_ne_top hnt
    have hle := hgt.2 (h (α + carlsonDFin α + 1) (le_trans le_self_add (Order.le_succ _)))
    exact (Order.lt_succ (α + carlsonDFin α)).not_ge hle
  · intro htop β hβ
    exact (global_pureR1_iff α β).2 ⟨hβ, Or.inl htop⟩

/-! ### 4. Complete Pure-`R₁` `κ`-Enumeration Arithmetic on `[0, ε₀]` (Carlson Lemmas 2.7, 2.21, 2.22, Claim) -/

/-- `logend α` (Carlson 1999 §2): for `α < ε₀`, the exponent of the final CNF term of `α`
(`0` for `α = 0` or successor ordinals). -/
noncomputable def logend (α : O) : O :=
  if h : α < ε₀ then
    (R1Calculator.lastExponent (exists_note_of_lt_epsilon h).choose.val).repr
  else 0

theorem logend_note (a : NONote) :
    logend a.repr = (R1Calculator.lastExponent a.val).repr := by
  have ha : a.repr < ε₀ := note_repr_lt_epsilon a.val
  unfold logend
  rw [dif_pos ha]
  set b := (exists_note_of_lt_epsilon ha).choose
  have hb : b.repr = a.repr := (exists_note_of_lt_epsilon ha).choose_spec
  have h1 : carlsonDFin b.repr = (R1Calculator.principalSum (R1Calculator.lastExponent b.val)).repr :=
    carlsonDFin_note b
  have h2 : carlsonDFin a.repr = (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr :=
    carlsonDFin_note a
  rw [hb] at h1
  have hps : (R1Calculator.principalSum (R1Calculator.lastExponent b.val)).repr =
      (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr := h1.symm.trans h2
  have hnfb : ONote.NF (R1Calculator.lastExponent b.val) := lastExponent_nf b.property
  have hnfa : ONote.NF (R1Calculator.lastExponent a.val) := lastExponent_nf a.property
  exact le_antisymm
    ((principalSum_le_iff hnfb hnfa).1 hps.le)
    ((principalSum_le_iff hnfa hnfb).1 hps.symm.le)

theorem logend_lt_eps0 (α : O) : logend α < ε₀ := by
  unfold logend
  split_ifs with h
  · exact note_repr_lt_epsilon _
  · exact eps0_pos

theorem carlsonDFin_eq_lhVal_logend {α : O} (hα : α < ε₀) :
    carlsonDFin α = lhVal (logend α) := by
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hα
  rw [← ha, carlsonDFin_note a, logend_note a]
  let e : NONote := ⟨R1Calculator.lastExponent a.val, lastExponent_nf a.property⟩
  exact (lhVal_eq_principalSum e).symm

/-- Subtract one copy of `ω ^ lastExponent a` from a nonzero `ONote`. -/
private def dropOneLast : ONote → ONote
  | .zero => .zero
  | .oadd e n .zero =>
    if h : n.val = 1 then .zero else .oadd e ⟨n.val - 1, by have := n.pos; omega⟩ .zero
  | .oadd e n (.oadd e' n' b') => .oadd e n (dropOneLast (.oadd e' n' b'))

private theorem dropOneLast_add_opow : ∀ {a : ONote}, a ≠ 0 →
    (dropOneLast a).repr + ω ^ (R1Calculator.lastExponent a).repr = a.repr
  | .zero, h => absurd rfl h
  | .oadd e n .zero, _ => by
    simp only [dropOneLast, R1Calculator.lastExponent]
    split_ifs with h
    · change (0 : O) + ω ^ e.repr = ω ^ e.repr * (n.val : O) + 0
      rw [h]
      simp
    · change ω ^ e.repr * ((n.val - 1 : ℕ) : O) + 0 + ω ^ e.repr = ω ^ e.repr * (n.val : O) + 0
      rw [add_zero, add_zero]
      have hn : ((n.val - 1 : ℕ) : O) + 1 = (n.val : O) := by
        rw [show (1 : O) = ((1 : ℕ) : O) by simp, ← Nat.cast_add, Nat.sub_add_cancel n.pos]
      calc ω ^ e.repr * ((n.val - 1 : ℕ) : O) + ω ^ e.repr
          = ω ^ e.repr * ((n.val - 1 : ℕ) : O) + ω ^ e.repr * 1 := by rw [mul_one]
        _ = ω ^ e.repr * (((n.val - 1 : ℕ) : O) + 1) := by rw [← mul_add]
        _ = ω ^ e.repr * (n.val : O) := by rw [hn]
  | .oadd e n (.oadd e' n' b'), _ => by
    simp only [dropOneLast, R1Calculator.lastExponent]
    change ω ^ e.repr * (n.val : O) + (dropOneLast (.oadd e' n' b')).repr +
      ω ^ (R1Calculator.lastExponent (.oadd e' n' b')).repr =
      ω ^ e.repr * (n.val : O) + (ONote.oadd e' n' b').repr
    rw [add_assoc, dropOneLast_add_opow (by simp)]

/-- Every limit ordinal `λ < ε₀` splits as `λ = β + ω ^ (logend λ)` with `0 < logend λ` and `β < λ`. -/
theorem exists_split_of_limit_lt_eps0 {lam : O} (hlim : Order.IsSuccLimit lam) (hlt : lam < ε₀) :
    ∃ β : O, β < lam ∧ 0 < logend lam ∧ β + ω ^ (logend lam) = lam := by
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hlt
  have ha' : a.val.repr = lam := ha
  have hane : a.val ≠ 0 := by
    intro h0
    have : lam = 0 := by rw [← ha', h0]; rfl
    exact hlim.pos.ne' this
  have hsplit : (dropOneLast a.val).repr + ω ^ (logend lam) = lam := by
    have h := dropOneLast_add_opow hane
    rw [← logend_note a, ha, ha'] at h
    exact h
  have he_pos : 0 < logend lam := by
    by_contra h0
    have he0 : logend lam = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [he0, Ordinal.opow_zero] at hsplit
    have hβlt : (dropOneLast a.val).repr < lam := by
      rw [← hsplit]; exact Order.lt_succ _
    have hsucc : Order.succ (dropOneLast a.val).repr < lam := hlim.succ_lt hβlt
    rw [Order.succ_eq_add_one, hsplit] at hsucc
    exact hsucc.false
  refine ⟨(dropOneLast a.val).repr, ?_, he_pos, hsplit⟩
  rw [← hsplit]
  exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)

/-- Pure-`R₁` `κ`-enumeration `κ : Ord → Ord` (Carlson 1999 §2):
`κ_0 = 0`, `κ_{α + 1} = κ_α + d(κ_α) + 1`, `κ_λ = ⨆ ξ < λ, κ_ξ` for limit `λ`. -/
noncomputable def kappaR1 (α : O) : O :=
  Ordinal.limitRecOn α
    (0 : O)
    (fun _ prev => prev + carlsonDFin prev + 1)
    (fun lam _ ih => ⨆ ξ : Set.Iio lam, ih ξ.1 ξ.2)

theorem kappaR1_zero : kappaR1 0 = 0 :=
  Ordinal.limitRecOn_zero _ _ _

theorem kappaR1_add_one (α : O) :
    kappaR1 (α + 1) = kappaR1 α + carlsonDFin (kappaR1 α) + 1 := by
  unfold kappaR1
  rw [Ordinal.limitRecOn_add_one]

theorem kappaR1_limit {lam : O} (hlim : Order.IsSuccLimit lam) :
    kappaR1 lam = ⨆ ξ : Set.Iio lam, kappaR1 ξ.1 := by
  unfold kappaR1
  rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]

theorem kappaR1_lt_add_one (α : O) : kappaR1 α < kappaR1 (α + 1) := by
  rw [kappaR1_add_one]
  exact lt_of_le_of_lt le_self_add (Order.lt_succ _)

theorem kappaR1_strictMono : StrictMono kappaR1 := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => exact absurd hαβ (not_lt_of_ge zero_le)
  | add_one β ih =>
    rcases lt_or_eq_of_le (Order.le_of_lt_add_one hαβ) with hlt | rfl
    · exact (ih hlt).trans (kappaR1_lt_add_one β)
    · exact kappaR1_lt_add_one α
  | limit lam hlim ih =>
    rw [kappaR1_limit hlim]
    have hsucc : α + 1 < lam := hlim.add_one_lt hαβ
    exact (kappaR1_lt_add_one α).trans_le
      (Ordinal.le_iSup (fun ξ : Set.Iio lam => kappaR1 ξ.1) ⟨α + 1, hsucc⟩)

theorem kappaR1_mono : Monotone kappaR1 := kappaR1_strictMono.monotone

theorem lhVal_lt_omega_opow_of_lt {e : O} (he : 0 < e) (helt : e < ε₀)
    {δ : O} (hδ : δ < ω ^ e) : lhVal δ < ω ^ e := by
  have hδlt : δ < ε₀ := hδ.trans (by
    obtain ⟨en, hen⟩ := exists_note_of_lt_epsilon helt
    let w : NONote := ⟨ONote.oadd en.val 1 .zero, ONote.NF.oadd en.property 1 ONote.NFBelow.zero⟩
    have hw : w.repr = ω ^ e := by
      change ω ^ en.val.repr * (1 : ℕ) + 0 = ω ^ e
      have h' : en.val.repr = e := hen
      simp [h']
    rw [← hw]
    exact note_repr_lt_epsilon w.val)
  obtain ⟨dn, hdn⟩ := exists_note_of_lt_epsilon hδlt
  obtain ⟨en, hen⟩ := exists_note_of_lt_epsilon helt
  rw [← hdn, lhVal_eq_principalSum dn]
  -- By induction on `dn` or directly via `lhVal_omega_opow`?
  -- Actually `principalSum_lt_omega_opow_of_lt` is private in `RnNodeFaithfulUnitFree`,
  -- so prove directly from `lhVal_strictMono` and `lhVal_omega_opow`!
  -- Wait: `lhVal (ω ^ e) = ω ^ e + lhVal e`, not `< ω ^ e`; let's use `ONote` induction directly:
  have haux : ∀ {d : ONote}, ONote.NF d → d.repr < ω ^ e → (R1Calculator.principalSum d).repr < ω ^ e := by
    intro d
    induction d with
    | zero => intro _ _; simp [Ordinal.opow_pos _ Ordinal.omega0_pos]
    | oadd ed nd bd ih_e ih_b =>
      intro hd hdl
      have hed_lt : ed.repr < e := by
        have hle : ω ^ ed.repr ≤ (ONote.oadd ed nd bd).repr := ONote.omega0_le_oadd ed nd bd
        exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hle.trans_lt hdl)
      have hpow_ed : ω ^ ed.repr < ω ^ e :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hed_lt
      have hps_ed : (R1Calculator.principalSum ed).repr < ω ^ e :=
        (principalSum_repr_lt_omega_opow hd.fst).trans hpow_ed
      have hhead : ω ^ ed.repr + (R1Calculator.principalSum ed).repr < ω ^ e :=
        Ordinal.isPrincipal_add_omega0_opow _ hpow_ed hps_ed
      have hmul : (ω ^ ed.repr + (R1Calculator.principalSum ed).repr) * (nd.val : O) < ω ^ e :=
        Ordinal.mul_lt_omega0_opow he hhead (Ordinal.natCast_lt_omega0 _)
      have hbd_lt : bd.repr < ω ^ e :=
        lt_trans (hd.snd'.repr_lt.trans_le (ONote.omega0_le_oadd ed nd bd)) hdl
      rw [principalSum_step_repr nd hd]
      exact Ordinal.isPrincipal_add_omega0_opow _ hmul (ih_b hd.snd hbd_lt)
  have hdn' : dn.val.repr = δ := hdn
  exact haux dn.property (by rwa [hdn'])

theorem self_le_lhVal {α : O} (hα : α < ε₀) : α ≤ lhVal α := by
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hα
  rw [← ha, lhVal_eq_principalSum a]
  exact repr_le_principalSum a.property

/-- Master invariant below `ε₀`: `κ_α + d(κ_α) = lhVal α` for all `α < ε₀`. -/
theorem kappaR1_add_carlsonDFin_eq_lhVal :
    ∀ {α : O}, α < ε₀ → kappaR1 α + carlsonDFin (kappaR1 α) = lhVal α := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [kappaR1_zero, carlsonDFin_zero, add_zero, lhVal_zero]
  | add_one α ih =>
    intro hlt
    have hα : α < ε₀ := (Order.lt_succ α).trans hlt
    rw [kappaR1_add_one, carlsonDFin_succ, add_zero, ih hα]
    rw [lhVal_add (lt_canonicalAnswer_of_le_eps0 hα.le)
        (lt_canonicalAnswer_of_le_eps0 (Ordinal.one_lt_omega0.trans (by
          have hω : (ONote.oadd (ONote.oadd .zero 1 .zero) 1 .zero).repr = ω := by simp [ONote.repr]
          rw [← hω]; exact note_repr_lt_epsilon _)).le),
        lhVal_one]
  | limit lam hlim ih =>
    intro hlt
    obtain ⟨β, hβlt, hepos, hsplit⟩ := exists_split_of_limit_lt_eps0 hlim hlt
    set e := logend lam
    have helt : e < ε₀ := logend_lt_eps0 lam
    have hβlt_eps : β < ε₀ := hβlt.trans hlt
    have hkappa_lam : kappaR1 lam = lhVal β + ω ^ e := by
      rw [kappaR1_limit hlim]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
        have hξ_eps : ξ < ε₀ := hξ.trans hlt
        have hle_lh : kappaR1 ξ ≤ lhVal ξ := by
          rw [← ih ξ hξ hξ_eps]
          exact le_self_add
        by_cases hξβ : ξ ≤ β
        · have hlh_le : lhVal ξ ≤ lhVal β := by
            rcases lt_or_eq_of_le hξβ with hlt' | rfl
            · exact (lhVal_strictMono hlt' (lt_canonicalAnswer_of_le_eps0 hβlt_eps.le)).le
            · exact le_rfl
          exact hle_lh.trans (hlh_le.trans le_self_add)
        · have hβξ : β < ξ := not_le.1 hξβ
          set δ := ξ - β
          have hξeq : β + δ = ξ := Ordinal.add_sub_cancel_of_le hβξ.le
          have hδlt : δ < ω ^ e := by
            have : β + δ < β + ω ^ e := by rw [hξeq, hsplit]; exact hξ
            exact (add_lt_add_iff_left β).1 this
          have hδeps : δ < ε₀ := by
            have : δ ≤ ξ := Ordinal.sub_le_self ξ β
            exact this.trans_lt hξ_eps
          have hlh_eq : lhVal ξ = lhVal β + lhVal δ := by
            rw [← hξeq]
            exact lhVal_add (lt_canonicalAnswer_of_le_eps0 hβlt_eps.le)
              (lt_canonicalAnswer_of_le_eps0 hδeps.le)
          exact hle_lh.trans (by
            rw [hlh_eq]
            exact add_le_add_right (lhVal_lt_omega_opow_of_lt hepos helt hδlt).le (lhVal β))
      · have hlim_pow : Order.IsSuccLimit (ω ^ e) :=
          Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hepos.ne'
        rw [← hlim_pow.iSup_Iio]
        have hle_sup : ∀ δ : Set.Iio (ω ^ e), lhVal β + δ.1 ≤ ⨆ ξ : Set.Iio lam, kappaR1 ξ.1 := by
          intro ⟨δ, hδ⟩
          have hβδ : β + δ < lam := by
            rw [← hsplit]
            exact (add_lt_add_iff_left β).2 hδ
          have hβδ1 : β + δ + 1 < lam := hlim.add_one_lt hβδ
          have hβδ_eps : β + δ < ε₀ := hβδ.trans hlt
          have hδ_eps : δ < ε₀ := (le_add_self (a := δ) (b := β)).trans_lt hβδ_eps
          have h1 : lhVal β + δ ≤ lhVal (β + δ) := by
            rw [lhVal_add (lt_canonicalAnswer_of_le_eps0 hβlt_eps.le)
                (lt_canonicalAnswer_of_le_eps0 hδ_eps.le)]
            exact add_le_add_right (self_le_lhVal hδ_eps) (lhVal β)
          have h2 : lhVal (β + δ) ≤ kappaR1 (β + δ + 1) := by
            rw [kappaR1_add_one, ih (β + δ) hβδ hβδ_eps]
            exact Order.le_succ _
          exact (h1.trans h2).trans
            (Ordinal.le_iSup (fun ξ : Set.Iio lam => kappaR1 ξ.1) ⟨β + δ + 1, hβδ1⟩)
        -- `lhVal β + ⨆ δ < ω^e, δ ≤ sup` since `lhVal β + ·` is normal (or directly via `<` check)
        by_contra hnot
        have hlt_sup : (⨆ ξ : Set.Iio lam, kappaR1 ξ.1) < lhVal β + ⨆ δ : Set.Iio (ω ^ e), δ.1 :=
          lt_of_not_ge hnot
        have hsup_eq : (⨆ δ : Set.Iio (ω ^ e), δ.1) = ω ^ e := hlim_pow.iSup_Iio
        rw [hsup_eq] at hlt_sup
        by_cases hcmp : (⨆ ξ : Set.Iio lam, kappaR1 ξ.1) < lhVal β
        · have h0 := hle_sup ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos⟩
          rw [add_zero] at h0
          exact hcmp.not_ge h0
        · have hge : lhVal β ≤ ⨆ ξ : Set.Iio lam, kappaR1 ξ.1 := not_lt.1 hcmp
          set γ := (⨆ ξ : Set.Iio lam, kappaR1 ξ.1) - lhVal β
          have hγlt : γ < ω ^ e := by
            have : lhVal β + γ < lhVal β + ω ^ e := by
              rw [Ordinal.add_sub_cancel_of_le hge]; exact hlt_sup
            exact (add_lt_add_iff_left (lhVal β)).1 this
          have hγ1 : γ + 1 < ω ^ e := hlim_pow.add_one_lt hγlt
          have hle1 := hle_sup ⟨γ + 1, hγ1⟩
          rw [← add_assoc, Ordinal.add_sub_cancel_of_le hge] at hle1
          exact (Order.lt_succ _).not_ge hle1
    have hpow_lt : ω ^ e < ε₀ := by
      have hpow_le : ω ^ e ≤ lam := by rw [← hsplit]; exact le_add_self
      exact hpow_le.trans_lt hlt
    rw [hkappa_lam, carlsonDFin_add (lhVal β) (Ordinal.opow_pos _ Ordinal.omega0_pos),
        carlsonDFin_omega_opow helt, add_assoc, ← lhVal_omega_opow helt,
        ← lhVal_add (lt_canonicalAnswer_of_le_eps0 hβlt_eps.le)
          (lt_canonicalAnswer_of_le_eps0 hpow_lt.le),
        hsplit]

theorem kappaR1_lt_eps0 {α : O} (hα : α < ε₀) : kappaR1 α < ε₀ := by
  have h1 : kappaR1 α ≤ lhVal α := by
    rw [← kappaR1_add_carlsonDFin_eq_lhVal hα]
    exact le_self_add
  exact h1.trans_lt (lhVal_lt_eps0 hα)

theorem kappaR1_eps0 : kappaR1 ε₀ = ε₀ := by
  have hlim : Order.IsSuccLimit (ε₀ : O) := by
    rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_ne_zero
  rw [kappaR1_limit hlim]
  refine le_antisymm ?_ ?_
  · exact Ordinal.iSup_le fun ⟨ξ, hξ⟩ => (kappaR1_lt_eps0 hξ).le
  · calc (ε₀ : O) = ⨆ ξ : Set.Iio ε₀, ξ.1 := hlim.iSup_Iio.symm
      _ ≤ ⨆ ξ : Set.Iio ε₀, kappaR1 ξ.1 := Ordinal.iSup_le fun ⟨ξ, hξ⟩ =>
          (kappaR1_strictMono.id_le ξ).trans
            (Ordinal.le_iSup (fun x : Set.Iio ε₀ => kappaR1 x.1) ⟨ξ, hξ⟩)

/-- Carlson (1999) Proof of Theorem 2.5 Claim: `κ_{ω^α} = ω^α` for all `α < ε₀`. -/
theorem kappaR1_omega_opow {α : O} (hα : α < ε₀) : kappaR1 (ω ^ α) = ω ^ α := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [Ordinal.opow_zero, show (1 : O) = 0 + 1 by rw [zero_add],
        kappaR1_add_one, kappaR1_zero, carlsonDFin_zero, add_zero, zero_add]
  · have hαpos : 0 < α := pos_iff_ne_zero.2 hα0
    have hlim : Order.IsSuccLimit (ω ^ α) :=
      Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hα0
    have hpow_lt : ω ^ α < ε₀ := by
      obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon hα
      let w : NONote := ⟨ONote.oadd a.val 1 .zero, ONote.NF.oadd a.property 1 ONote.NFBelow.zero⟩
      have hw : w.repr = ω ^ α := by
        change ω ^ a.val.repr * (1 : ℕ) + 0 = ω ^ α
        have ha' : a.val.repr = α := ha
        simp [ha']
      rw [← hw]; exact note_repr_lt_epsilon w.val
    rw [kappaR1_limit hlim]
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
      have hξ_eps : ξ < ε₀ := hξ.trans hpow_lt
      have hle : kappaR1 ξ ≤ lhVal ξ := by
        rw [← kappaR1_add_carlsonDFin_eq_lhVal hξ_eps]; exact le_self_add
      exact hle.trans (lhVal_lt_omega_opow_of_lt hαpos hα hξ).le
    · calc ω ^ α = ⨆ ξ : Set.Iio (ω ^ α), ξ.1 := hlim.iSup_Iio.symm
        _ ≤ ⨆ ξ : Set.Iio (ω ^ α), kappaR1 ξ.1 := Ordinal.iSup_le fun ⟨ξ, hξ⟩ =>
            (kappaR1_strictMono.id_le ξ).trans
              (Ordinal.le_iSup (fun x : Set.Iio (ω ^ α) => kappaR1 x.1) ⟨ξ, hξ⟩)

/-- Carlson (1999) Lemma 2.21(2): `κ_{α + β} = κ_α + d(κ_α) + κ_β` for `α, β < ε₀`, `β > 0`. -/
theorem kappaR1_add {α β : O} (hα : α < ε₀) (hβ0 : 0 < β) (hβ : β < ε₀) :
    kappaR1 (α + β) = kappaR1 α + carlsonDFin (kappaR1 α) + kappaR1 β := by
  rw [kappaR1_add_carlsonDFin_eq_lhVal hα]
  induction β using Ordinal.limitRecOn with
  | zero => exact absurd hβ0 (lt_irrefl 0)
  | add_one β ih =>
    have hβlt : β < ε₀ := (Order.lt_succ β).trans hβ
    have hαβlt : α + β < ε₀ := eps0_add_principal hα hβlt
    rw [← add_assoc, kappaR1_add_one, kappaR1_add_carlsonDFin_eq_lhVal hαβlt,
        lhVal_add (lt_canonicalAnswer_of_le_eps0 hα.le) (lt_canonicalAnswer_of_le_eps0 hβlt.le),
        add_assoc, ← kappaR1_add_carlsonDFin_eq_lhVal hβlt, ← kappaR1_add_one]
  | limit lam hlim ih =>
    have hlim_add : Order.IsSuccLimit (α + lam) := by
      refine ⟨fun hbot => ?_, fun γ hγ => ?_⟩
      · have hpos : 0 < α + lam := lt_of_lt_of_le hlim.pos le_add_self
        exact hpos.ne' (le_antisymm (hbot zero_le) zero_le)
      · have hlt : γ < α + lam := hγ.lt
        by_cases hγα : γ < α
        · have h1 : Order.succ γ ≤ α := Order.succ_le_of_lt hγα
          have hlt' : Order.succ γ < α + lam := h1.trans_lt (lt_add_of_pos_right α hlim.pos)
          exact (Order.lt_succ γ).not_ge (hγ.le_of_lt hlt')
        · have hαγ : α ≤ γ := not_lt.1 hγα
          set δ := γ - α
          have hδlt : δ < lam := by
            have : α + δ < α + lam := by rw [Ordinal.add_sub_cancel_of_le hαγ]; exact hlt
            exact (add_lt_add_iff_left α).1 this
          have hlt' : Order.succ γ < α + lam := by
            rw [Order.succ_eq_add_one, ← Ordinal.add_sub_cancel_of_le hαγ, add_assoc]
            exact (add_lt_add_iff_left α).2 (hlim.add_one_lt hδlt)
          exact (Order.lt_succ γ).not_ge (hγ.le_of_lt hlt')
    rw [kappaR1_limit hlim_add, kappaR1_limit hlim]
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
      dsimp only
      by_cases hξα : ξ ≤ α
      · exact (kappaR1_mono hξα).trans
          ((by rw [← kappaR1_add_carlsonDFin_eq_lhVal hα]; exact le_self_add :
            kappaR1 α ≤ lhVal α).trans le_self_add)
      · have hαξ : α < ξ := not_le.1 hξα
        set δ := ξ - α
        have hδpos : 0 < δ := by
          by_contra h0
          have hd0 : δ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
          have := Ordinal.add_sub_cancel_of_le hαξ.le
          rw [show ξ - α = 0 from hd0, add_zero] at this
          exact hαξ.ne this
        have hδlt : δ < lam := by
          have : α + δ < α + lam := by rw [Ordinal.add_sub_cancel_of_le hαξ.le]; exact hξ
          exact (add_lt_add_iff_left α).1 this
        rw [← Ordinal.add_sub_cancel_of_le hαξ.le, ih δ hδlt hδpos (hδlt.trans hβ)]
        exact add_le_add_right
          (Ordinal.le_iSup (fun x : Set.Iio lam => kappaR1 x.1) ⟨δ, hδlt⟩) (lhVal α)
    · by_contra hnot
      have hlt_sup : (⨆ ξ : Set.Iio (α + lam), kappaR1 ξ.1) <
          lhVal α + ⨆ x : Set.Iio lam, kappaR1 x.1 := lt_of_not_ge hnot
      have hge_lh : lhVal α ≤ ⨆ ξ : Set.Iio (α + lam), kappaR1 ξ.1 := by
        have h1 : α + 1 < α + lam := (add_lt_add_iff_left α).2 (by
          have h := hlim.succ_lt hlim.pos; rwa [Order.succ_eq_add_one, zero_add] at h)
        have hle1 : lhVal α ≤ kappaR1 (α + 1) := by
          rw [kappaR1_add_one, kappaR1_add_carlsonDFin_eq_lhVal hα]; exact Order.le_succ _
        exact hle1.trans (Ordinal.le_iSup (fun ξ : Set.Iio (α + lam) => kappaR1 ξ.1) ⟨α + 1, h1⟩)
      set γ := (⨆ ξ : Set.Iio (α + lam), kappaR1 ξ.1) - lhVal α
      have hγlt : γ < ⨆ x : Set.Iio lam, kappaR1 x.1 := by
        have : lhVal α + γ < lhVal α + ⨆ x : Set.Iio lam, kappaR1 x.1 := by
          rw [Ordinal.add_sub_cancel_of_le hge_lh]; exact hlt_sup
        exact (add_lt_add_iff_left (lhVal α)).1 this
      obtain ⟨⟨δ, hδ⟩, hγδ⟩ := (Ordinal.lt_iSup_iff (f := fun x : Set.Iio lam => kappaR1 x.1)).1 hγlt
      dsimp only at hγδ
      have hδpos : 0 < δ := by
        by_contra h0
        have hd0 : δ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
        rw [hd0, kappaR1_zero] at hγδ
        exact not_lt_of_ge zero_le hγδ
      have hle2 : lhVal α + kappaR1 δ ≤ ⨆ ξ : Set.Iio (α + lam), kappaR1 ξ.1 := by
        rw [← ih δ hδ hδpos (hδ.trans hβ)]
        exact Ordinal.le_iSup (fun ξ : Set.Iio (α + lam) => kappaR1 ξ.1)
          ⟨α + δ, (add_lt_add_iff_left α).2 hδ⟩
      have hlt2 : lhVal α + γ < lhVal α + kappaR1 δ := (add_lt_add_iff_left (lhVal α)).2 hγδ
      rw [Ordinal.add_sub_cancel_of_le hge_lh] at hlt2
      exact hlt2.not_ge hle2

/-- Carlson (1999) Lemma 2.21(1): `d(κ_{α + β}) = d(κ_β)` for `α, β < ε₀`, `β > 0`. -/
theorem carlsonDFin_kappaR1_add {α β : O} (hα : α < ε₀) (hβ0 : 0 < β) (hβ : β < ε₀) :
    carlsonDFin (kappaR1 (α + β)) = carlsonDFin (kappaR1 β) := by
  rw [kappaR1_add hα hβ0 hβ]
  have hkpos : 0 < kappaR1 β := by
    rw [← kappaR1_zero]; exact kappaR1_strictMono hβ0
  exact carlsonDFin_add _ hkpos

/-- Carlson (1999) Lemma 2.21(3): `d(κ_α) = κ_{logend α} + d(κ_{logend α})` for all `α < ε₀`. -/
theorem carlsonDFin_kappaR1_eq_logend {α : O} (hα : α < ε₀) :
    carlsonDFin (kappaR1 α) = kappaR1 (logend α) + carlsonDFin (kappaR1 (logend α)) := by
  rw [kappaR1_add_carlsonDFin_eq_lhVal (logend_lt_eps0 α)]
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hlog0 : logend 0 = 0 := by
      let z : NONote := ⟨0, ONote.NF.zero⟩
      exact logend_note z
    rw [kappaR1_zero, carlsonDFin_zero, hlog0, lhVal_zero]
  | add_one α _ =>
    rw [kappaR1_add_one, carlsonDFin_succ]
    have hlog0 : logend (α + 1) = 0 := by
      have hαlt : α < ε₀ := (Order.lt_succ α).trans hα
      have hd0 : carlsonDFin (α + 1) = 0 := carlsonDFin_succ α
      rw [carlsonDFin_eq_lhVal_logend hα] at hd0
      by_contra hne
      have hpos : 0 < logend (α + 1) := pos_iff_ne_zero.2 hne
      have hle := self_le_lhVal (logend_lt_eps0 (α + 1))
      rw [hd0] at hle
      exact hpos.not_ge hle
    rw [hlog0, lhVal_zero]
  | limit lam hlim _ =>
    obtain ⟨β, hβlt, _, hsplit⟩ := exists_split_of_limit_lt_eps0 hlim hα
    have hpow_pos : 0 < ω ^ logend lam := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hpow_lt : ω ^ logend lam < ε₀ := by
      have hpow_le : ω ^ logend lam ≤ lam := by
        calc ω ^ logend lam ≤ β + ω ^ logend lam := le_add_self
          _ = lam := hsplit
      exact hpow_le.trans_lt hα
    calc carlsonDFin (kappaR1 lam)
        = carlsonDFin (kappaR1 (β + ω ^ logend lam)) := by rw [hsplit]
      _ = carlsonDFin (kappaR1 (ω ^ logend lam)) :=
          carlsonDFin_kappaR1_add (hβlt.trans hα) hpow_pos hpow_lt
      _ = carlsonDFin (ω ^ logend lam) := by rw [kappaR1_omega_opow (logend_lt_eps0 lam)]
      _ = lhVal (logend lam) := carlsonDFin_omega_opow (logend_lt_eps0 lam)

/-- Carlson (1999) Lemma 2.22 (with exact nonzero hypothesis `0 < α < ε₀`):
`d(κ_α) < κ_α` for every `0 < α < ε₀`. -/
theorem carlsonDFin_kappaR1_lt {α : O} (hα0 : 0 < α) (hα : α < ε₀) :
    carlsonDFin (kappaR1 α) < kappaR1 α := by
  induction α using Ordinal.limitRecOn with
  | zero => exact absurd hα0 (lt_irrefl 0)
  | add_one α _ =>
    rw [kappaR1_add_one, carlsonDFin_succ]
    exact lt_of_le_of_lt zero_le (Order.lt_succ _)
  | limit lam hlim _ =>
    obtain ⟨β, hβlt, hepos, hsplit⟩ := exists_split_of_limit_lt_eps0 hlim hα
    set e := logend lam
    have helt : e < ε₀ := logend_lt_eps0 lam
    have hd : carlsonDFin (kappaR1 lam) = lhVal e := by
      rw [carlsonDFin_kappaR1_eq_logend hα, kappaR1_add_carlsonDFin_eq_lhVal helt]
    have hlt_pow : lhVal e < ω ^ e := by
      obtain ⟨en, hen⟩ := exists_note_of_lt_epsilon helt
      rw [← hen, lhVal_eq_principalSum en]
      exact principalSum_repr_lt_omega_opow en.property
    have hpow_le : ω ^ e ≤ kappaR1 lam := by
      rw [← kappaR1_omega_opow helt]
      exact kappaR1_mono (by rw [← hsplit]; exact le_add_self)
    rw [hd]
    exact hlt_pow.trans_le hpow_le

/-- Boundary remark on Carlson (1999) Lemma 2.22: at `α = 0`, `d(κ_0) = 0 = κ_0`,
so the strict inequality `d(κ_α) < κ_α` requires `0 < α`. -/
theorem carlsonDFin_kappaR1_zero_eq :
    carlsonDFin (kappaR1 0) = kappaR1 0 ∧ ¬ carlsonDFin (kappaR1 0) < kappaR1 0 := by
  simp [kappaR1_zero, carlsonDFin_zero]

/-- For every `x < ε₀`, there is a unique `α < ε₀` with `κ_α ≤ x < κ_{α + 1}`. -/
private theorem exists_kappaR1_interval {x : O} (hx : x < ε₀) :
    ∃ α < ε₀, kappaR1 α ≤ x ∧ x < kappaR1 (α + 1) := by
  let S : Set O := {β : O | x < kappaR1 β}
  have hne : S.Nonempty := ⟨ε₀, by change x < kappaR1 ε₀; rw [kappaR1_eps0]; exact hx⟩
  set γ := sInf S
  have hγ_mem : γ ∈ S := csInf_mem hne
  have hγ_le_eps : γ ≤ ε₀ := csInf_le ⟨0, fun _ _ => zero_le⟩
    (by show x < kappaR1 ε₀; rw [kappaR1_eps0]; exact hx)
  have hγ_ne_zero : γ ≠ 0 := by
    intro h0
    have : x < kappaR1 0 := h0 ▸ hγ_mem
    rw [kappaR1_zero] at this
    exact not_lt_of_ge zero_le this
  have hγ_not_lim : ¬ Order.IsSuccLimit γ := by
    intro hlim
    have hxlt : x < ⨆ ξ : Set.Iio γ, kappaR1 ξ.1 := by
      rw [← kappaR1_limit hlim]; exact hγ_mem
    obtain ⟨⟨ξ, hξ⟩, hxξ⟩ := (Ordinal.lt_iSup_iff (f := fun ξ : Set.Iio γ => kappaR1 ξ.1)).1 hxlt
    have hle : γ ≤ ξ := csInf_le ⟨0, fun _ _ => zero_le⟩ hxξ
    exact hξ.not_ge hle
  have hγ_succ : ∃ α : O, γ = α + 1 := by
    have haux : ∀ o : O, o ≠ 0 → ¬ Order.IsSuccLimit o → ∃ α : O, o = α + 1 := by
      intro o
      induction o using Ordinal.limitRecOn with
      | zero => intro h0 _; exact absurd rfl h0
      | add_one α _ => intro _ _; exact ⟨α, rfl⟩
      | limit lam hlim _ => intro _ hnl; exact absurd hlim hnl
    exact haux γ hγ_ne_zero hγ_not_lim
  obtain ⟨α, hγα⟩ := hγ_succ
  have hα1_mem : x < kappaR1 (α + 1) := by rwa [← hγα]
  have hα_lt_eps : α < ε₀ := by
    have h1 : α < γ := by rw [hγα]; exact Order.lt_succ α
    exact h1.trans_le hγ_le_eps
  refine ⟨α, hα_lt_eps, ?_, hα1_mem⟩
  by_contra hnot
  have hlt : x < kappaR1 α := not_le.1 hnot
  have hle : α + 1 ≤ α := by
    rw [← hγα]; exact csInf_le ⟨0, fun _ _ => zero_le⟩ hlt
  exact (Order.lt_succ α).not_ge hle

theorem min1_kappaR1 {α : O} (hα : α ≤ ε₀) : Min1 R1 (kappaR1 α) := by
  intro y hy hr
  have hylt : y < ε₀ := hy.trans_le (by rw [← kappaR1_eps0]; exact kappaR1_mono hα)
  obtain ⟨β, hβlt, hβle, hβgt⟩ := exists_kappaR1_interval hylt
  have hy_le : y ≤ kappaR1 β + carlsonDFin (kappaR1 β) := by
    rw [kappaR1_add_one] at hβgt
    exact Order.le_of_lt_add_one hβgt
  have hR1_βy : R1 (kappaR1 β) y :=
    (global_pureR1_iff _ _).2 ⟨hβle, Or.inr hy_le⟩
  have hR1_βα : R1 (kappaR1 β) (kappaR1 α) := R1_trans hR1_βy hr
  have hnt : carlsonD (kappaR1 β) ≠ ⊤ := by
    intro htop
    obtain ⟨ν, hν, heq⟩ := (carlsonD_eq_top_iff _).1 htop
    have hge : ε₀ ≤ kappaR1 β := by
      rw [heq]; simpa using mul_le_mul_right (Order.one_le_iff_pos.2 hν) ε₀
    exact (kappaR1_lt_eps0 hβlt).not_ge hge
  have hκα_le : kappaR1 α ≤ kappaR1 β + carlsonDFin (kappaR1 β) :=
    (global_isGreatest_of_ne_top hnt).2 hR1_βα
  have hβα : β < α := kappaR1_strictMono.lt_iff_lt.1 (hβle.trans_lt hy)
  have hβ1_le : kappaR1 (β + 1) ≤ kappaR1 α := kappaR1_mono (Order.add_one_le_of_lt hβα)
  rw [kappaR1_add_one] at hβ1_le
  exact (Order.lt_succ (kappaR1 β + carlsonDFin (kappaR1 β))).not_ge (hβ1_le.trans hκα_le)

theorem exists_kappaR1_of_min1 {x : O} (hx : x < ε₀) (hmin : Min1 R1 x) :
    ∃ α < ε₀, kappaR1 α = x := by
  obtain ⟨α, hαlt, hle, hgt⟩ := exists_kappaR1_interval hx
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [kappaR1_add_one] at hgt
    have hxle : x ≤ kappaR1 α + carlsonDFin (kappaR1 α) := Order.le_of_lt_add_one hgt
    have hR1 : R1 (kappaR1 α) x := (global_pureR1_iff _ _).2 ⟨hlt.le, Or.inr hxle⟩
    exact absurd hR1 (hmin (kappaR1 α) hlt)
  · exact ⟨α, hαlt, rfl⟩

/-- Carlson (1999) Lemma 2.7 for pure `R₁`: for every `α ≤ ε₀`, `kappaR1 α` is the
`α`-th `≤₁`-minimal ordinal (`IsKappaIndex R1 (kappaR1 α) α`). -/
theorem kappaR1_isKappaIndex {α : O} (hα : α ≤ ε₀) :
    IsKappaIndex R1 (kappaR1 α) α := by
  refine ⟨min1_kappaR1 hα, ⟨?_⟩⟩
  have hsurj : ∀ y : {κ : O // Min1 R1 κ ∧ κ < kappaR1 α},
      ∃ ξ : Set.Iio α, kappaR1 ξ.1 = y.1 := by
    rintro ⟨y, hmin, hylt⟩
    have hyeps : y < ε₀ := hylt.trans_le (by rw [← kappaR1_eps0]; exact kappaR1_mono hα)
    obtain ⟨ξ, _, rfl⟩ := exists_kappaR1_of_min1 hyeps hmin
    exact ⟨⟨ξ, kappaR1_strictMono.lt_iff_lt.1 hylt⟩, rfl⟩
  let toFun : {κ : O // Min1 R1 κ ∧ κ < kappaR1 α} → Set.Iio α :=
    fun y => (hsurj y).choose
  let invFun : Set.Iio α → {κ : O // Min1 R1 κ ∧ κ < kappaR1 α} :=
    fun ξ => ⟨kappaR1 ξ.1, min1_kappaR1 (ξ.2.le.trans hα), kappaR1_strictMono ξ.2⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun y => Subtype.ext (hsurj y).choose_spec
      right_inv := fun ξ => Subtype.ext (kappaR1_strictMono.injective (hsurj (invFun ξ)).choose_spec)
      map_rel_iff' := fun {y₁ y₂} => by
        change (toFun y₁).1 ≤ (toFun y₂).1 ↔ y₁.1 ≤ y₂.1
        rw [← kappaR1_strictMono.le_iff_le, (hsurj y₁).choose_spec, (hsurj y₂).choose_spec] }

/-- Carlson (1999) Lemma 2.7 against `OriginalProblems.Patterns.presents (· ≤ 1) false`. -/
theorem kappaR1_isKappaIndex_presents {rows : Rows} (hp : presents (· ≤ 1) false rows)
    {α : O} (hα : α ≤ ε₀) :
    IsKappaIndex (rows 1) (kappaR1 α) α := by
  have heq : rows 1 = R1 := funext fun x => funext fun y => propext (pureR1_rows1_iff hp x y)
  rw [heq]
  exact kappaR1_isKappaIndex hα

/-! ### 5. Carlson (1999) §3: Computable Structure `(ε₀ · ω, <, ≤₁)` & Decidable Checks -/

/-- Exact notation `ε₀ · mul + rem` for ordinals below `ε₀ · ω` (Carlson 1999 §3). -/
structure EpsMulNote where
  mul : ℕ
  rem : NONote
  deriving DecidableEq

namespace EpsMulNote

/-- Ordinal denotation `ε₀ · mul + rem.repr` in `[0, ε₀ · ω)`. -/
noncomputable def repr (x : EpsMulNote) : O :=
  ε₀ * (x.mul : O) + x.rem.repr

/-- Computable strict order `<` on `EpsMulNote`. -/
def ltBool (x y : EpsMulNote) : Bool :=
  decide (x.mul < y.mul) || (decide (x.mul = y.mul) && (ONote.cmp x.rem.val y.rem.val == Ordering.lt))

/-- Computable weak order `≤` on `EpsMulNote`. -/
def leBool (x y : EpsMulNote) : Bool :=
  decide (x.mul < y.mul) || (decide (x.mul = y.mul) && (ONote.cmp x.rem.val y.rem.val != Ordering.gt))

/-- Computable decision procedure for pure `R₁` (`≤₁`) on `ε₀ · ω`. -/
def r1Check (x y : EpsMulNote) : Bool :=
  if x.mul > 0 && (x.rem.val == ONote.zero) then
    x.leBool y
  else
    decide (x.mul = y.mul) && R1Calculator.intervalCheck x.rem y.rem

theorem repr_lt (x : EpsMulNote) : x.repr < ε₀ * ω := by
  unfold repr
  have hrem : x.rem.repr < ε₀ := note_repr_lt_epsilon x.rem.val
  have h1 : ε₀ * (x.mul : O) + x.rem.repr < ε₀ * (x.mul : O) + ε₀ :=
    (add_lt_add_iff_left (ε₀ * (x.mul : O))).2 hrem
  have h2 : ε₀ * (x.mul : O) + ε₀ = ε₀ * ((x.mul + 1 : ℕ) : O) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [h2] at h1
  exact h1.trans (mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) eps0_pos)

theorem surj {α : O} (hα : α < ε₀ * ω) : ∃ x : EpsMulNote, x.repr = α := by
  have hq : α / ε₀ < ω := (Ordinal.lt_mul_iff_div_lt eps0_ne_zero).1 hα
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hq
  obtain ⟨r, hr⟩ := exists_note_of_lt_epsilon (mod_eps0_lt α)
  refine ⟨⟨m, r⟩, ?_⟩
  unfold repr
  rw [← hm, hr, div_add_mod_eps0]

theorem ltBool_iff (x y : EpsMulNote) : x.ltBool y = true ↔ x.repr < y.repr := by
  unfold ltBool repr
  haveI : ONote.NF x.rem.val := x.rem.property
  haveI : ONote.NF y.rem.val := y.rem.property
  have hcmp : (ONote.cmp x.rem.val y.rem.val == Ordering.lt) = true ↔ x.rem.repr < y.rem.repr := by
    rw [beq_iff_eq]
    have hc := ONote.cmp_compares x.rem.val y.rem.val
    cases h : ONote.cmp x.rem.val y.rem.val <;> simp only [h] at hc ⊢
    · exact iff_of_true trivial (ONote.lt_def.1 hc)
    · have heq : x.rem.repr = y.rem.repr := congrArg ONote.repr hc
      exact iff_of_false (by decide) (by rw [heq]; exact lt_irrefl _)
    · exact iff_of_false (by decide) (not_lt_of_ge (ONote.lt_def.1 hc).le)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hcmp]
  constructor
  · rintro (hmn | ⟨hm, hrem⟩)
    · have hm1 : ((x.mul + 1 : ℕ) : O) ≤ (y.mul : O) := Nat.cast_le.2 hmn
      have h1 : ε₀ * (x.mul : O) + x.rem.repr < ε₀ * ((x.mul + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).2 (note_repr_lt_epsilon x.rem.val)
      exact h1.trans_le ((mul_le_mul_right hm1 ε₀).trans le_self_add)
    · rw [hm]
      exact (add_lt_add_iff_left _).2 hrem
  · intro hlt
    rcases lt_trichotomy x.mul y.mul with hlt_m | heq_m | hgt_m
    · exact Or.inl hlt_m
    · rw [heq_m] at hlt
      exact Or.inr ⟨heq_m, (add_lt_add_iff_left _).1 hlt⟩
    · have hm1 : ((y.mul + 1 : ℕ) : O) ≤ (x.mul : O) := Nat.cast_le.2 hgt_m
      have h1 : ε₀ * (y.mul : O) + y.rem.repr < ε₀ * ((y.mul + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).2 (note_repr_lt_epsilon y.rem.val)
      have hge : ε₀ * (y.mul : O) + y.rem.repr < ε₀ * (x.mul : O) + x.rem.repr :=
        h1.trans_le ((mul_le_mul_right hm1 ε₀).trans le_self_add)
      exact absurd (hlt.trans hge) (lt_irrefl _)

theorem leBool_iff (x y : EpsMulNote) : x.leBool y = true ↔ x.repr ≤ y.repr := by
  unfold leBool repr
  haveI : ONote.NF x.rem.val := x.rem.property
  haveI : ONote.NF y.rem.val := y.rem.property
  have hcmp : (ONote.cmp x.rem.val y.rem.val != Ordering.gt) = true ↔ x.rem.repr ≤ y.rem.repr := by
    rw [bne_iff_ne]
    have hc := ONote.cmp_compares x.rem.val y.rem.val
    cases h : ONote.cmp x.rem.val y.rem.val <;> simp only [h] at hc ⊢
    · exact iff_of_true (by decide) (ONote.lt_def.1 hc).le
    · have heq : x.rem.repr = y.rem.repr := congrArg ONote.repr hc
      exact iff_of_true (by decide) heq.le
    · exact iff_of_false (by decide) (not_le_of_gt (ONote.lt_def.1 hc))
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hcmp]
  constructor
  · rintro (hmn | ⟨hm, hrem⟩)
    · have hm1 : ((x.mul + 1 : ℕ) : O) ≤ (y.mul : O) := Nat.cast_le.2 hmn
      have h1 : ε₀ * (x.mul : O) + x.rem.repr < ε₀ * ((x.mul + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).2 (note_repr_lt_epsilon x.rem.val)
      exact (h1.trans_le ((mul_le_mul_right hm1 ε₀).trans le_self_add)).le
    · rw [hm]
      exact add_le_add_right hrem _
  · intro hle
    rcases lt_trichotomy x.mul y.mul with hlt_m | heq_m | hgt_m
    · exact Or.inl hlt_m
    · rw [heq_m] at hle
      exact Or.inr ⟨heq_m, (add_le_add_iff_left _).1 hle⟩
    · have hm1 : ((y.mul + 1 : ℕ) : O) ≤ (x.mul : O) := Nat.cast_le.2 hgt_m
      have h1 : ε₀ * (y.mul : O) + y.rem.repr < ε₀ * ((y.mul + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).2 (note_repr_lt_epsilon y.rem.val)
      have hgt : ε₀ * (y.mul : O) + y.rem.repr < ε₀ * (x.mul : O) + x.rem.repr :=
        h1.trans_le ((mul_le_mul_right hm1 ε₀).trans le_self_add)
      exact absurd hle (not_le_of_gt hgt)

/-- Soundness & completeness of the computable `≤₁` decision procedure on `ε₀ · ω` (Carlson 1999 §3). -/
theorem r1Check_iff (x y : EpsMulNote) : x.r1Check y = true ↔ R1 x.repr y.repr := by
  unfold r1Check
  rw [global_pureR1_iff]
  by_cases htop : x.mul > 0 ∧ x.rem.val = ONote.zero
  · have hcond : (x.mul > 0 && (x.rem.val == ONote.zero)) = true := by
      simp [htop.1, htop.2]
    rw [if_pos hcond, leBool_iff]
    have hxrepr : x.repr = ε₀ * (x.mul : O) := by
      unfold repr; change ε₀ * (x.mul : O) + x.rem.val.repr = _; rw [htop.2]; simp
    have hDtop : carlsonD x.repr = ⊤ := by
      rw [hxrepr]
      have hmpos : (0 : O) < (x.mul : O) := by
        rw [show (0 : O) = ((0 : ℕ) : O) by simp, Nat.cast_lt]
        exact htop.1
      exact carlsonD_eps0_mul hmpos
    simp [hDtop]
  · have hcond : ¬ (x.mul > 0 && (x.rem.val == ONote.zero)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact htop
    rw [if_neg hcond]
    have hDnt : carlsonD x.repr ≠ ⊤ := by
      unfold repr
      by_cases hm0 : x.mul = 0
      · rw [hm0, Nat.cast_zero, mul_zero, zero_add]
        intro ht
        obtain ⟨ν, hν, heq⟩ := (carlsonD_eq_top_iff _).1 ht
        have hge : ε₀ ≤ x.rem.repr := by
          rw [heq]; simpa using mul_le_mul_right (Order.one_le_iff_pos.2 hν) ε₀
        exact (note_repr_lt_epsilon x.rem.val).not_ge hge
      · have hmpos : 0 < x.mul := Nat.pos_of_ne_zero hm0
        have hrne : x.rem.val ≠ ONote.zero := fun h0 => htop ⟨hmpos, h0⟩
        have hrpos : 0 < x.rem.repr := by
          change 0 < x.rem.val.repr
          cases hv : x.rem.val with
          | zero => exact absurd hv hrne
          | oadd e n b =>
            change 0 < ω ^ e.repr * (n.val : O) + b.repr
            have hnpos : (0 : O) < (n.val : O) := by
              rw [show (0 : O) = ((0 : ℕ) : O) by simp, Nat.cast_lt]
              exact n.pos
            exact lt_of_lt_of_le (mul_pos (Ordinal.opow_pos _ Ordinal.omega0_pos) hnpos)
              le_self_add
        rw [carlsonD_eps0_mul_add hrpos (note_repr_lt_epsilon x.rem.val)]
        exact WithTop.coe_ne_top
    simp only [hDnt, false_or, Bool.and_eq_true, decide_eq_true_eq]
    rw [intervalCheck_iff_R1 x.rem y.rem, PureR1.endpoint_semantic x.rem y.rem.repr,
        ← add_carlsonDFin_note x.rem]
    unfold repr
    have hxrem_lt : x.rem.repr < ε₀ := note_repr_lt_epsilon x.rem.val
    rw [carlsonDFin_eps0_mul_add hxrem_lt, add_assoc]
    have hend_lt : x.rem.repr + carlsonDFin x.rem.repr < ε₀ := by
      rw [add_carlsonDFin_note x.rem]; exact note_repr_lt_epsilon _
    constructor
    · rintro ⟨hm, h1, h2⟩
      rw [hm]
      exact ⟨add_le_add_right h1 _, add_le_add_right h2 _⟩
    · rintro ⟨h1, h2⟩
      have hm_eq : x.mul = y.mul := by
        rcases lt_trichotomy x.mul y.mul with hlt_m | heq_m | hgt_m
        · have hm1 : ((x.mul + 1 : ℕ) : O) ≤ (y.mul : O) := Nat.cast_le.2 hlt_m
          have hlt : ε₀ * (x.mul : O) + (x.rem.repr + carlsonDFin x.rem.repr) <
              ε₀ * ((x.mul + 1 : ℕ) : O) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            exact (add_lt_add_iff_left _).2 hend_lt
          have hlt' : ε₀ * (x.mul : O) + (x.rem.repr + carlsonDFin x.rem.repr) <
              ε₀ * (y.mul : O) + y.rem.repr :=
            hlt.trans_le ((mul_le_mul_right hm1 ε₀).trans le_self_add)
          exact absurd h2 (not_le_of_gt hlt')
        · exact heq_m
        · have hm1 : ((y.mul + 1 : ℕ) : O) ≤ (x.mul : O) := Nat.cast_le.2 hgt_m
          have hlt : ε₀ * (y.mul : O) + y.rem.repr < ε₀ * ((y.mul + 1 : ℕ) : O) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            exact (add_lt_add_iff_left _).2 (note_repr_lt_epsilon y.rem.val)
          have hlt' : ε₀ * (y.mul : O) + y.rem.repr < ε₀ * (x.mul : O) + x.rem.repr :=
            hlt.trans_le ((mul_le_mul_right hm1 ε₀).trans le_self_add)
          exact absurd h1 (not_le_of_gt hlt')
      rw [hm_eq] at h1 h2
      exact ⟨hm_eq, (add_le_add_iff_left _).1 h1, (add_le_add_iff_left _).1 h2⟩

theorem r1Check_presents_iff {rows : Rows} (hp : presents (· ≤ 1) false rows)
    (x y : EpsMulNote) :
    x.r1Check y = true ↔ rows 1 x.repr y.repr := by
  rw [r1Check_iff, pureR1_rows1_iff hp]

end EpsMulNote

/-! ### 6. Executable `by decide` Checks (Below and Above `ε₀`) -/

private def nfZero : NONote := ⟨ONote.zero, ONote.NF.zero⟩
private def nfNat (n : ℕ) : NONote := ⟨ONote.ofNat n, ONote.nf_ofNat n⟩
private def nfOmega : NONote :=
  ⟨ONote.oadd (ONote.ofNat 1) 1 .zero, ONote.NF.oadd (ONote.nf_ofNat 1) 1 ONote.NFBelow.zero⟩
private def nfOmegaPlus1 : NONote :=
  ⟨nfOmega.val + ONote.ofNat 1, by
    haveI : ONote.NF nfOmega.val := nfOmega.property
    haveI : ONote.NF (ONote.ofNat 1) := ONote.nf_ofNat 1
    exact inferInstance⟩
private def nfOmegaPlus2 : NONote :=
  ⟨nfOmega.val + ONote.ofNat 2, by
    haveI : ONote.NF nfOmega.val := nfOmega.property
    haveI : ONote.NF (ONote.ofNat 2) := ONote.nf_ofNat 2
    exact inferInstance⟩
private def nfOmegaSq : NONote :=
  ⟨ONote.oadd (ONote.ofNat 2) 1 .zero, ONote.NF.oadd (ONote.nf_ofNat 2) 1 ONote.NFBelow.zero⟩
private def nfOmegaSqPlus2 : NONote :=
  ⟨nfOmegaSq.val + ONote.ofNat 2, by
    haveI : ONote.NF nfOmegaSq.val := nfOmegaSq.property
    haveI : ONote.NF (ONote.ofNat 2) := ONote.nf_ofNat 2
    exact inferInstance⟩
private def nfOmegaSqPlus3 : NONote :=
  ⟨nfOmegaSq.val + ONote.ofNat 3, by
    haveI : ONote.NF nfOmegaSq.val := nfOmegaSq.property
    haveI : ONote.NF (ONote.ofNat 3) := ONote.nf_ofNat 3
    exact inferInstance⟩
private def nfOmegaPowOmega : NONote :=
  ⟨ONote.oadd nfOmega.val 1 .zero, ONote.NF.oadd nfOmega.property 1 ONote.NFBelow.zero⟩

-- Below `ε₀`: direct `R1Calculator.endpoint` and `R1Calculator.intervalCheck` checks (`by decide`)
theorem check_endpoint_omega : R1Calculator.endpoint nfOmega.val = nfOmegaPlus1.val := by decide
theorem check_endpoint_omega_sq : R1Calculator.endpoint nfOmegaSq.val = nfOmegaSqPlus2.val := by decide
theorem check_interval_omega_ok : R1Calculator.intervalCheck nfOmega nfOmegaPlus1 = true := by decide
theorem check_interval_omega_no : R1Calculator.intervalCheck nfOmega nfOmegaPlus2 = false := by decide
theorem check_interval_omega_sq_ok : R1Calculator.intervalCheck nfOmegaSq nfOmegaSqPlus2 = true := by decide
theorem check_interval_omega_sq_no : R1Calculator.intervalCheck nfOmegaSq nfOmegaSqPlus3 = false := by decide

-- At and above `ε₀`: computable `(ε₀ · ω, <, ≤₁)` checks (`by decide`)
theorem check_eps0_reaches_eps0_plus_omega_sq :
    EpsMulNote.r1Check ⟨1, nfZero⟩ ⟨1, nfOmegaSq⟩ = true := by decide
theorem check_eps0_reaches_eps0_mul2_plus_wpoww :
    EpsMulNote.r1Check ⟨1, nfZero⟩ ⟨2, nfOmegaPowOmega⟩ = true := by decide
theorem check_eps0_plus_omega_reaches_plus1 :
    EpsMulNote.r1Check ⟨1, nfOmega⟩ ⟨1, nfOmegaPlus1⟩ = true := by decide
theorem check_eps0_plus_omega_not_reaches_plus2 :
    EpsMulNote.r1Check ⟨1, nfOmega⟩ ⟨1, nfOmegaPlus2⟩ = false := by decide
theorem check_eps0_plus_omega_sq_reaches_plus2 :
    EpsMulNote.r1Check ⟨1, nfOmegaSq⟩ ⟨1, nfOmegaSqPlus2⟩ = true := by decide
theorem check_eps0_plus_omega_sq_not_reaches_plus3 :
    EpsMulNote.r1Check ⟨1, nfOmegaSq⟩ ⟨1, nfOmegaSqPlus3⟩ = false := by decide
theorem check_eps0_plus_omega_sq_not_reaches_eps0_mul2 :
    EpsMulNote.r1Check ⟨1, nfOmegaSq⟩ ⟨2, nfZero⟩ = false := by decide
theorem check_eps0_mul2_reaches_eps0_mul5_plus_wpoww :
    EpsMulNote.r1Check ⟨2, nfZero⟩ ⟨5, nfOmegaPowOmega⟩ = true := by decide

end LogicUnity.CrossRepo.RnCarlson1999GlobalR1

#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.carlsonD_add
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.shift_iso_of_unbounded
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.epsilon_mul_unbounded
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.global_pureR1_iff
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.global_presents_r1_iff
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.kappaR1_add
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.carlsonDFin_kappaR1_add
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.carlsonDFin_kappaR1_eq_logend
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.carlsonDFin_kappaR1_lt
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.kappaR1_omega_opow
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.kappaR1_isKappaIndex_presents
#print axioms LogicUnity.CrossRepo.RnCarlson1999GlobalR1.EpsMulNote.r1Check_presents_iff
