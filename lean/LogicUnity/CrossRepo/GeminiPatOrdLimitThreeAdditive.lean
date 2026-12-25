import LogicUnity.CrossRepo.RoadPatMatRefl

/-!
# Row 35 (`limit-three`): Negative Resolution for ALL Presentations `presents A b R` (Including Additive `b = true`)

Settles the open additive case (`b = true`) of Row 35 (`limit-three`, `lanes/main/BLOCKED-OPUS56.md`
row 35 and `lanes/main/agents-2026-12-23/pattern-order/NOTE.md` section 8) and gives a uniform,
presentation-independent proof for **both** pure (`b = false`) and additive (`b = true`)
presentations `presents A b R`, for all `m ≥ 3` and `1 ≤ k ≤ m`, without relying on
`canonicalValue` or `coreAgreement`.

## General laws proved (all `b : Bool`, all `m ≥ 1`)
1. `row_left_of_both`: `a ≤ δ → R m a γ → R m δ γ → R m a δ`.
2. `row_iSup_of_chain`: if `δ : ℕ → O` is strictly increasing below `γ` with `∀ t, R m (δ t) γ`,
   then `R m (⨆ t, δ t) γ` (Tarski–Vaught union of a `Σ_m`-elementary `ω`-chain).
3. `exists_row_between_alephOne`: for every `α₀ < (Cardinal.aleph 1).ord`, there exists `β` with
   `α₀ < β < (Cardinal.aleph 1).ord` and `R m β (Cardinal.aleph 1).ord`
   (downward Löwenheim–Skolem below `ω₁` for arbitrary `presents A b R`).

## Main Row 35 theorems (all `b : Bool`, including additive `b = true`)
4. `limitOfRowMWithSucc_nonempty_all`: `LimitOfRowMWithSucc R m k` is nonempty (with a witness
   below `ω₁`) in every presentation `presents A b R` (`b : Bool`) with `m ≥ 3`, `1 ≤ k ≤ m`,
   `A 1, …, A m`.
5. `rowM_limit_with_rowK_succ_false_all`: negative resolution for all `b : Bool`, `m ≥ 3`, `1 ≤ k ≤ m`.
6. `rowThree_limit_with_rowThree_succ_false_all`: strong form (`R 3 β γ ∧ R 2 β γ ∧ ¬ R 3 a β`)
   for every `presents A b R` (`b : Bool`) with `A 1, A 2, A 3`.
7. `rowThree_limit_with_rowTwo_succ_false_canon3_add` and
   `rowThree_limit_with_rowTwo_succ_false_canonAll_add`: exact canonical additive specializations
   for `canon (· ≤ 3) true` and `canon (fun _ => True) true`.
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)

private abbrev O := Ordinal.{0}
private abbrev PatMatrix := OriginalProblems.Patterns.Matrix
private noncomputable abbrev omegaOne : O := (Cardinal.aleph 1).ord

/-! ### 1. Countability of `PatMatrix` and scope congruence for `sigma` -/

private def matrixToNat : PatMatrix → ℕ
  | .eqn i j => Nat.pair 0 (Nat.pair i j)
  | .le i j => Nat.pair 1 (Nat.pair i j)
  | .row k i j => Nat.pair 2 (Nat.pair k (Nat.pair i j))
  | .add i j k => Nat.pair 3 (Nat.pair i (Nat.pair j k))
  | .neg p => Nat.pair 4 (matrixToNat p)
  | .conj p q => Nat.pair 5 (Nat.pair (matrixToNat p) (matrixToNat q))

private lemma matrixToNat_injective : Function.Injective matrixToNat := by
  intro p q h
  induction p generalizing q with
  | eqn i j =>
    cases q <;> simp only [matrixToNat, Nat.pair_eq_pair] at h
    · obtain ⟨_, rfl, rfl⟩ := h; rfl
    all_goals omega
  | le i j =>
    cases q <;> simp only [matrixToNat, Nat.pair_eq_pair] at h
    case le => obtain ⟨_, rfl, rfl⟩ := h; rfl
    all_goals omega
  | row k i j =>
    cases q <;> simp only [matrixToNat, Nat.pair_eq_pair] at h
    case row => obtain ⟨_, rfl, rfl, rfl⟩ := h; rfl
    all_goals omega
  | add i j k =>
    cases q <;> simp only [matrixToNat, Nat.pair_eq_pair] at h
    case add => obtain ⟨_, rfl, rfl, rfl⟩ := h; rfl
    all_goals omega
  | neg p ih =>
    cases q <;> simp only [matrixToNat, Nat.pair_eq_pair] at h
    case neg => exact congrArg OriginalProblems.Patterns.Matrix.neg (ih h.2)
    all_goals omega
  | conj p₁ p₂ ih₁ ih₂ =>
    cases q <;> simp only [matrixToNat, Nat.pair_eq_pair] at h
    case conj =>
      exact congrArg₂ OriginalProblems.Patterns.Matrix.conj (ih₁ h.2.1) (ih₂ h.2.2)
    all_goals omega

private instance : Countable PatMatrix :=
  Function.Injective.countable matrixToNat_injective

private lemma eval_congr_inScope {R : Rows} {A : ℕ → Prop} {b : Bool} :
    ∀ (p : PatMatrix) {n : ℕ} (_ : p.inScope n) {v v' : ℕ → O} (_ : ∀ i < n, v i = v' i),
      p.eval R A b v ↔ p.eval R A b v'
  | .eqn i j, _, hs, _, _, hv => by
    simp only [OriginalProblems.Patterns.Matrix.inScope] at hs
    simp only [OriginalProblems.Patterns.Matrix.eval, hv i hs.1, hv j hs.2]
  | .le i j, _, hs, _, _, hv => by
    simp only [OriginalProblems.Patterns.Matrix.inScope] at hs
    simp only [OriginalProblems.Patterns.Matrix.eval, hv i hs.1, hv j hs.2]
  | .row k i j, _, hs, _, _, hv => by
    simp only [OriginalProblems.Patterns.Matrix.inScope] at hs
    simp only [OriginalProblems.Patterns.Matrix.eval, hv i hs.1, hv j hs.2]
  | .add i j k, _, hs, _, _, hv => by
    simp only [OriginalProblems.Patterns.Matrix.inScope] at hs
    simp only [OriginalProblems.Patterns.Matrix.eval, hv i hs.1, hv j hs.2.1, hv k hs.2.2]
  | .neg p, _, hs, _, _, hv =>
    not_congr (eval_congr_inScope p hs hv)
  | .conj p q, _, hs, _, _, hv =>
    and_congr (eval_congr_inScope p hs.1 hv) (eval_congr_inScope q hs.2 hv)

private lemma sigma_congr_inScope {R : Rows} {A : ℕ → Prop} {b : Bool} (L : O) (p : PatMatrix) :
    ∀ (bs : List ℕ) {n : ℕ} (_ : p.inScope (bs.sum + n)) {v v' : ℕ → O}
      (_ : ∀ i < n, v i = v' i),
      sigma R A b L p bs v ↔ sigma R A b L p bs v'
  | [], _, hs, _, _, hv => eval_congr_inScope p (by simpa using hs) hv
  | k :: bs, n, hs, v, v', hv => by
    simp only [sigma]
    refine exists_congr fun w => and_congr_right fun _ => not_congr ?_
    have hs' : p.inScope (bs.sum + (k + n)) := by
      have : bs.sum + (k + n) = (k :: bs).sum + n := by simp; omega
      rwa [this]
    refine sigma_congr_inScope L p bs hs' fun i hi => ?_
    by_cases hik : i < k
    · simp [hik]
    · simp only [hik, ↓reduceDIte]
      exact hv (i - k) (by omega)

/-! ### 2. General laws: `row_left_of_both` and Tarski–Vaught `ω`-chain union (`row_iSup_of_chain`) -/

/-- If `a ≤ δ`, `R m a γ`, and `R m δ γ`, then `R m a δ` (both pure and additive). -/
theorem row_left_of_both {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 1 ≤ m) (hAm : A m)
    {a δ γ : O} (haδ : a ≤ δ) (hRaγ : R m a γ) (hRδγ : R m δ γ) :
    R m a δ := by
  have Ha := (hR.2 m hm hAm a γ).1 hRaγ
  have Hδ := (hR.2 m hm hAm δ γ).1 hRδγ
  refine (hR.2 m hm hAm a δ).2 ⟨haδ, fun bs hbs n p hp v hv => ?_⟩
  exact (Ha.2 bs hbs n p hp v hv).trans
    (Hδ.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le haδ).symm

private lemma exists_nat_lt_of_lt_iSup {δ : ℕ → O} (hmono : StrictMono δ)
    {n : ℕ} {v : ℕ → O} (hv : ∀ i < n, v i < ⨆ t, δ t) :
    ∃ t : ℕ, ∀ i < n, v i < δ t := by
  induction n with
  | zero => exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨t₁, ht₁⟩ := ih fun i hi => hv i (Nat.lt_succ_of_lt hi)
    obtain ⟨t₂, ht₂⟩ := Ordinal.lt_iSup_iff.mp (hv n (Nat.lt_succ_self n))
    refine ⟨max t₁ t₂, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact (ht₁ i hi').trans_le (hmono.monotone (le_max_left t₁ t₂))
    · exact ht₂.trans_le (hmono.monotone (le_max_right t₁ t₂))

private lemma push_lt_of {k n : ℕ} {bd : O} {w : Fin k → O} {v : ℕ → O}
    (hw : ∀ j, w j < bd) (hv : ∀ i < n, v i < bd) :
    ∀ i < k + n, push k w v i < bd := by
  intro i hi
  unfold push
  split
  · exact hw _
  · exact hv _ (by omega)

/-- **Tarski–Vaught union of a `Σ_m`-elementary `ω`-chain** (both pure `b = false` and additive `b = true`).
If `δ : ℕ → O` is strictly increasing below `γ` with `R m (δ t) γ` for all `t`, then
`R m (⨆ t, δ t) γ`. -/
theorem row_iSup_of_chain {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 1 ≤ m) (hAm : A m)
    {δ : ℕ → O} {γ : O} (hmono : StrictMono δ)
    (hlt : ∀ t, δ t < γ) (hchain : ∀ t, R m (δ t) γ) :
    R m (⨆ t, δ t) γ := by
  let β := ⨆ t, δ t
  have hβγ : β ≤ γ := Ordinal.iSup_le fun t => (hlt t).le
  have hδ_lt_β : ∀ t, δ t < β := fun t =>
    (hmono (Nat.lt_succ_self t)).trans_le (Ordinal.le_iSup δ (t + 1))
  have hiff : ∀ (bs : List ℕ), bs.length ≤ m →
      ∀ (n : ℕ) (p : PatMatrix), p.inScope (bs.sum + n) →
        ∀ (v : ℕ → O), (∀ i < n, v i < β) →
          (sigma R A b β p bs v ↔ sigma R A b γ p bs v) := by
    intro bs
    induction bs with
    | nil => intro _ _ _ _ _ _; exact Iff.rfl
    | cons k bs ih =>
      intro hlen n p hp v hv
      have hbs_len : bs.length ≤ m := by simp at hlen; omega
      have hp' : p.inScope (bs.sum + (k + n)) := by
        have : bs.sum + (k + n) = (k :: bs).sum + n := by simp; omega
        rwa [this]
      constructor
      · rintro ⟨w, hw, hnot⟩
        refine ⟨w, fun j => (hw j).trans_le hβγ, fun hγ => hnot ?_⟩
        exact (ih hbs_len (k + n) p hp' (push k w v) (push_lt_of hw hv)).2 hγ
      · intro hγ
        obtain ⟨t, ht⟩ := exists_nat_lt_of_lt_iSup hmono hv
        have hδt := (((hR.2 m hm hAm (δ t) γ).1 (hchain t)).2 (k :: bs) hlen n p hp v ht).2 hγ
        rcases hδt with ⟨w, hw, hnot⟩
        have hpw_δ : ∀ i < k + n, push k w v i < δ t := push_lt_of hw ht
        have hnot_γ : ¬ sigma R A b γ p bs (push k w v) := fun hγ_bs =>
          hnot ((((hR.2 m hm hAm (δ t) γ).1 (hchain t)).2 bs hbs_len (k + n) p hp'
            (push k w v) hpw_δ).2 hγ_bs)
        have hw_β : ∀ j, w j < β := fun j => (hw j).trans (hδ_lt_β t)
        exact ⟨w, hw_β, fun hβ_bs =>
          hnot_γ ((ih hbs_len (k + n) p hp' (push k w v) (push_lt_of hw_β hv)).1 hβ_bs)⟩
  exact (hR.2 m hm hAm β γ).2 ⟨hβγ, hiff⟩

/-! ### 3. Downward Löwenheim–Skolem below `ω₁` for arbitrary `presents A b R` -/

private lemma countable_Iio_of_lt_omegaOne {α : O} (hα : α < omegaOne) :
    Countable (Set.Iio α) := by
  have hcard : α.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hα
  have hle : α.card ≤ Cardinal.aleph0 := by
    have h1 : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
      simp
    rw [← h1] at hcard
    exact Order.le_of_lt_succ hcard
  have hmk : Cardinal.mk (Set.Iio α) = Cardinal.lift.{1, 0} α.card :=
    Cardinal.mk_Iio_ordinal α
  rw [← Cardinal.mk_le_aleph0_iff, hmk]
  simpa using Cardinal.lift_le.{1, 0}.mpr hle

private lemma iSup_lt_omegaOne.{v} {ι : Type v} [Countable ι] {f : ι → O}
    (hf : ∀ i, f i < omegaOne) :
    (⨆ i, f i) < omegaOne := by
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · have hreg : (Cardinal.aleph 1).IsRegular := Cardinal.isRegular_aleph_one
    rw [← Ordinal.lift_cof, hreg.cof_ord]
    have hmk : Cardinal.mk ι ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hlt : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := by
      rw [← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
    have h1 : Cardinal.lift.{0, v} (Cardinal.mk ι) ≤ Cardinal.aleph0 := by
      rw [← Cardinal.lift_aleph0.{0, v}]
      exact Cardinal.lift_le.{0, v}.mpr hmk
    have h2 : Cardinal.aleph0 < Cardinal.lift.{v, 0} (Cardinal.aleph.{0} 1) := by
      rw [← Cardinal.lift_aleph0.{v, 0}]
      exact Cardinal.lift_lt.{0, v}.mpr hlt
    exact h1.trans_lt h2
  · exact hf

private lemma add_one_lt_omegaOne {α : O} (hα : α < omegaOne) : α + 1 < omegaOne := by
  rw [Cardinal.lt_ord] at hα ⊢
  have h1 : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
    simp
  have hle : α.card ≤ Cardinal.aleph0 := by
    rw [← h1] at hα
    exact Order.le_of_lt_succ hα
  have hadd : (α + 1).card ≤ Cardinal.aleph0 := by
    rw [Ordinal.card_add, Ordinal.card_one]
    exact (add_le_add hle le_rfl).trans (le_of_eq (Cardinal.add_one_eq le_rfl))
  exact hadd.trans_lt (by rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one)

private lemma fin_sup_succ_lt_omegaOne {k : ℕ} {w : Fin k → O} (hw : ∀ j, w j < omegaOne) :
    (⨆ j : Fin k, w j + 1) < omegaOne :=
  iSup_lt_omegaOne fun j => add_one_lt_omegaOne (hw j)

private abbrev SkolemQuery (m : ℕ) (α : O) : Type 1 :=
  {bs : List ℕ // bs.length ≤ m} × PatMatrix × Σ n : ℕ, (Fin n → Set.Iio α)

private noncomputable def extTuple {n : ℕ} {α : O} (v : Fin n → Set.Iio α) : ℕ → O :=
  fun i => if hi : i < n then (v ⟨i, hi⟩).1 else 0

private noncomputable def skolemBound (R : Rows) (A : ℕ → Prop) (b : Bool) (m : ℕ) (α : O)
    (q : SkolemQuery m α) : O :=
  match q with
  | ⟨⟨[], _⟩, _, _, _⟩ => 0
  | ⟨⟨k :: bs, _⟩, p, n, v⟩ =>
    if h : p.inScope ((k :: bs).sum + n) ∧ sigma R A b omegaOne p (k :: bs) (extTuple v) then
      let w : Fin k → O := Classical.choose h.2
      ⨆ j : Fin k, w j + 1
    else 0

private lemma skolemBound_lt_omegaOne (R : Rows) (A : ℕ → Prop) (b : Bool) (m : ℕ) (α : O)
    (q : SkolemQuery m α) :
    skolemBound R A b m α q < omegaOne := by
  rcases q with ⟨⟨bs, hbs⟩, p, n, v⟩
  cases bs with
  | nil =>
    simp only [skolemBound]
    exact Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  | cons k bs =>
    simp only [skolemBound]
    split
    · rename_i h
      exact fin_sup_succ_lt_omegaOne (Classical.choose_spec h.2).1
    · exact Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)

private noncomputable def skolemStep (R : Rows) (A : ℕ → Prop) (b : Bool) (m : ℕ) (α : O) : O :=
  max (α + 1) (⨆ q : SkolemQuery m α, skolemBound R A b m α q)

private lemma lt_skolemStep (R : Rows) (A : ℕ → Prop) (b : Bool) (m : ℕ) (α : O) :
    α < skolemStep R A b m α :=
  (Order.lt_succ α).trans_le (le_max_left _ _)

private lemma skolemStep_lt_omegaOne (R : Rows) (A : ℕ → Prop) (b : Bool) (m : ℕ)
    {α : O} (hα : α < omegaOne) :
    skolemStep R A b m α < omegaOne := by
  haveI : Countable (Set.Iio α) := countable_Iio_of_lt_omegaOne hα
  exact max_lt (add_one_lt_omegaOne hα) (iSup_lt_omegaOne (skolemBound_lt_omegaOne R A b m α))

/-- **Downward Löwenheim–Skolem below `ω₁`** (both pure `b = false` and additive `b = true`).
In every presentation `presents A b R` with `1 ≤ m` and `A m`, for every `α₀ < ω₁`, there exists
`β` with `α₀ < β < ω₁` and `R m β ω₁`. -/
theorem exists_row_between_alephOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 1 ≤ m) (hAm : A m)
    {α₀ : O} (hα₀ : α₀ < omegaOne) :
    ∃ β : O, α₀ < β ∧ β < omegaOne ∧ R m β omegaOne := by
  let f : ℕ → O := fun t => (skolemStep R A b m)^[t] α₀
  have hf_succ : ∀ t, f (t + 1) = skolemStep R A b m (f t) := fun t =>
    Function.iterate_succ_apply' (skolemStep R A b m) t α₀
  have hf_lt : ∀ t, f t < omegaOne := by
    intro t
    induction t with
    | zero => exact hα₀
    | succ t ih =>
      rw [hf_succ]
      exact skolemStep_lt_omegaOne R A b m ih
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun t => by
    rw [hf_succ]
    exact lt_skolemStep R A b m (f t)
  let β : O := ⨆ t, f t
  have hα₀_lt_β : α₀ < β :=
    (hf_mono (by decide : 0 < 1)).trans_le (Ordinal.le_iSup f 1)
  have hβ_lt : β < omegaOne := iSup_lt_omegaOne hf_lt
  have hiff : ∀ (bs : List ℕ), bs.length ≤ m →
      ∀ (n : ℕ) (p : PatMatrix), p.inScope (bs.sum + n) →
        ∀ (v : ℕ → O), (∀ i < n, v i < β) →
          (sigma R A b β p bs v ↔ sigma R A b omegaOne p bs v) := by
    intro bs
    induction bs with
    | nil => intro _ _ _ _ _ _; exact Iff.rfl
    | cons k bs ih =>
      intro hlen n p hp v hv
      have hbs_len : bs.length ≤ m := by simp at hlen; omega
      have hp' : p.inScope (bs.sum + (k + n)) := by
        have : bs.sum + (k + n) = (k :: bs).sum + n := by simp; omega
        rwa [this]
      constructor
      · rintro ⟨w, hw, hnot⟩
        refine ⟨w, fun j => (hw j).trans hβ_lt, fun hω => hnot ?_⟩
        exact (ih hbs_len (k + n) p hp' (push k w v) (push_lt_of hw hv)).2 hω
      · intro hω
        obtain ⟨t, ht⟩ := exists_nat_lt_of_lt_iSup hf_mono hv
        let vt : Fin n → Set.Iio (f t) := fun i => ⟨v i, ht i i.isLt⟩
        have hv_eq : ∀ i < n, v i = extTuple vt i := fun i hi => by
          simp [extTuple, vt, hi]
        have hω' : sigma R A b omegaOne p (k :: bs) (extTuple vt) :=
          (sigma_congr_inScope omegaOne p (k :: bs) hp hv_eq).1 hω
        have hcond : p.inScope ((k :: bs).sum + n) ∧ sigma R A b omegaOne p (k :: bs) (extTuple vt) :=
          ⟨hp, hω'⟩
        let w : Fin k → O := Classical.choose hcond.2
        have hw_spec := Classical.choose_spec hcond.2
        have hw_β : ∀ j : Fin k, w j < β := fun j => by
          have h1 : w j < w j + 1 := Order.lt_succ (w j)
          have h2 : w j + 1 ≤ skolemBound R A b m (f t) ⟨⟨k :: bs, hlen⟩, p, n, vt⟩ := by
            simp only [skolemBound, hcond]
            exact Ordinal.le_iSup (fun j : Fin k => w j + 1) j
          have h3 : skolemBound R A b m (f t) ⟨⟨k :: bs, hlen⟩, p, n, vt⟩ ≤
              skolemStep R A b m (f t) :=
            (Ordinal.le_iSup (skolemBound R A b m (f t)) _).trans (le_max_right _ _)
          have h4 : skolemStep R A b m (f t) ≤ β := by
            rw [← hf_succ]
            exact Ordinal.le_iSup f (t + 1)
          exact h1.trans_le (h2.trans (h3.trans h4))
        have hnot_ω : ¬ sigma R A b omegaOne p bs (push k w v) := by
          intro hsig
          apply hw_spec.2
          refine (sigma_congr_inScope omegaOne p bs hp' ?_).1 hsig
          intro i hi
          unfold push
          split
          · rfl
          · exact hv_eq (i - k) (by omega)
        exact ⟨w, hw_β, fun hβ_bs =>
          hnot_ω ((ih hbs_len (k + n) p hp' (push k w v) (push_lt_of hw_β hv)).1 hβ_bs)⟩
  exact ⟨β, hα₀_lt_β, hβ_lt, (hR.2 m hm hAm β omegaOne).2 ⟨hβ_lt.le, hiff⟩⟩

/-! ### 4. Main Theorems: Row 35 (`limit-three`) for ALL Presentations `presents A b R` -/

/-- `LimitOfRowMWithSucc R m k β`: `β` is a limit of `≤_m`-successors of some `a < β`,
and `β` has a strict `≤_k`-successor `γ > β`. -/
def LimitOfRowMWithSucc (R : Rows) (m k : ℕ) : Set O :=
  {β | (∃ a < β, ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ) ∧
       (∃ γ, β < γ ∧ R k β γ)}

/-- Matrix for `¬ (q < δ ∧ R m x δ)` with free variables `0 ↦ δ`, `1 ↦ q`, `2 ↦ x`. -/
private def cofinalRowMMat (m : ℕ) : PatMatrix :=
  .neg (.conj (.neg (.le 0 1)) (.row m 2 0))

private lemma cofinalRowMMat_inScope (m : ℕ) :
    (cofinalRowMMat m).inScope (([1, 1, 1] : List ℕ).sum + 0) := by
  simp only [cofinalRowMMat, OriginalProblems.Patterns.Matrix.inScope, List.sum_cons, List.sum_nil]
  omega

private lemma sigma_one_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O}
    (p : PatMatrix) (bs : List ℕ) (v : ℕ → O) :
    sigma R A b L p (1 :: bs) v ↔
      ∃ x < L, ¬ sigma R A b L p bs (push 1 (fun _ : Fin 1 => x) v) := by
  simp only [sigma]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a 0, ha 0, ?_⟩
    have ha' : (fun _ : Fin 1 => a 0) = a := funext fun i => by fin_cases i; rfl
    rwa [ha']
  · rintro ⟨x, hx, h⟩
    exact ⟨fun _ => x, fun _ => hx, h⟩

private lemma sigma_cofinalRowM_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    {m : ℕ} (hAm : A m) (L : O) :
    sigma R A b L (cofinalRowMMat m) [1, 1, 1] (fun _ => 0) ↔
      ∃ x < L, ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ := by
  rw [sigma_one_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sigma_one_iff]
  simp only [not_exists, not_and, not_not]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  rw [sigma_one_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ?_
  simp only [sigma, cofinalRowMMat, OriginalProblems.Patterns.Matrix.eval, not_not, not_le,
    hAm, true_and]
  have h0 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0))) 0 = δ := by
    simp [push]
  have h1 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0))) 1 = q := by
    simp [push]
  have h2 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0))) 2 = x := by
    simp [push]
  rw [h0, h1, h2]

/-- **Unconditional non-emptiness (both pure `b = false` and additive `b = true`, all `m ≥ 3`, `1 ≤ k ≤ m`).**
In every presentation `presents A b R` with `A 1, …, A m`, there exists a countable ordinal
`β < ω₁` in `LimitOfRowMWithSucc R m k`. -/
theorem limitOfRowMWithSucc_nonempty_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    ∃ β < omegaOne, LimitOfRowMWithSucc R m k β := by
  have hAm : A m := hA m (by omega) le_rfl
  have hAk : A k := hA k hk1 hkm
  have h0 : (0 : O) < omegaOne := Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  obtain ⟨a, _, ha_lt, hRa⟩ := exists_row_between_alephOne hR (by omega) hAm h0
  let step : {x : O // x < omegaOne} → {x : O // x < omegaOne ∧ R m x omegaOne} :=
    fun x =>
      let h := exists_row_between_alephOne hR (by omega) hAm x.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  let seq : ℕ → {x : O // x < omegaOne ∧ R m x omegaOne} :=
    Nat.rec (step ⟨a, ha_lt⟩) (fun _ prev => step ⟨prev.1, prev.2.1⟩)
  let δ : ℕ → O := fun t => (seq t).1
  have hδ_lt : ∀ t, δ t < omegaOne := fun t => (seq t).2.1
  have hδ_row : ∀ t, R m (δ t) omegaOne := fun t => (seq t).2.2
  have ha_lt_δ0 : a < δ 0 :=
    (Classical.choose_spec (exists_row_between_alephOne hR (by omega) hAm ha_lt)).1
  have hδ_mono : StrictMono δ := strictMono_nat_of_lt_succ fun t =>
    (Classical.choose_spec (exists_row_between_alephOne hR (by omega) hAm (hδ_lt t))).1
  let β : O := ⨆ t, δ t
  have hβ_lt : β < omegaOne := iSup_lt_omegaOne hδ_lt
  have hRβ : R m β omegaOne := row_iSup_of_chain hR (by omega) hAm hδ_mono hδ_lt hδ_row
  have ha_lt_β : a < β := ha_lt_δ0.trans_le (Ordinal.le_iSup δ 0)
  refine ⟨β, hβ_lt, ⟨a, ha_lt_β, fun q hq => ?_⟩,
    ⟨omegaOne, hβ_lt, presented_row_down hR hAk hAm hkm hRβ⟩⟩
  obtain ⟨t, ht⟩ := Ordinal.lt_iSup_iff.mp hq
  refine ⟨δ t, ht, (hδ_mono (Nat.lt_succ_self t)).trans_le (Ordinal.le_iSup δ (t + 1)), ?_⟩
  have ha_le_δt : a ≤ δ t := ha_lt_δ0.le.trans (hδ_mono.monotone (Nat.zero_le t))
  exact row_left_of_both hR (by omega) hAm ha_le_δt hRa (hδ_row t)

/-- **General negative resolution of Row 35 for ALL presentations `presents A b R`**
(both pure `b = false` and additive `b = true`, all `m ≥ 3`, all `1 ≤ k ≤ m`),
with a countable witness `β < ω₁`. -/
theorem rowM_limit_with_rowK_succ_false_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    ∃ a β γ : O, a < β ∧ β < γ ∧ β < omegaOne ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ) ∧
      R k β γ ∧
      ¬ R m a β := by
  obtain ⟨β₀, hβ₀_lt, hβ₀_mem⟩ := limitOfRowMWithSucc_nonempty_all hR hm hk1 hkm hA
  have hne : (LimitOfRowMWithSucc R m k).Nonempty := ⟨β₀, hβ₀_mem⟩
  let β := WellFounded.min Ordinal.lt_wf (LimitOfRowMWithSucc R m k) hne
  have hβ_mem : LimitOfRowMWithSucc R m k β :=
    WellFounded.min_mem Ordinal.lt_wf (LimitOfRowMWithSucc R m k) hne
  have hβ_min : ∀ α, LimitOfRowMWithSucc R m k α → β ≤ α := fun α hα =>
    le_of_not_gt (WellFounded.not_lt_min Ordinal.lt_wf (LimitOfRowMWithSucc R m k) hα)
  have hβ_lt : β < omegaOne := (hβ_min β₀ hβ₀_mem).trans_lt hβ₀_lt
  obtain ⟨⟨a, haβ, hcof⟩, ⟨γ, hβγ, hRβγ⟩⟩ := hβ_mem
  refine ⟨a, β, γ, haβ, hβγ, hβ_lt, hcof, hRβγ, ?_⟩
  intro hRaβ
  have hAm : A m := hA m (by omega) le_rfl
  have hAk : A k := hA k hk1 hkm
  have hsat_β : sigma R A b β (cofinalRowMMat m) [1, 1, 1] (fun _ => 0) :=
    (sigma_cofinalRowM_iff hAm β).2 ⟨a, haβ, fun q hq => by
      obtain ⟨δ, hqδ, hδβ, hRδ⟩ := hcof q hq
      exact ⟨δ, hδβ, hqδ, hRδ⟩⟩
  have hsat_a : sigma R A b a (cofinalRowMMat m) [1, 1, 1] (fun _ => 0) :=
    (((hR.2 m (by omega) hAm a β).1 hRaβ).2 [1, 1, 1] (by simp; omega) 0
      (cofinalRowMMat m) (cofinalRowMMat_inScope m) (fun _ => 0)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))).2 hsat_β
  obtain ⟨x₀, hx₀a, hx₀_cof⟩ := (sigma_cofinalRowM_iff hAm a).1 hsat_a
  obtain ⟨δ₁, haδ₁, _, hRaδ₁⟩ := hcof a haβ
  have ha_mem : LimitOfRowMWithSucc R m k a :=
    ⟨⟨x₀, hx₀a, fun q hq => by
      obtain ⟨δ, hδa, hqδ, hRδ⟩ := hx₀_cof q hq
      exact ⟨δ, hqδ, hδa, hRδ⟩⟩,
     ⟨δ₁, haδ₁, presented_row_down hR hAk hAm hkm hRaδ₁⟩⟩
  exact haβ.not_ge (hβ_min a ha_mem)

/-- **Row 35 (`limit-three`) — strong form for ALL presentations `presents A b R` (`b = false` or `b = true`).**
In every pure or additive presentation with `A 1, A 2, A 3`, there exist `a < β < γ` (with `β < ω₁`)
such that `β` is a limit of `≤₃`-successors of `a`, `R 3 β γ` and `R 2 β γ`, and `¬ R 3 a β`. -/
theorem rowThree_limit_with_rowThree_succ_false_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) (h3 : A 3) :
    ∃ a β γ : O, a < β ∧ β < γ ∧ β < omegaOne ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 3 β γ ∧ R 2 β γ ∧
      ¬ R 3 a β := by
  have hA : ∀ r, 1 ≤ r → r ≤ 3 → A r := fun r hr1 hr3 => by
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨a, β, γ, hab, hbg, hβlt, hcof, hR3, hnot⟩ :=
    rowM_limit_with_rowK_succ_false_all hR (m := 3) (k := 3) le_rfl (by decide) le_rfl hA
  exact ⟨a, β, γ, hab, hbg, hβlt, hcof, hR3, presented_row_down hR h2 h3 (by decide) hR3, hnot⟩

/-- **Row 35 (`limit-three`) — exact canonical additive order-3 specialization (`canon (· ≤ 3) true`).** -/
theorem rowThree_limit_with_rowTwo_succ_false_canon3_add :
    let R := canon (· ≤ 3) true
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 2 β γ ∧
      ¬ R 3 a β := by
  obtain ⟨a, β, γ, hab, hbg, _, hcof, _, hR2, hnot⟩ :=
    rowThree_limit_with_rowThree_succ_false_all (presents_canon (· ≤ 3) true)
      (by decide) (by decide) (by decide)
  exact ⟨a, β, γ, hab, hbg, hcof, hR2, hnot⟩

/-- **Row 35 (`limit-three`) — exact canonical additive all-row specialization (`canon (fun _ => True) true`).** -/
theorem rowThree_limit_with_rowTwo_succ_false_canonAll_add :
    let R := canon (fun _ => True) true
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 2 β γ ∧
      ¬ R 3 a β := by
  obtain ⟨a, β, γ, hab, hbg, _, hcof, _, hR2, hnot⟩ :=
    rowThree_limit_with_rowThree_succ_false_all (presents_canon (fun _ => True) true)
      trivial trivial trivial
  exact ⟨a, β, γ, hab, hbg, hcof, hR2, hnot⟩

#print axioms row_left_of_both
#print axioms row_iSup_of_chain
#print axioms exists_row_between_alephOne
#print axioms limitOfRowMWithSucc_nonempty_all
#print axioms rowM_limit_with_rowK_succ_false_all
#print axioms rowThree_limit_with_rowThree_succ_false_all
#print axioms rowThree_limit_with_rowTwo_succ_false_canon3_add
#print axioms rowThree_limit_with_rowTwo_succ_false_canonAll_add

end LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive
