import LogicUnity.CrossRepo.RnSignedCore313
import Proofs.N61.HigherIncoming

/-!
# All-row pure presentations agree with Carlson below `coreBound`

For any pure presentation `presents A false R` with `A 1` and `A 2`
(in particular the all-row presentation `presents (fun _ => True) false R`
of `OriginalProblems.Patterns.ii3 2`), no proper row `k ≥ 3` can have its
source below `coreBound`:

1. `rowTwo_between_of_rowOne`: `R 2 a c → R 1 y c → a ≤ y → y ≤ c → R 2 a y`.
2. `rowTwo_right_at_limit`: cofinal `R 2 a y` below a limit `c` implies `R 2 a c`.
3. `strict_higher_incoming_rowTwo`: every proper source `a < c` of `R j a c`
   (`j ≥ 3`) has cofinally many `w < a` with `R 2 w a`.
4. Hence `a` bounds a strictly increasing ω-chain of `R 2`-related ordinals.
5. Taking the least target `c` of a proper row `≥ 3`, below `c` rows 1 and 2
   agree with the two-row pure presentation (`RnWilken313.rows`), hence with
   Carlson's relations below `min c coreBound`. If `a < coreBound`, the ω-chain
   covers every `CoreSeed` below `a`, forcing `coreBound ≤ a`, contradiction.
6. Therefore `coreBound ≤ a < c` for every proper `R k a c` (`k ≥ 3`), so
   `coreBound < κ_{≥ 3}(R)`, all-row `CoreAgreement R` holds, and the first
   three conjuncts of `OriginalProblems.Patterns.ii3 2` follow.
-/

namespace LogicUnity.CrossRepo.RnAllRowCore313

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Alexander313.Carlson (CoreSeed coreRealization coreBound)
open scoped Ordinal

private abbrev O := Ordinal.{0}

private lemma sigma_one_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {bound : O}
    {p : Matrix} {k : ℕ} {v : ℕ → O} :
    sigma R A b bound p [k] v ↔
      ∃ a : Fin k → O, (∀ i, a i < bound) ∧
        ¬ p.eval R A b (fun i => if h : i < k then a ⟨i, h⟩ else v (i - k)) := by
  simp [sigma]

private lemma sigma_two_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {bound : O}
    {p : Matrix} {k₁ k₂ : ℕ} {v : ℕ → O} :
    sigma R A b bound p [k₁, k₂] v ↔
      ∃ a : Fin k₁ → O, (∀ i, a i < bound) ∧
        ∀ d : Fin k₂ → O, (∀ j, d j < bound) →
          p.eval R A b
            (fun i => if h : i < k₂ then d ⟨i, h⟩
              else if h' : i - k₂ < k₁ then a ⟨i - k₂, h'⟩
              else v (i - k₂ - k₁)) := by
  simp only [sigma, not_exists, not_and, not_not]

private lemma sigma_three_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {bound : O}
    {p : Matrix} {v : ℕ → O} :
    sigma R A b bound p [1, 1, 1] v ↔
      ∃ x < bound, ∀ y < bound, ∃ z < bound,
        ¬ p.eval R A b (push 1 (fun _ : Fin 1 => z)
            (push 1 (fun _ : Fin 1 => y) (push 1 (fun _ : Fin 1 => x) v))) := by
  simp only [sigma, not_forall, not_exists, not_and, not_not]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a 0, ha 0, fun y hy => ?_⟩
    obtain ⟨c, hc, hp⟩ := h (fun _ => y) (fun _ => hy)
    refine ⟨c 0, hc 0, ?_⟩
    have ha' : (fun _ : Fin 1 => a 0) = a := funext fun i => by fin_cases i; rfl
    have hc' : (fun _ : Fin 1 => c 0) = c := funext fun i => by fin_cases i; rfl
    rw [ha', hc']
    convert hp using 2
    funext i
    simp [push]
  · rintro ⟨x, hx, h⟩
    refine ⟨fun _ => x, fun _ => hx, fun d hd => ?_⟩
    obtain ⟨z, hz, hp⟩ := h (d 0) (hd 0)
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    have hd' : (fun _ : Fin 1 => d 0) = d := funext fun i => by fin_cases i; rfl
    rw [hd'] at hp
    convert hp using 2
    funext i
    simp [push]

/-- If `R 2 a c` and `R 1 y c` with `a ≤ y ≤ c`, then `R 2 a y`. -/
theorem rowTwo_between_of_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) {a y c : O}
    (h2ac : R 2 a c) (h1yc : R 1 y c) (hay : a ≤ y) (hyc : y ≤ c) :
    R 2 a y := by
  have h1ac : R 1 a c := presented_row_down hR h1 h2 (by decide) h2ac
  have h1ay : R 1 a y := rowOne_between hR h1 hay hyc h1ac
  rw [hR.2 2 (by decide) h2]
  refine ⟨hay, fun blocks hlen n p hs v hv => ?_⟩
  match blocks with
  | [] =>
    exact ((hR.2 1 Nat.one_pos h1 a y).mp h1ay).2 [] (by simp) n p hs v hv
  | [k] =>
    exact ((hR.2 1 Nat.one_pos h1 a y).mp h1ay).2 [k] (by simp) n p hs v hv
  | [k₁, k₂] =>
    rw [sigma_two_iff, sigma_two_iff]
    constructor
    · rintro ⟨w, hw, hA⟩
      refine ⟨w, fun i => (hw i).trans_le hay, fun d hd => ?_⟩
      let v' : ℕ → O := fun i => if h : i < k₁ then w ⟨i, h⟩ else v (i - k₁)
      have hv' : ∀ i < k₁ + n, v' i < a := by
        intro i hi
        by_cases h : i < k₁
        · simp [v', h, hw ⟨i, h⟩]
        · simp [v', h]; exact hv (i - k₁) (by omega)
      have hs' : p.inScope ([k₂].sum + (k₁ + n)) := by
        simpa [Matrix.inScope, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
      have hna : ¬ sigma R A b a p [k₂] v' := by
        rw [sigma_one_iff]
        rintro ⟨e, he, hne⟩
        apply hne
        simpa [Matrix.eval, v'] using hA e he
      have hnc : ¬ sigma R A b c p [k₂] v' := by
        rwa [← ((hR.2 1 Nat.one_pos h1 a c).mp h1ac).2 [k₂] (by simp) (k₁ + n) p hs' v' hv']
      by_contra hnot
      apply hnc
      rw [sigma_one_iff]
      refine ⟨d, fun j => (hd j).trans_le hyc, ?_⟩
      simpa [Matrix.eval, v'] using hnot
    · rintro ⟨w, hw, hY⟩
      have hC : sigma R A b c p [k₁, k₂] v := by
        rw [sigma_two_iff]
        refine ⟨w, fun i => (hw i).trans_le hyc, fun d hd => ?_⟩
        let v' : ℕ → O := fun i => if h : i < k₁ then w ⟨i, h⟩ else v (i - k₁)
        have hv' : ∀ i < k₁ + n, v' i < y := by
          intro i hi
          by_cases h : i < k₁
          · simp [v', h, hw ⟨i, h⟩]
          · simp [v', h]; exact (hv (i - k₁) (by omega)).trans_le hay
        have hs' : p.inScope ([k₂].sum + (k₁ + n)) := by
          simpa [Matrix.inScope, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
        have hny : ¬ sigma R A b y p [k₂] v' := by
          rw [sigma_one_iff]
          rintro ⟨e, he, hne⟩
          apply hne
          simpa [Matrix.eval, v'] using hY e he
        have hnc : ¬ sigma R A b c p [k₂] v' := by
          rwa [← ((hR.2 1 Nat.one_pos h1 y c).mp h1yc).2 [k₂] (by simp) (k₁ + n) p hs' v' hv']
        by_contra hnot
        apply hnc
        rw [sigma_one_iff]
        refine ⟨d, hd, ?_⟩
        simpa [Matrix.eval, v'] using hnot
      have hA := ((hR.2 2 (by decide) h2 a c).mp h2ac).2 [k₁, k₂] (by simp) n p hs v hv |>.mpr hC
      exact sigma_two_iff.mp hA
  | _ :: _ :: _ :: _ => simp at hlen

/-- Right-continuity of `R 2` at a cofinal limit of `R 2`-targets. -/
theorem rowTwo_right_at_limit {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) {a c : O}
    (hac : a < c) (hc : Order.IsSuccLimit c)
    (hcof : ∀ p < c, ∃ y < c, p < y ∧ R 2 a y) :
    R 2 a c := by
  have h1ac : R 1 a c := by
    apply rowOne_right_at_limit hR h1 hac (fun p hp => hc.isSuccPrelimit.lt_iff_exists_lt.mp hp)
    intro d had hdc
    obtain ⟨y, hyc, hdy, h2ay⟩ := hcof d hdc
    exact rowOne_between hR h1 had hdy.le (presented_row_down hR h1 h2 (by decide) h2ay)
  rw [hR.2 2 (by decide) h2]
  refine ⟨hac.le, fun blocks hlen n p hs v hv => ?_⟩
  match blocks with
  | [] =>
    exact ((hR.2 1 Nat.one_pos h1 a c).mp h1ac).2 [] (by simp) n p hs v hv
  | [k] =>
    exact ((hR.2 1 Nat.one_pos h1 a c).mp h1ac).2 [k] (by simp) n p hs v hv
  | [k₁, k₂] =>
    rw [sigma_two_iff, sigma_two_iff]
    constructor
    · rintro ⟨w, hw, hA⟩
      refine ⟨w, fun i => (hw i).trans hac, fun d hd => ?_⟩
      let supd : O := Finset.univ.sup d
      have hsupd : supd < c := by
        rw [Finset.sup_lt_iff hc.bot_lt]
        intro j _
        exact hd j
      obtain ⟨y, hyc, hdy, h2ay⟩ := hcof supd hsupd
      have h1ay : R 1 a y := presented_row_down hR h1 h2 (by decide) h2ay
      let v' : ℕ → O := fun i => if h : i < k₁ then w ⟨i, h⟩ else v (i - k₁)
      have hv' : ∀ i < k₁ + n, v' i < a := by
        intro i hi
        by_cases h : i < k₁
        · simp [v', h, hw ⟨i, h⟩]
        · simp [v', h]; exact hv (i - k₁) (by omega)
      have hs' : p.inScope ([k₂].sum + (k₁ + n)) := by
        simpa [Matrix.inScope, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
      have hna : ¬ sigma R A b a p [k₂] v' := by
        rw [sigma_one_iff]
        rintro ⟨e, he, hne⟩
        apply hne
        simpa [Matrix.eval, v'] using hA e he
      have hny : ¬ sigma R A b y p [k₂] v' := by
        rwa [← ((hR.2 1 Nat.one_pos h1 a y).mp h1ay).2 [k₂] (by simp) (k₁ + n) p hs' v' hv']
      by_contra hnot
      apply hny
      rw [sigma_one_iff]
      refine ⟨d, fun j => (Finset.le_sup (f := d) (Finset.mem_univ j)).trans_lt hdy, ?_⟩
      simpa [Matrix.eval, v'] using hnot
    · rintro ⟨w, hw, hC⟩
      let supw : O := Finset.univ.sup w
      have hsupw : supw < c := by
        rw [Finset.sup_lt_iff hc.bot_lt]
        intro i _
        exact hw i
      obtain ⟨y, hyc, hwy, h2ay⟩ := hcof supw hsupw
      have hY : sigma R A b y p [k₁, k₂] v := by
        rw [sigma_two_iff]
        refine ⟨w, fun i => (Finset.le_sup (f := w) (Finset.mem_univ i)).trans_lt hwy,
          fun d hd => hC d (fun j => (hd j).trans hyc)⟩
      have hA := ((hR.2 2 (by decide) h2 a y).mp h2ay).2 [k₁, k₂] (by simp) n p hs v hv |>.mpr hY
      exact sigma_two_iff.mp hA
  | _ :: _ :: _ :: _ => simp at hlen

/-- The target `c` of a proper `R j a c` (`j ≥ 2`) is also a limit ordinal. -/
theorem strict_row_target_isLimit {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h2 : A 2) {j : ℕ} (hj : 2 ≤ j) (hJ : A j)
    {a c : O} (hac : a < c) (h : R j a c) :
    Order.IsSuccLimit c := by
  have hA := strict_row_source_isLimit hR (Nat.zero_lt_of_lt hj) hJ hac h
  have h2ac : R 2 a c := presented_row_down hR h2 hJ hj h
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨by rintro rfl; exact not_lt_zero hac, ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro d hdc
  by_contra hge
  have hmax : ∀ z < c, z ≤ d := fun z hz => by
    have : Order.succ d = c := le_antisymm (Order.succ_le_of_lt hdc) (le_of_not_gt hge)
    exact Order.lt_succ_iff.mp (this ▸ hz)
  let ψ : Matrix := .le 0 1
  have hs : ψ.inScope ([1, 1].sum + 0) := by simp [ψ, Matrix.inScope]
  have hC : sigma R A b c ψ [1, 1] (fun _ => 0) :=
    sigma_two.mpr ⟨fun _ => d, fun _ => hdc, fun z hz => by
      simpa [ψ, Matrix.eval, push] using hmax (z 0) (hz 0)⟩
  have hIn := ((hR.2 2 (by decide) h2 a c).mp h2ac).2 [1, 1] (by simp) 0 ψ hs (fun _ => 0)
    (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) |>.mpr hC
  obtain ⟨e, he, hE⟩ := sigma_two.mp hIn
  have hsucc : Order.succ (e 0) < a := hA.isSuccPrelimit.succ_lt (he 0)
  have hle : Order.succ (e 0) ≤ e 0 := by
    simpa [ψ, Matrix.eval, push] using hE (fun _ => Order.succ (e 0)) (fun _ => hsucc)
  exact (Order.lt_succ (e 0)).not_ge hle

/-- Every proper source `a < c` of `R j a c` (`j ≥ 3`) has cofinally many
strict `R 2`-predecessors below `a`. -/
theorem strict_higher_incoming_rowTwo {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) {j : ℕ} (hj : 3 ≤ j) (hJ : A j)
    {a c : O} (hac : a < c) (h : R j a c) :
    ∀ p < a, ∃ w < a, p < w ∧ R 2 w a := by
  have hA := strict_row_source_isLimit hR (by omega) hJ hac h
  have hC := strict_row_target_isLimit hR h2 (by omega) hJ hac h
  have h2ac : R 2 a c := presented_row_down hR h2 hJ (by omega) h
  have hCofR1c : ∀ ξ < c, ∃ y < c, ξ < y ∧ R 1 y c := by
    let p₁ : Matrix :=
      .conj (.neg (.le 1 2)) (.neg (.conj (.neg (.le 0 1)) (.neg (.row 1 1 0))))
    have hs₁ : p₁.inScope ([1, 1, 1].sum + 0) := by simp [p₁, Matrix.inScope]
    have hEval₁ : ∀ x y z : O,
        p₁.eval R A b (push 1 (fun _ : Fin 1 => z) (push 1 (fun _ : Fin 1 => y) (push 1 (fun _ : Fin 1 => x) (fun _ => 0)))) ↔
          x < y ∧ (y < z → R 1 y z) := by
      intro x y z
      simp [p₁, Matrix.eval, push, h1, not_le]
    have hna : ¬ sigma R A b a p₁ [1, 1, 1] (fun _ => 0) := by
      rw [sigma_three_iff]
      push Not
      intro ξ hξ
      obtain ⟨y, hya, hξy, h1ya⟩ :=
        strict_higher_incoming_rowOne hR h1 (by omega) hJ hac h ξ hξ
      refine ⟨y, hya, fun z hza => (hEval₁ ξ y z).mpr ⟨hξy, fun hyz =>
        rowOne_between hR h1 hyz.le hza.le h1ya⟩⟩
    have hnc : ¬ sigma R A b c p₁ [1, 1, 1] (fun _ => 0) := by
      rwa [← ((hR.2 j (by omega) hJ a c).mp h).2 [1, 1, 1] (by simpa using hj) 0 p₁ hs₁
        (fun _ => 0) (fun _ h0 => absurd h0 (Nat.not_lt_zero _))]
    rw [sigma_three_iff] at hnc
    push Not at hnc
    intro ξ hξ
    obtain ⟨y, hyc, hyz⟩ := hnc ξ hξ
    have hξy : ξ < y := ((hEval₁ ξ y 0).mp (hyz 0 hC.bot_lt)).1
    refine ⟨y, hyc, hξy, rowOne_right_at_limit hR h1 hyc
      (fun q hq => hC.isSuccPrelimit.lt_iff_exists_lt.mp hq) ?_⟩
    intro z hyz_le hzc
    rcases lt_or_eq_of_le hyz_le with hlt | rfl
    · exact ((hEval₁ ξ y z).mp (hyz z hzc)).2 hlt
    · exact row_reflexive hR Nat.one_pos h1 y
  intro p hp
  let p₂ : Matrix :=
    .neg (.conj (.neg (.le 2 3)) (.conj (.neg (.le 0 1)) (.row 2 2 0)))
  have hs₂ : p₂.inScope ([1, 1, 1].sum + 1) := by simp [p₂, Matrix.inScope]
  have hEval₂ : ∀ w ξ y : O,
      ¬ p₂.eval R A b (push 1 (fun _ : Fin 1 => y) (push 1 (fun _ : Fin 1 => ξ) (push 1 (fun _ : Fin 1 => w) (fun _ => p)))) ↔
        p < w ∧ ξ < y ∧ R 2 w y := by
    intro w ξ y
    simp [p₂, Matrix.eval, push, h2, not_le]
  have hC₂ : sigma R A b c p₂ [1, 1, 1] (fun _ => p) := by
    rw [sigma_three_iff]
    refine ⟨a, hac, fun ξ hξ => ?_⟩
    let ξ' := max a ξ
    have hξ' : ξ' < c := max_lt hac hξ
    obtain ⟨y, hyc, hξ'y, h1yc⟩ := hCofR1c ξ' hξ'
    have hay : a ≤ y := (le_max_left a ξ).trans hξ'y.le
    have hξy : ξ < y := (le_max_right a ξ).trans_lt hξ'y
    exact ⟨y, hyc, (hEval₂ a ξ y).mpr ⟨hp, hξy, rowTwo_between_of_rowOne hR h1 h2 h2ac h1yc hay hyc.le⟩⟩
  have hA₂ := ((hR.2 j (by omega) hJ a c).mp h).2 [1, 1, 1] (by simpa using hj) 1 p₂ hs₂
    (fun _ => p) (fun _ _ => hp) |>.mpr hC₂
  obtain ⟨w, hwa, hW⟩ := sigma_three_iff.mp hA₂
  obtain ⟨y₀, _, hpw⟩ := hW 0 hA.bot_lt
  have hpw' : p < w := ((hEval₂ w 0 y₀).mp hpw).1
  refine ⟨w, hwa, hpw', rowTwo_right_at_limit hR h1 h2 hwa hA ?_⟩
  intro ξ hξ
  obtain ⟨y, hya, h⟩ := hW ξ hξ
  obtain ⟨_, hξy, h2wy⟩ := (hEval₂ w ξ y).mp h
  exact ⟨y, hya, hξy, h2wy⟩

/-- From a proper `R j a c` (`j ≥ 3`), build a strictly increasing ω-chain below `a`
with all forward `R 2` links. -/
theorem exists_strictMono_rowTwo_below {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) {j : ℕ} (hj : 3 ≤ j) (hJ : A j)
    {a c : O} (hac : a < c) (h : R j a c) :
    ∃ w : ℕ → O, StrictMono w ∧ (∀ n, w n < a) ∧ ∀ i k, i ≤ k → R 2 (w i) (w k) := by
  have hA := strict_row_source_isLimit hR (by omega) hJ hac h
  have hstep := strict_higher_incoming_rowTwo hR h1 h2 hj hJ hac h
  let step : {x : O // x < a} → {x : O // x < a} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hstep_gt : ∀ x : {x : O // x < a}, x.1 < (step x).1 := fun x =>
    (Classical.choose_spec (hstep x.1 x.2)).2.1
  have hstep_r2 : ∀ x : {x : O // x < a}, R 2 (step x).1 a := fun x =>
    (Classical.choose_spec (hstep x.1 x.2)).2.2
  let w₀ : {x : O // x < a} := step ⟨0, hA.bot_lt⟩
  let seq : ℕ → {x : O // x < a} := fun n => step^[n] w₀
  have hmono : StrictMono (fun n => (seq n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (step^[n] w₀).1 < (step^[n + 1] w₀).1
    rw [Function.iterate_succ_apply']
    exact hstep_gt _
  have hr2a : ∀ n, R 2 (seq n).1 a := by
    intro n
    cases n with
    | zero => exact hstep_r2 ⟨0, hA.bot_lt⟩
    | succ m =>
      change R 2 (step^[m + 1] w₀).1 a
      rw [Function.iterate_succ_apply']
      exact hstep_r2 _
  refine ⟨fun n => (seq n).1, hmono, fun n => (seq n).2, fun i k hik => ?_⟩
  exact rowTwo_between_of_rowOne hR h1 h2 (hr2a i)
    (presented_row_down hR h1 h2 (by decide) (hr2a k))
    (hmono.monotone hik) (seq k).2.le

section LowAgreement

private noncomputable def elimHigh (A : ℕ → Prop) : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .add i j l => .add i j l
  | .row m i j =>
      if m = 0 then (if A 0 then .le i j else .neg (.eqn i i))
      else if m ≤ 2 then .row m i j
      else if A m then .eqn i j
      else .neg (.eqn i i)
  | .neg p => .neg (elimHigh A p)
  | .conj p q => .conj (elimHigh A p) (elimHigh A q)

private lemma elimHigh_inScope (A : ℕ → Prop) :
    ∀ (p : Matrix) (n : ℕ), p.inScope n → (elimHigh A p).inScope n
  | .eqn _ _, _, h => h
  | .le _ _, _, h => h
  | .add _ _ _, _, h => h
  | .row m i j, _, h => by
      simp only [Matrix.inScope] at h
      simp only [elimHigh]
      split_ifs <;> simp [Matrix.inScope, h.1, h.2]
  | .neg p, n, h => elimHigh_inScope A p n h
  | .conj p q, n, h => ⟨elimHigh_inScope A p n h.1, elimHigh_inScope A q n h.2⟩

private def elimZero : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .add i j l => .add i j l
  | .row m i j =>
      if m = 0 then .le i j
      else if m ≤ 2 then .row m i j
      else .neg (.eqn i i)
  | .neg p => .neg (elimZero p)
  | .conj p q => .conj (elimZero p) (elimZero q)

private lemma elimZero_inScope :
    ∀ (p : Matrix) (n : ℕ), p.inScope n → (elimZero p).inScope n
  | .eqn _ _, _, h => h
  | .le _ _, _, h => h
  | .add _ _ _, _, h => h
  | .row m i j, _, h => by
      simp only [Matrix.inScope] at h
      simp only [elimZero]
      split_ifs <;> simp [Matrix.inScope, h.1, h.2]
  | .neg p, n, h => elimZero_inScope p n h
  | .conj p q, n, h => ⟨elimZero_inScope p n h.1, elimZero_inScope q n h.2⟩

private lemma eval_elimHigh {R R₂ : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) {c y : O} (hyc : y ≤ c)
    (hTriv : ∀ k ≥ 3, A k → ∀ x z, z < c → (R k x z ↔ x = z))
    (hIH : ∀ k ≤ 2, ∀ x z, z < y → (R k x z ↔ R₂ k x z)) :
    ∀ (p : Matrix) (n : ℕ) (v : ℕ → O), p.inScope n → (∀ i < n, v i < y) →
      (p.eval R A false v ↔ (elimHigh A p).eval R₂ (· ≤ 2) false v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .row m i j, n, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [elimHigh]
      by_cases hm0 : m = 0
      · subst hm0
        by_cases hA0 : A 0
        · simp [Matrix.eval, hA0, hR.1]
        · simp [Matrix.eval, hA0]
      · by_cases hm2 : m ≤ 2
        · have hAm : A m := by
            have : m = 1 ∨ m = 2 := by omega
            rcases this with rfl | rfl <;> assumption
          simp [Matrix.eval, hm0, hm2, hAm, hIH m hm2 _ _ (hv j hs.2)]
        · have hm3 : 3 ≤ m := by omega
          by_cases hAm : A m
          · simp [Matrix.eval, hm0, hm2, hAm,
              hTriv m hm3 hAm _ _ ((hv j hs.2).trans_le hyc)]
          · simp [Matrix.eval, hm0, hm2, hAm]
  | .neg p, n, v, hs, hv => not_congr (eval_elimHigh hR h1 h2 hyc hTriv hIH p n v hs hv)
  | .conj p q, n, v, hs, hv =>
      and_congr (eval_elimHigh hR h1 h2 hyc hTriv hIH p n v hs.1 hv)
        (eval_elimHigh hR h1 h2 hyc hTriv hIH q n v hs.2 hv)

private lemma eval_elimZero {R R₂ : Rows} {A : ℕ → Prop}
    (hR₂ : presents (· ≤ 2) false R₂) (h1 : A 1) (h2 : A 2) {y : O}
    (hIH : ∀ k ≤ 2, ∀ x z, z < y → (R k x z ↔ R₂ k x z)) :
    ∀ (p : Matrix) (n : ℕ) (v : ℕ → O), p.inScope n → (∀ i < n, v i < y) →
      (p.eval R₂ (· ≤ 2) false v ↔ (elimZero p).eval R A false v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .row m i j, n, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [elimZero]
      by_cases hm0 : m = 0
      · subst hm0
        simp [Matrix.eval, hR₂.1]
      · by_cases hm2 : m ≤ 2
        · have hAm : A m := by
            have : m = 1 ∨ m = 2 := by omega
            rcases this with rfl | rfl <;> assumption
          simp [Matrix.eval, hm0, hm2, hAm, hIH m hm2 _ _ (hv j hs.2)]
        · simp [Matrix.eval, hm0, hm2]
  | .neg p, n, v, hs, hv => not_congr (eval_elimZero hR₂ h1 h2 hIH p n v hs hv)
  | .conj p q, n, v, hs, hv =>
      and_congr (eval_elimZero hR₂ h1 h2 hIH p n v hs.1 hv)
        (eval_elimZero hR₂ h1 h2 hIH q n v hs.2 hv)

private lemma sigma_elimHigh {R R₂ : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) {c y : O} (hyc : y ≤ c)
    (hTriv : ∀ k ≥ 3, A k → ∀ x z, z < c → (R k x z ↔ x = z))
    (hIH : ∀ k ≤ 2, ∀ x z, z < y → (R k x z ↔ R₂ k x z))
    (p : Matrix) :
    ∀ (blocks : List ℕ) (bound : O) (n : ℕ) (v : ℕ → O), bound ≤ y →
      p.inScope (blocks.sum + n) → (∀ i < n, v i < y) →
      (sigma R A false bound p blocks v ↔
        sigma R₂ (· ≤ 2) false bound (elimHigh A p) blocks v)
  | [], bound, n, v, _, hs, hv => by
      simp only [sigma]
      exact eval_elimHigh hR h1 h2 hyc hTriv hIH p n v (by simpa using hs) hv
  | k :: ks, bound, n, v, hb, hs, hv => by
      simp only [sigma]
      refine exists_congr fun a => and_congr_right fun ha => not_congr ?_
      have hsum : ks.sum + (k + n) = (k :: ks).sum + n := by
        simp only [List.sum_cons]; omega
      refine sigma_elimHigh hR h1 h2 hyc hTriv hIH p ks bound (k + n) _ hb (hsum ▸ hs) ?_
      intro i hi
      by_cases hik : i < k
      · simp only [hik, dite_true]; exact (ha _).trans_le hb
      · simp only [hik, dite_false]; exact hv _ (by omega)

private lemma sigma_elimZero {R R₂ : Rows} {A : ℕ → Prop}
    (hR₂ : presents (· ≤ 2) false R₂) (h1 : A 1) (h2 : A 2) {y : O}
    (hIH : ∀ k ≤ 2, ∀ x z, z < y → (R k x z ↔ R₂ k x z))
    (p : Matrix) :
    ∀ (blocks : List ℕ) (bound : O) (n : ℕ) (v : ℕ → O), bound ≤ y →
      p.inScope (blocks.sum + n) → (∀ i < n, v i < y) →
      (sigma R₂ (· ≤ 2) false bound p blocks v ↔
        sigma R A false bound (elimZero p) blocks v)
  | [], bound, n, v, _, hs, hv => by
      simp only [sigma]
      exact eval_elimZero hR₂ h1 h2 hIH p n v (by simpa using hs) hv
  | k :: ks, bound, n, v, hb, hs, hv => by
      simp only [sigma]
      refine exists_congr fun a => and_congr_right fun ha => not_congr ?_
      have hsum : ks.sum + (k + n) = (k :: ks).sum + n := by
        simp only [List.sum_cons]; omega
      refine sigma_elimZero hR₂ h1 h2 hIH p ks bound (k + n) _ hb (hsum ▸ hs) ?_
      intro i hi
      by_cases hik : i < k
      · simp only [hik, dite_true]; exact (ha _).trans_le hb
      · simp only [hik, dite_false]; exact hv _ (by omega)

/-- Below any ordinal `c` where all allowed rows `k ≥ 3` are trivial, rows `0, 1, 2`
agree with the two-row pure presentation `R₂`. -/
theorem agree_two_row_below {R R₂ : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2)
    (hR₂ : presents (· ≤ 2) false R₂) {c : O}
    (hTriv : ∀ k ≥ 3, A k → ∀ x z, z < c → (R k x z ↔ x = z)) :
    ∀ y ≤ c, ∀ k ≤ 2, ∀ x, R k x y ↔ R₂ k x y := by
  intro y
  refine WellFoundedLT.induction (motive := fun y => y ≤ c → ∀ k ≤ 2, ∀ x, R k x y ↔ R₂ k x y) y ?_
  intro y ih hyc k hk x
  have hIH : ∀ m ≤ 2, ∀ u v, v < y → (R m u v ↔ R₂ m u v) :=
    fun m hm u v hv => ih v hv (hv.le.trans hyc) m hm u
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [hR.1, hR₂.1]
  · have hAk : A k := by
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> assumption
    rw [hR.2 k hpos hAk, hR₂.2 k hpos hk]
    refine and_congr_right fun hxy => ⟨fun h blocks hlen n p hs v hv => ?_,
      fun h blocks hlen n p hs v hv => ?_⟩
    · have h' := h blocks hlen n (elimZero p) (elimZero_inScope p _ hs) v hv
      rw [sigma_elimZero hR₂ h1 h2 hIH p blocks x n v hxy hs (fun i hi => (hv i hi).trans_le hxy),
        sigma_elimZero hR₂ h1 h2 hIH p blocks y n v le_rfl hs (fun i hi => (hv i hi).trans_le hxy)]
      exact h'
    · have h' := h blocks hlen n (elimHigh A p) (elimHigh_inScope A p _ hs) v hv
      rw [sigma_elimHigh hR h1 h2 hyc hTriv hIH p blocks x n v hxy hs
            (fun i hi => (hv i hi).trans_le hxy),
        sigma_elimHigh hR h1 h2 hyc hTriv hIH p blocks y n v le_rfl hs
            (fun i hi => (hv i hi).trans_le hxy)]
      exact h'

end LowAgreement

/-- Main Theorem (Task 1): No proper row `k ≥ 3` can have its target `c ≤ coreBound`
(in fact, even its source `a` satisfies `coreBound ≤ a < c` for the least target `c`,
and hence every proper `R k a c` with `k ≥ 3` has `coreBound < c`). -/
theorem no_proper_higher_row_le_coreBound {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) :
    ∀ k ≥ 3, A k → ∀ a c, a < c → R k a c → coreBound < c := by
  let S : Set O := {c | ∃ k ≥ 3, A k ∧ ∃ a < c, R k a c}
  by_cases hne : S.Nonempty
  · let c₀ := WellFounded.min Ordinal.lt_wf S hne
    have hc₀_mem : c₀ ∈ S := WellFounded.min_mem Ordinal.lt_wf S hne
    have hc₀_min : ∀ z ∈ S, c₀ ≤ z := fun z hz =>
      le_of_not_gt (WellFounded.not_lt_min Ordinal.lt_wf S hz)
    suffices hcore_lt : coreBound < c₀ by
      intro k hk hAk a c hac hRac
      exact hcore_lt.trans_le (hc₀_min c ⟨k, hk, hAk, a, hac, hRac⟩)
    obtain ⟨k₀, hk₀, hAk₀, a₀, ha₀c₀, hRk₀⟩ := hc₀_mem
    have hTriv : ∀ k ≥ 3, A k → ∀ x z, z < c₀ → (R k x z ↔ x = z) := by
      intro k hk hAk x z hzc
      constructor
      · intro hxz
        have hle : x ≤ z := ((hR.2 k (by omega) hAk x z).mp hxz).1
        rcases hle.lt_or_eq with hlt | rfl
        · exact absurd (hc₀_min z ⟨k, hk, hAk, x, hlt, hxz⟩) hzc.not_ge
        · rfl
      · rintro rfl
        exact row_reflexive hR (by omega) hAk x
    have hAgree2 := agree_two_row_below hR h1 h2 RnWilken313.presents_rows hTriv
    suffices hcore_le : coreBound ≤ a₀ from hcore_le.trans_lt ha₀c₀
    by_contra hlt
    have ha₀_lt : a₀ < coreBound := lt_of_not_ge hlt
    have hA₀_lim : Order.IsSuccLimit a₀ :=
      strict_row_source_isLimit hR (by omega) hAk₀ ha₀c₀ hRk₀
    obtain ⟨w, hw_mono, hw_lt, hw_r2⟩ :=
      exists_strictMono_rowTwo_below hR h1 h2 hk₀ hAk₀ ha₀c₀ hRk₀
    have hw_carlson : ∀ i j, i ≤ j → Alexander313.Carlson.R2 (w i) (w j) := by
      intro i j hij
      have hlt_c₀ : w j < c₀ := (hw_lt j).trans ha₀c₀
      have hlt_cb : w j < coreBound := (hw_lt j).trans ha₀_lt
      have hW : RnWilken313.rows 2 (w i) (w j) := (hAgree2 (w j) hlt_c₀.le 2 le_rfl (w i)).mp (hw_r2 i j hij)
      have hP : Alexander313.Wilken.PureRelations.R2 (w i) (w j) := by
        simpa [RnWilken313.rows] using hW
      exact (RnCoreConverse313.agreement (w i) (w j) hlt_cb).2.mp hP
    have hbound : coreBound ≤ a₀ := by
      unfold coreBound
      apply Ordinal.iSup_le
      intro P
      let index (x : ℚ) (hx : x ∈ P.1.U) := (P.1.U.orderIsoOfFin rfl).symm ⟨x, hx⟩
      let g (x : ℚ) : O := if hx : x ∈ P.1.U then w (index x hx).val else w 0
      have hg_eq (x : ℚ) (hx : x ∈ P.1.U) : g x = w (index x hx).val := by simp [g, hx]
      have hindex {x y : ℚ} (hx : x ∈ P.1.U) (hy : y ∈ P.1.U) (hxy : x ≤ y) :
          index x hx ≤ index y hy := (P.1.U.orderIsoOfFin rfl).symm.monotone hxy
      have hcov : P.1.toStr.CoveringR g := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rw [hg_eq x hx, hg_eq y hy]
          exact hw_mono ((P.1.U.orderIsoOfFin rfl).symm.strictMono hxy)
        · intro x hx y hy hxy
          rw [hg_eq x hx, hg_eq y hy]
          exact Alexander313.Carlson.R2_R1 (hw_carlson _ _ (hindex hx hy (P.2.le₁ x hx y hy hxy)))
        · intro x hx y hy hxy
          rw [hg_eq x hx, hg_eq y hy]
          exact hw_carlson _ _ (hindex hx hy (P.2.le₁ x hx y hy (P.2.sub₂ x hx y hy hxy)))
      let cut : O := P.1.U.sup g + 1
      have hcut : cut < a₀ := hA₀_lim.add_one_lt
        ((Finset.sup_lt_iff hA₀_lim.bot_lt).mpr fun x hx => by
          rw [hg_eq x hx]; exact hw_lt _)
      have hle : (coreRealization P).bound ≤ cut :=
        ((coreRealization P).ordinal.bound_le_iff 0 cut).mpr (by
          intro x hx
          have hxP : x ∈ P.1.U := by
            rw [(coreRealization P).seed] at hx
            exact hx
          exact ((coreRealization P).seed_minimal hcov hxP).trans_lt
            ((Finset.le_sup (f := g) hxP).trans_lt (lt_add_one _)))
      exact hle.trans hcut.le
    exact hlt hbound
  · intro k hk hAk a c hac hRac
    exact absurd ⟨c, k, hk, hAk, a, hac, hRac⟩ hne

/-- All-row `CoreAgreement`: any pure presentation with `A 1` and `A 2` (in particular
`presents (fun _ => True) false R`) agrees with Carlson's `R1, R2` below `coreBound`. -/
theorem all_row_coreAgreement {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) :
    RnCarlson313.CoreAgreement R := by
  have hTriv : ∀ k ≥ 3, A k → ∀ x z, z < coreBound → (R k x z ↔ x = z) := by
    intro k hk hAk x z hzc
    constructor
    · intro hxz
      have hle : x ≤ z := ((hR.2 k (by omega) hAk x z).mp hxz).1
      rcases hle.lt_or_eq with hlt | rfl
      · exact absurd (no_proper_higher_row_le_coreBound hR h1 h2 k hk hAk x z hlt hxz) hzc.not_gt
      · rfl
    · rintro rfl
      exact row_reflexive hR (by omega) hAk x
  have hAgree2 := agree_two_row_below hR h1 h2 RnWilken313.presents_rows hTriv
  intro k hk x y _ hy
  have hW := hAgree2 y hy.le k hk x
  rw [hW]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact RnWilken313.presents_rows.1 x y
  · exact (RnCoreConverse313.agreement x y hy).1
  · exact (RnCoreConverse313.agreement x y hy).2

/-- First three conjuncts of `OriginalProblems.Patterns.ii3 2` for ANY all-row pure
presentation `presents (fun _ => True) false R`. -/
theorem all_row_signed_comparison {R : Rows} (hR : presents (fun _ => True) false R) :
    (∀ c, pattern 2 c → valueIs R 2 c (RnCarlson313.value c)) ∧
    Computable RnCarlson313.test ∧
    ∀ a b, pattern 2 a → pattern 2 b →
      (RnCarlson313.test (a, b) = true ↔ RnCarlson313.value a ≤ RnCarlson313.value b) :=
  ⟨fun _ => RnCarlson313.transfer (all_row_coreAgreement hR trivial trivial),
    RnCarlson313.test_computable,
    fun a b _ _ => RnCarlson313.test_correct a b⟩

/-- Reduction of `OriginalProblems.Patterns.ii3 2 answer` solely to the order type of
unmarked least maxima `RnCarlson313.value '' {c | pattern 2 c}`. -/
theorem ii3_two_of_orderIso {answer : O}
    (hIso : Nonempty ((RnCarlson313.value '' {c | pattern 2 c}) ≃o Set.Iio answer)) :
    OriginalProblems.Patterns.ii3 2 (Or.inl rfl) answer := by
  obtain ⟨R, hR⟩ := Proofs.N27.exists_presents (fun _ => True) false
  obtain ⟨hval, hcomp, htest⟩ := all_row_signed_comparison hR
  exact ⟨R, RnCarlson313.value, hR, hval, ⟨RnCarlson313.test, hcomp, htest⟩, hIso⟩

#print axioms strict_higher_incoming_rowTwo
#print axioms no_proper_higher_row_le_coreBound
#print axioms all_row_coreAgreement
#print axioms all_row_signed_comparison
#print axioms ii3_two_of_orderIso

end LogicUnity.CrossRepo.RnAllRowCore313
