import LogicUnity.CrossRepo.ConeDownStrMVeblen
import LogicUnity.CrossRepo.ConeDownOpusObstruction
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — `q`-Indexed Multi-Stage Strength (`MultiStrongKAt`/`strAt`),
# Family-Level `nodeB`/`zeroK 1` Reflection Algebra, and Unconditional `psiN 2 1 (psiN 2 1 0)` at `n = 1`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction: `Transfer2` / `L 2 < H 4`)
under the fresh module `LogicUnity.CrossRepo.ConeDownQIndexedStrength`:

- **Section 1 (`MTest`, `MultiStrongKAt`, `strAt`, `strAtF`, `stageRelAt`):**
  Packages `MultiStrongKF N k hkN` (all stages `m : ℕ` simultaneously) into a `TestK N k (Tree (sig (k + 1)))`
  instance `MTest N k hkN`, defines `q`-indexed multi-stage strength `MultiStrongKAt` and supremum
  functionals `strAt`/`strAtF`, proves exact equivalences `MultiStrongKAt ↔ · ≤ strAt`,
  `MultiStrongKF ↔ · ≤ strAtF`, `q`-monotonicity, `stageRelAt` monotonicity, and `.ask (newSlot (sig k))`
  threshold projection.
- **Section 2 (Next `β`-Reflecting Ordinal `nextRef` below `ΩN 2`):**
  Constructs `nextRef β α := sInf {γ | α < γ ∧ GenReflect [baseN 2] (fsN 2 1) γ β}` for `β < ΩN 1`,
  `α < ΩN 2`, proves `nextRef β (ΩN 1) = psiN 2 1 β`, strict left-monotonicity on `β < ΩN 1` above `ΩN 1`,
  and the closure laws `nextRef 0 ≤ nfp (ω ^ ·)`, `nextRef (β + 1) ≤ nfp (nextRef β)`, and limit suprema.
- **Section 3 (Family-Level `GoodU` / `GoodC` Reflection Operator Algebra & `nodeB` Transfinite Hierarchy):**
  Defines `GoodU q β G` on `Fam (U (sig 1))` and `GoodC q δ K` on `Fam (C (sig 1))` over `MultiStrongKF 2 0`,
  proving `GoodU 0 0 (one (pendingK 1 0))`, `GoodC 0 1 (one (muK 1))`, `GoodC q (δ * ω)` for `nodeB · .z`,
  and by transfinite induction on `i < ΩN 1`,
  `GoodC q (δ * ω ^ (1 + i)) (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 i))`.
- **Section 4 (`stageRel 0` Domination of `nodeB c (weaken x)` Below `zeroK 1` and `readScoped (zeroK 1)`):**
  Proves pointwise `stageRel 0 x (nodeB c₁ (weaken x) g y) (readScoped (zeroK 1) c₁ T g y)` for all
  `ExtStage0 c₁`, `IncStage 0 g`, `T : Tree (sig 2)`, `x : Tree (sig 0)`, `y : Tree (sig 1)`, yielding
  `stageRel 0 x (nodeB (muK 1) (weaken x) (pendingK 1 n) y) (pendingK 1 (n + 1) y)`.
- **Section 5 (Breaking the Countable Barrier at `n = 1` & Hull-Gap Upgrade):**
  Proves unconditionally:
  1. `MultiStrongKAt 2 0 _ q (psiN 2 1 (ω ^ (1 + q))) (pendingK 1 1 .z)` for all `q < ΩN 1`;
  2. `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1)) (pendingK 1 1 .z)` via `multiStrongK_psiN_join`;
  3. Hull-gap upgrade `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1)) T → MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0)) T`;
  4. `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0)) (pendingK 1 1 .z)` (strictly above `psiN 2 1 (ΩN 1)`),
     plus successor-in-`psiN` lifting `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0 + n)) (pendingK 1 (n + 1) .z)`.
- **Section 6 (`R1Calculator` `< ε₀` Sanity Checks & Axiom Audit).**
-/

namespace LogicUnity.CrossRepo.ConeDownQIndexedStrength

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen

/-! ### Section 1: `MTest`, `MultiStrongKAt`, `strAt`, `strAtF`, and `stageRelAt` -/

section QIndexedStrength

/-- All-stages test structure on `Tree (sig (k + 1))` packaging `MultiStrongKF N k hkN`
as a single `TestK N k (Tree (sig (k + 1)))`. -/
def MTest (N k : ℕ) (hkN : k < N) : TestK N k (Tree (sig (k + 1))) where
  r := stageRel k
  refl := fun _ _ _ _ _ _ _ _ _ => le_rfl
  R := MultiStrongKF N k hkN
  join := by
    intro p t P first co m
    obtain ⟨b, bp, w, L, hL, hdrop⟩ := first
    refine (stageT N k hkN m).join ⟨b, bp, w, L, hL m, ?_⟩ ?_
    · rw [stageT_r]; exact hdrop
    · intro a ea pa ha_lt z hz hc
      obtain ⟨q, qa, w', zw', L', hL', hdrop'⟩ := co a ea pa ha_lt z hz hc
      exact ⟨q, qa, w', zw', L', hL' m, by rw [stageT_r]; exact hdrop'⟩

/-- `q`-indexed multi-stage strength for a single tree `T : Tree (sig (k + 1))`. -/
def MultiStrongKAt (N k : ℕ) (hkN : k < N) (q α : O) (T : Tree (sig (k + 1))) : Prop :=
  MultiStrongKF N k hkN q α (one T)

theorem multiStrongKAt_zero_iff {N k : ℕ} (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) :
    MultiStrongKAt N k hkN 0 α T ↔ MultiStrongK N k hkN α T :=
  Iff.rfl

theorem multiStrongKF_weaken {N k : ℕ} {hkN : k < N} {p q α β : O} {P : Fam (Tree (sig (k + 1)))}
    (h : MultiStrongKF N k hkN p α P) (hpq : p ≤ q) (hβα : β ≤ α) :
    MultiStrongKF N k hkN q β P :=
  (MTest N k hkN).weaken h hpq hβα

theorem multiStrongKAt_weaken {N k : ℕ} {hkN : k < N} {p q α β : O} {T : Tree (sig (k + 1))}
    (h : MultiStrongKAt N k hkN p α T) (hpq : p ≤ q) (hβα : β ≤ α) :
    MultiStrongKAt N k hkN q β T :=
  multiStrongKF_weaken h hpq hβα

theorem multiStrongKF_omegaN_all {N k : ℕ} (hkN : k < N) (q : O) (P : Fam (Tree (sig (k + 1)))) :
    MultiStrongKF N k hkN q (ΩN (k + 1)) P := by
  intro m
  have h0 : (stageT N k hkN m).R q (ΩN (k + 1)) (one (.z : Tree (sig (k + 1)))) :=
    (stageT N k hkN m).weaken (startK hkN m) (zero_le (a := q)) le_rfl
  apply (stageT N k hkN m).project h0
  rintro x _ v _
  refine ⟨.z, rfl, ?_⟩
  rw [stageT_r]
  exact stageRel_zero_le k x v

theorem multiStrongKAt_omegaN_all {N k : ℕ} (hkN : k < N) (q : O) (T : Tree (sig (k + 1))) :
    MultiStrongKAt N k hkN q (ΩN (k + 1)) T :=
  multiStrongKF_omegaN_all hkN q (one T)

/-- Family-level `q`-indexed supremum strength below `ΩN (k + 2)`. -/
noncomputable def strAtF (N k : ℕ) (hkN : k < N) (q : O) (P : Fam (Tree (sig (k + 1)))) : O :=
  sSup {γ : O | γ < ΩN (k + 2) ∧ MultiStrongKF N k hkN q γ P}

/-- Tree-level `q`-indexed supremum strength below `ΩN (k + 2)`. -/
noncomputable def strAt (N k : ℕ) (hkN : k < N) (q : O) (T : Tree (sig (k + 1))) : O :=
  strAtF N k hkN q (one T)

theorem strAt_zero_eq_strM {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    strAt N k hkN 0 T = strM N k hkN T :=
  rfl

theorem strAtF_le_omegaN {N k : ℕ} (hkN : k < N) (q : O) (P : Fam (Tree (sig (k + 1)))) :
    strAtF N k hkN q P ≤ ΩN (k + 2) :=
  csSup_le' fun _ hγ => hγ.1.le

theorem strAt_le_omegaN {N k : ℕ} (hkN : k < N) (q : O) (T : Tree (sig (k + 1))) :
    strAt N k hkN q T ≤ ΩN (k + 2) :=
  strAtF_le_omegaN hkN q (one T)

theorem omegaN_succ_le_strAtF {N k : ℕ} (hkN : k < N) (q : O) (P : Fam (Tree (sig (k + 1)))) :
    ΩN (k + 1) ≤ strAtF N k hkN q P :=
  le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩
    ⟨omegaN_strictMono (Nat.lt_succ_self (k + 1)), multiStrongKF_omegaN_all hkN q P⟩

theorem omegaN_succ_le_strAt {N k : ℕ} (hkN : k < N) (q : O) (T : Tree (sig (k + 1))) :
    ΩN (k + 1) ≤ strAt N k hkN q T :=
  omegaN_succ_le_strAtF hkN q (one T)

theorem multiStrongKF_strAtF {N k : ℕ} (hkN : k < N) (q : O) (P : Fam (Tree (sig (k + 1)))) :
    MultiStrongKF N k hkN q (strAtF N k hkN q P) P := by
  have hbase : PartK k (MTest N k hkN).r (MTest N k hkN).R P q (ΩN (k + 1)) :=
    ⟨P, multiStrongKF_omegaN_all hkN q P, fun x _ v hv => ⟨v, hv, (MTest N k hkN).refl x v⟩⟩
  refine (MTest N k hkN).join ⟨q, le_rfl, ΩN (k + 1), hbase⟩ ?_
  intro a _ qa _ z hz _
  have hne : {γ : O | γ < ΩN (k + 2) ∧ MultiStrongKF N k hkN q γ P}.Nonempty :=
    ⟨ΩN (k + 1), omegaN_strictMono (Nat.lt_succ_self (k + 1)), multiStrongKF_omegaN_all hkN q P⟩
  obtain ⟨γ, ⟨_, hγ⟩, hzγ⟩ := (lt_csSup_iff ⟨ΩN (k + 2), fun _ h => h.1.le⟩ hne).mp hz
  exact ⟨q, qa, γ, hzγ, P, hγ, fun x _ v hv => ⟨v, hv, (MTest N k hkN).refl x v⟩⟩

theorem multiStrongKAt_strAt {N k : ℕ} (hkN : k < N) (q : O) (T : Tree (sig (k + 1))) :
    MultiStrongKAt N k hkN q (strAt N k hkN q T) T :=
  multiStrongKF_strAtF hkN q (one T)

theorem multiStrongKF_iff_le_strAtF {N k : ℕ} (hkN : k < N) {q α : O} (hα : α < ΩN (k + 2))
    (P : Fam (Tree (sig (k + 1)))) :
    MultiStrongKF N k hkN q α P ↔ α ≤ strAtF N k hkN q P := by
  constructor
  · intro h
    exact le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩ ⟨hα, h⟩
  · intro hle
    exact multiStrongKF_weaken (multiStrongKF_strAtF hkN q P) le_rfl hle

theorem multiStrongKAt_iff_le_strAt {N k : ℕ} (hkN : k < N) {q α : O} (hα : α < ΩN (k + 2))
    (T : Tree (sig (k + 1))) :
    MultiStrongKAt N k hkN q α T ↔ α ≤ strAt N k hkN q T :=
  multiStrongKF_iff_le_strAtF hkN hα (one T)

theorem strAtF_mono_q {N k : ℕ} (hkN : k < N) {p q : O} (hpq : p ≤ q) (P : Fam (Tree (sig (k + 1)))) :
    strAtF N k hkN p P ≤ strAtF N k hkN q P :=
  csSup_le' fun _ ⟨hγ, hP⟩ =>
    le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩
      ⟨hγ, multiStrongKF_weaken hP hpq le_rfl⟩

theorem strAt_mono_q {N k : ℕ} (hkN : k < N) {p q : O} (hpq : p ≤ q) (T : Tree (sig (k + 1))) :
    strAt N k hkN p T ≤ strAt N k hkN q T :=
  strAtF_mono_q hkN hpq (one T)

/-- Threshold-restricted `stageRel`: `T₁ ≤ T₂` under `stageRel k x` for all `x` with `q ≤ evalM k x`. -/
def stageRelAt (k : ℕ) (q : O) (T₁ T₂ : Tree (sig (k + 1))) : Prop :=
  ∀ x : Tree (sig k), q ≤ evalM k x → stageRel k x T₁ T₂

theorem multiStrongKAt_mono_stageRelAt {N k : ℕ} {hkN : k < N} {q α : O} {T₁ T₂ : Tree (sig (k + 1))}
    (hrel : stageRelAt k q T₁ T₂) (h₁ : MultiStrongKAt N k hkN q α T₁) :
    MultiStrongKAt N k hkN q α T₂ := by
  apply (MTest N k hkN).project h₁
  rintro x hx _ rfl
  exact ⟨T₁, rfl, hrel x hx⟩

theorem strAt_mono_stageRelAt {N k : ℕ} (hkN : k < N) {q : O} {T₁ T₂ : Tree (sig (k + 1))}
    (hrel : stageRelAt k q T₁ T₂) :
    strAt N k hkN q T₁ ≤ strAt N k hkN q T₂ :=
  csSup_le' fun _ ⟨hγ, h₁⟩ =>
    le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩
      ⟨hγ, multiStrongKAt_mono_stageRelAt hrel h₁⟩

/-- Uniform threshold projection for `.ask (newSlot (sig k)) f`. -/
theorem strAt_ask_new_of_uniform {N k : ℕ} (hkN : k < N) {q : O} {T₀ : Tree (sig (k + 1))}
    (f : (sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))
    (h : ∀ x : Tree (sig k), q ≤ evalM k x → stageRel k x T₀ (f (cast (newSlot_get (sig k)).symm x))) :
    strAt N k hkN q T₀ ≤ strAt N k hkN q (.ask (newSlot (sig k)) f) := by
  apply strAt_mono_stageRelAt hkN
  intro x hx ds c q' hq' hc u hu
  rw [evalStage_ask_new]
  exact h x hx ds c q' hq' hc u hu

end QIndexedStrength

/-! ### Section 2: Next `β`-Reflecting Ordinal `nextRef` Below `ΩN 2` -/

section NextRef

/-- The least ordinal `γ > α` that is `β`-reflecting in `[baseN 2]`, `fsN 2 1`. -/
noncomputable def nextRef (β α : O) : O :=
  sInf {γ : O | α < γ ∧ GenReflect [baseN 2] (fsN 2 1) γ β}

private theorem nfp_opow_lt_omegaN_two {α : O} (hα : α < ΩN 2) :
    Ordinal.nfp (fun x : O => ω ^ x) (α + 1) < ΩN 2 := by
  have hiter : ∀ m : ℕ, (fun x : O => ω ^ x)^[m] (α + 1) < ΩN 2 := by
    intro m
    induction m with
    | zero => exact omegaN_succ_succ hα
    | succ m ih => rw [Function.iterate_succ_apply']; exact omegaN_succ_pow ih
  have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph_succ 1
  exact (Ordinal.nfp_le fun m =>
    Ordinal.le_iSup (fun j => (fun x : O => ω ^ x)^[j] (α + 1)) m).trans_lt
    (iSup_lt_omegaN_succ hnat hiter)

private theorem iterate_le_nfp_q (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a :=
  Ordinal.nfp_le_iff.mp le_rfl n

private theorem lt_nfp_exists_q {f : O → O} {a x : O} (hx : x < Ordinal.nfp f a) :
    ∃ n : ℕ, x < f^[n] a := by
  by_contra! h
  exact hx.not_ge (Ordinal.nfp_le h)

private theorem E_iSup_of_E {ι : Type*} [Nonempty ι] [Small.{0} ι] {f : ι → O}
    (hfE : ∀ i, E (f i)) (hlim : Order.IsSuccLimit (⨆ i, f i)) :
    E (⨆ i, f i) := by
  rw [O6Gain2.E]
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    apply Ordinal.iSup_le
    intro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
    exact (pow (hfE i) hi).le.trans (Ordinal.le_iSup f i)
  · exact right_le_opow _ one_lt_omega0

private theorem isSuccLimit_iSup_of_no_max {ι : Type*} [Nonempty ι] [Small.{0} ι] {f : ι → O}
    (hpos : ∃ i, 0 < f i) (hnomax : ∀ i, ∃ j, f i < f j) :
    Order.IsSuccLimit (⨆ i, f i) := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hsup_pos : 0 < ⨆ i, f i := hi₀.trans_le (Ordinal.le_iSup f i₀)
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt hsup_pos, fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hb.lt
  obtain ⟨j, hij⟩ := hnomax i
  exact hb.2 hi (hij.trans_le (Ordinal.le_iSup f j))

theorem nextRef_le {β α γ : O} (hαγ : α < γ) (hγ : GenReflect [baseN 2] (fsN 2 1) γ β) :
    nextRef β α ≤ γ :=
  csInf_le (OrderBot.bddBelow _) ⟨hαγ, hγ⟩

/-- Existence of a `β`-reflecting ordinal strictly above `α` and strictly below `ΩN 2`,
for every `β < ΩN 1` and `α < ΩN 2`. -/
theorem exists_genReflect_above {β : O} (hβ : β < ΩN 1) :
    ∀ {α : O}, α < ΩN 2 → ∃ γ < ΩN 2, α < γ ∧ GenReflect [baseN 2] (fsN 2 1) γ β := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro α hα
    refine ⟨phiStep 1 α, ?_, phiStep_gt 1 α, ?_⟩
    · rw [phiStep_one_eq_nfp_opow]; exact nfp_opow_lt_omegaN_two hα
    · rw [GenReflect]
      exact ⟨phiStep_E 0 α, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
  | add_one β ih =>
    have hβ_lt : β < ΩN 1 := (lt_add_one β).trans hβ
    have hspec : ∀ {a : O}, a < ΩN 2 →
        a < nextRef β a ∧ nextRef β a < ΩN 2 ∧ GenReflect [baseN 2] (fsN 2 1) (nextRef β a) β := by
      intro a ha
      obtain ⟨γ, hγ_lt, haγ, hγ_ref⟩ := ih hβ_lt ha
      have hne : {x : O | a < x ∧ GenReflect [baseN 2] (fsN 2 1) x β}.Nonempty := ⟨γ, haγ, hγ_ref⟩
      have hmem := csInf_mem hne
      exact ⟨hmem.1, (nextRef_le haγ hγ_ref).trans_lt hγ_lt, hmem.2⟩
    intro α hα
    let γ := Ordinal.nfp (nextRef β) (α + 1)
    have hiter_lt : ∀ m : ℕ, (nextRef β)^[m] (α + 1) < ΩN 2 := by
      intro m
      induction m with
      | zero => exact omegaN_succ_succ hα
      | succ m ihm => rw [Function.iterate_succ_apply']; exact (hspec ihm).2.1
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ 1
    have hγ_lt : γ < ΩN 2 :=
      (Ordinal.nfp_le fun m => Ordinal.le_iSup (fun j => (nextRef β)^[j] (α + 1)) m).trans_lt
        (iSup_lt_omegaN_succ hnat hiter_lt)
    have hαγ : α < γ := (lt_add_one α).trans_le (iterate_le_nfp_q (nextRef β) (α + 1) 0)
    have hγ_lim : Order.IsSuccLimit γ := by
      rw [Order.isSuccLimit_iff]
      refine ⟨not_isMin_of_lt ((zero_le (a := α)).trans_lt hαγ), fun b hb => ?_⟩
      obtain ⟨m, hm⟩ := lt_nfp_exists_q hb.lt
      have hstep : (nextRef β)^[m] (α + 1) < (nextRef β)^[m + 1] (α + 1) := by
        rw [Function.iterate_succ_apply']; exact (hspec (hiter_lt m)).1
      exact hb.2 hm (hstep.trans_le (iterate_le_nfp_q (nextRef β) (α + 1) (m + 1)))
    have hγE : E γ := by
      rw [O6Gain2.E]
      apply le_antisymm
      · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hγ_lim]
        apply Ordinal.iSup_le
        intro ⟨x, hx⟩
        obtain ⟨m, hm⟩ := lt_nfp_exists_q hx
        have hstep : (nextRef β)^[m] (α + 1) < (nextRef β)^[m + 1] (α + 1) := by
          rw [Function.iterate_succ_apply']; exact (hspec (hiter_lt m)).1
        have hEm1 : E ((nextRef β)^[m + 1] (α + 1)) := by
          rw [Function.iterate_succ_apply']; exact (hspec (hiter_lt m)).2.2.e
        exact (pow hEm1 (hm.trans hstep)).le.trans (iterate_le_nfp_q (nextRef β) (α + 1) (m + 1))
      · exact right_le_opow _ one_lt_omega0
    refine ⟨γ, hγ_lt, hαγ, ?_⟩
    rw [GenReflect]
    refine ⟨hγE, fun u hu _ x hx => ?_⟩
    have hu_le : u ≤ β := Order.le_of_lt_add_one hu
    obtain ⟨m, hm⟩ := lt_nfp_exists_q hx
    let c := (nextRef β)^[m + 1] (α + 1)
    have hxc : x < c := hm.trans (by dsimp only [c]; rw [Function.iterate_succ_apply']; exact (hspec (hiter_lt m)).1)
    have hc_lt : c < γ := by
      have h1 : c < (nextRef β)^[m + 2] (α + 1) := by
        rw [Function.iterate_succ_apply']; exact (hspec (hiter_lt (m + 1))).1
      exact h1.trans_le (iterate_le_nfp_q (nextRef β) (α + 1) (m + 2))
    have href_c : GenReflect [baseN 2] (fsN 2 1) c β := by
      change GenReflect [baseN 2] (fsN 2 1) ((nextRef β)^[m + 1] (α + 1)) β
      rw [Function.iterate_succ_apply']
      exact (hspec (hiter_lt m)).2.2
    exact ⟨c, hxc, hc_lt, href_c.down hu_le⟩
  | limit β hlim ih =>
    intro α hα
    let a₀ : O := max α (ΩN 1)
    have ha₀_lt : a₀ < ΩN 2 := max_lt hα (omegaN_strictMono (Nat.lt_succ_self 1))
    have hspec : ∀ u : Set.Iio β,
        a₀ < nextRef u.val a₀ ∧ nextRef u.val a₀ < ΩN 2 ∧
        GenReflect [baseN 2] (fsN 2 1) (nextRef u.val a₀) u.val := by
      intro u
      obtain ⟨γ, hγ_lt, haγ, hγ_ref⟩ := ih u.val u.2 (u.2.trans hβ) ha₀_lt
      have hne : {x : O | a₀ < x ∧ GenReflect [baseN 2] (fsN 2 1) x u.val}.Nonempty := ⟨γ, haγ, hγ_ref⟩
      have hmem := csInf_mem hne
      exact ⟨hmem.1, (nextRef_le haγ hγ_ref).trans_lt hγ_lt, hmem.2⟩
    have hstrict : ∀ u v : Set.Iio β, u.val < v.val → nextRef u.val a₀ < nextRef v.val a₀ := by
      intro u v huv
      have hv := hspec v
      have hu_lt_γ : u.val < nextRef v.val a₀ :=
        ((u.2.trans hβ).trans_le (le_max_right α (ΩN 1))).trans hv.1
      obtain ⟨c, h1, h2, h3⟩ := hv.2.2.sub huv (GenHull.old hu_lt_γ) hv.1
      exact (nextRef_le h1 h3).trans_lt h2
    let γ := ⨆ u : Set.Iio β, nextRef u.val a₀
    haveI : Nonempty (Set.Iio β) := ⟨⟨0, hlim.pos⟩⟩
    have hcard : #(Set.Iio β) < Cardinal.lift.{1, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
      have hle : #(Set.Iio β) ≤ #(Set.Iio (ΩN 1)) :=
        Cardinal.mk_le_mk_of_subset fun x hx => hx.trans hβ
      rw [card_Iio_omegaN 1] at hle
      exact hle.trans_lt (Cardinal.lift_lt.mpr (aleph_le_lt_succ (j := 0) (k := 0) (by omega)))
    have hγ_lt : γ < ΩN 2 := iSup_lt_omegaN_succ hcard (fun u => (hspec u).2.1)
    have hαγ : α < γ :=
      (le_max_left α (ΩN 1)).trans_lt ((hspec ⟨0, hlim.pos⟩).1.trans_le
        (Ordinal.le_iSup (fun u : Set.Iio β => nextRef u.val a₀) ⟨0, hlim.pos⟩))
    have hnomax : ∀ u : Set.Iio β, ∃ v : Set.Iio β, nextRef u.val a₀ < nextRef v.val a₀ := by
      intro u
      exact ⟨⟨u.val + 1, hlim.add_one_lt u.2⟩, hstrict u ⟨u.val + 1, hlim.add_one_lt u.2⟩ (lt_add_one u.val)⟩
    have hγ_lim : Order.IsSuccLimit γ :=
      isSuccLimit_iSup_of_no_max ⟨⟨0, hlim.pos⟩, (zero_le (a := a₀)).trans_lt (hspec ⟨0, hlim.pos⟩).1⟩ hnomax
    have hγE : E γ := E_iSup_of_E (fun u => (hspec u).2.2.e) hγ_lim
    refine ⟨γ, hγ_lt, hαγ, ?_⟩
    rw [GenReflect]
    refine ⟨hγE, fun u hu _ x hx => ?_⟩
    obtain ⟨v, hv⟩ := Ordinal.lt_iSup_iff.mp hx
    let w : Set.Iio β := ⟨max u v.val + 1, hlim.add_one_lt (max_lt hu v.2)⟩
    have hvw : v.val < w.val := (le_max_right u v.val).trans_lt (lt_add_one _)
    have huw : u ≤ w.val := (le_max_left u v.val).trans (lt_add_one _).le
    let w' : Set.Iio β := ⟨w.val + 1, hlim.add_one_lt w.2⟩
    have hxc : x < nextRef w.val a₀ := hv.trans (hstrict v w hvw)
    have hc_lt : nextRef w.val a₀ < γ :=
      (hstrict w w' (lt_add_one w.val)).trans_le (Ordinal.le_iSup (fun t : Set.Iio β => nextRef t.val a₀) w')
    exact ⟨nextRef w.val a₀, hxc, hc_lt, (hspec w).2.2.down huw⟩

theorem nextRef_spec {β α : O} (hβ : β < ΩN 1) (hα : α < ΩN 2) :
    α < nextRef β α ∧ nextRef β α < ΩN 2 ∧ GenReflect [baseN 2] (fsN 2 1) (nextRef β α) β := by
  obtain ⟨γ, hγ_lt, hαγ, hγ_ref⟩ := exists_genReflect_above hβ hα
  have hne : {x : O | α < x ∧ GenReflect [baseN 2] (fsN 2 1) x β}.Nonempty := ⟨γ, hαγ, hγ_ref⟩
  have hmem := csInf_mem hne
  exact ⟨hmem.1, (nextRef_le hαγ hγ_ref).trans_lt hγ_lt, hmem.2⟩

theorem nextRef_E {β α : O} (hβ : β < ΩN 1) (hα : α < ΩN 2) : E (nextRef β α) :=
  (nextRef_spec hβ hα).2.2.e

theorem nextRef_mono_right {β α₁ α₂ : O} (hβ : β < ΩN 1) (hα₂ : α₂ < ΩN 2) (h12 : α₁ ≤ α₂) :
    nextRef β α₁ ≤ nextRef β α₂ :=
  nextRef_le (h12.trans_lt (nextRef_spec hβ hα₂).1) (nextRef_spec hβ hα₂).2.2

theorem nextRef_mono_left {β₁ β₂ α : O} (hβ₂ : β₂ < ΩN 1) (hα : α < ΩN 2) (h12 : β₁ ≤ β₂) :
    nextRef β₁ α ≤ nextRef β₂ α :=
  nextRef_le (nextRef_spec hβ₂ hα).1 ((nextRef_spec hβ₂ hα).2.2.down h12)

theorem nextRef_strictMono_left {β₁ β₂ α : O} (hβ₂ : β₂ < ΩN 1) (hα_ge : ΩN 1 ≤ α)
    (hα_lt : α < ΩN 2) (h12 : β₁ < β₂) :
    nextRef β₁ α < nextRef β₂ α := by
  have hspec := nextRef_spec hβ₂ hα_lt
  have hβ₁_lt : β₁ < nextRef β₂ α := ((h12.trans hβ₂).trans_le hα_ge).trans hspec.1
  obtain ⟨c, h1, h2, h3⟩ := hspec.2.2.sub h12 (GenHull.old hβ₁_lt) hspec.1
  exact (nextRef_le h1 h3).trans_lt h2

theorem nextRef_eq_psiN {β : O} (hβ : β < ΩN 1) : nextRef β (ΩN 1) = psiN 2 1 β := by
  apply le_antisymm
  · exact nextRef_le (psiN_spec 2 1 β).1 (psiN_spec 2 1 β).2.2
  · have hspec := nextRef_spec hβ (omegaN_strictMono (Nat.lt_succ_self 1))
    exact genPsi_le hspec.1 hspec.2.2

theorem nextRef_zero_le_nfp_opow {α : O} :
    nextRef 0 α ≤ Ordinal.nfp (fun x : O => ω ^ x) (α + 1) := by
  rw [← phiStep_one_eq_nfp_opow]
  refine nextRef_le (phiStep_gt 1 α) ?_
  rw [GenReflect]
  exact ⟨phiStep_E 0 α, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩

theorem nextRef_succ_le_nfp {β α : O} (hβ : β < ΩN 1) (hα : α < ΩN 2) :
    nextRef (β + 1) α ≤ Ordinal.nfp (nextRef β) (α + 1) := by
  let γ := Ordinal.nfp (nextRef β) (α + 1)
  have hiter_lt : ∀ m : ℕ, (nextRef β)^[m] (α + 1) < ΩN 2 := by
    intro m
    induction m with
    | zero => exact omegaN_succ_succ hα
    | succ m ihm => rw [Function.iterate_succ_apply']; exact (nextRef_spec hβ ihm).2.1
  have hαγ : α < γ := (lt_add_one α).trans_le (iterate_le_nfp_q (nextRef β) (α + 1) 0)
  have hγ_lim : Order.IsSuccLimit γ := by
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt ((zero_le (a := α)).trans_lt hαγ), fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := lt_nfp_exists_q hb.lt
    have hstep : (nextRef β)^[m] (α + 1) < (nextRef β)^[m + 1] (α + 1) := by
      rw [Function.iterate_succ_apply']; exact (nextRef_spec hβ (hiter_lt m)).1
    exact hb.2 hm (hstep.trans_le (iterate_le_nfp_q (nextRef β) (α + 1) (m + 1)))
  have hγE : E γ := by
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hγ_lim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨m, hm⟩ := lt_nfp_exists_q hx
      have hstep : (nextRef β)^[m] (α + 1) < (nextRef β)^[m + 1] (α + 1) := by
        rw [Function.iterate_succ_apply']; exact (nextRef_spec hβ (hiter_lt m)).1
      have hEm1 : E ((nextRef β)^[m + 1] (α + 1)) := by
        rw [Function.iterate_succ_apply']; exact nextRef_E hβ (hiter_lt m)
      exact (pow hEm1 (hm.trans hstep)).le.trans (iterate_le_nfp_q (nextRef β) (α + 1) (m + 1))
    · exact right_le_opow _ one_lt_omega0
  refine nextRef_le hαγ ?_
  rw [GenReflect]
  refine ⟨hγE, fun u hu _ x hx => ?_⟩
  have hu_le : u ≤ β := Order.le_of_lt_add_one hu
  obtain ⟨m, hm⟩ := lt_nfp_exists_q hx
  let c := (nextRef β)^[m + 1] (α + 1)
  have hxc : x < c := hm.trans (by dsimp only [c]; rw [Function.iterate_succ_apply']; exact (nextRef_spec hβ (hiter_lt m)).1)
  have hc_lt : c < γ := by
    have h1 : c < (nextRef β)^[m + 2] (α + 1) := by
      rw [Function.iterate_succ_apply']; exact (nextRef_spec hβ (hiter_lt (m + 1))).1
    exact h1.trans_le (iterate_le_nfp_q (nextRef β) (α + 1) (m + 2))
  have href_c : GenReflect [baseN 2] (fsN 2 1) c β := by
    change GenReflect [baseN 2] (fsN 2 1) ((nextRef β)^[m + 1] (α + 1)) β
    rw [Function.iterate_succ_apply']
    exact (nextRef_spec hβ (hiter_lt m)).2.2
  exact ⟨c, hxc, hc_lt, href_c.down hu_le⟩

/-- Cofinal limit supremum bound for `nextRef`: if `f : ι → O` is cofinal below a limit
`λ < ΩN 1` and `ΩN 1 ≤ α < ΩN 2`, then `nextRef λ α ≤ ⨆ i, nextRef (f i) α`. -/
theorem nextRef_limit_le_iSup {ι : Type*} [Nonempty ι] [Small.{0} ι] {lam α : O} {f : ι → O}
    (hlam : lam < ΩN 1)
    (hα_ge : ΩN 1 ≤ α) (hα_lt : α < ΩN 2)
    (hflt : ∀ i, f i < lam) (hcof : ∀ u < lam, ∃ i, u < f i) :
    nextRef lam α ≤ ⨆ i, nextRef (f i) α := by
  let γ := ⨆ i, nextRef (f i) α
  have hf_lt_Ω1 : ∀ i, f i < ΩN 1 := fun i => (hflt i).trans hlam
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hαγ : α < γ :=
    (nextRef_spec (hf_lt_Ω1 i₀) hα_lt).1.trans_le (Ordinal.le_iSup (fun i => nextRef (f i) α) i₀)
  have hnomax : ∀ i, ∃ j, nextRef (f i) α < nextRef (f j) α := by
    intro i
    obtain ⟨j, hj⟩ := hcof (f i) (hflt i)
    exact ⟨j, nextRef_strictMono_left (hf_lt_Ω1 j) hα_ge hα_lt hj⟩
  have hγ_lim : Order.IsSuccLimit γ :=
    isSuccLimit_iSup_of_no_max ⟨i₀, (zero_le (a := α)).trans_lt (nextRef_spec (hf_lt_Ω1 i₀) hα_lt).1⟩ hnomax
  have hγE : E γ := E_iSup_of_E (fun i => nextRef_E (hf_lt_Ω1 i) hα_lt) hγ_lim
  refine nextRef_le hαγ ?_
  rw [GenReflect]
  refine ⟨hγE, fun u hu _ x hx => ?_⟩
  obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
  obtain ⟨j, hj⟩ := hcof (max u (f i)) (max_lt hu (hflt i))
  obtain ⟨j', hj'⟩ := hcof (f j) (hflt j)
  have hxc : x < nextRef (f j) α :=
    hi.trans (nextRef_strictMono_left (hf_lt_Ω1 j) hα_ge hα_lt ((le_max_right u (f i)).trans_lt hj))
  have hc_lt : nextRef (f j) α < γ :=
    (nextRef_strictMono_left (hf_lt_Ω1 j') hα_ge hα_lt hj').trans_le
      (Ordinal.le_iSup (fun t => nextRef (f t) α) j')
  exact ⟨nextRef (f j) α, hxc, hc_lt,
    (nextRef_spec (hf_lt_Ω1 j) hα_lt).2.2.down ((le_max_left u (f i)).trans hj.le)⟩

end NextRef

/-! ### Section 3: Family-Level `GoodU` / `GoodC` Reflection Operator Algebra & `nodeB` Hierarchy -/

section ReflectionOperatorAlgebra

/-- Uniform `evalStage 0`-extensivity for a level-1 body `c : C (sig 1)`. -/
def ExtStage0 (c : C (sig 1)) : Prop :=
  ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (q : O) (x : Tree (sig 0)),
    q ≤ evalM 0 x → ExtC 0 q c₀ → ∀ (u₀ : U (sig 0)), IncK 0 q u₀ →
    ∀ (g : U (sig 1)),
      (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x)

theorem incStage_of_extStage0 {c : C (sig 1)} (hc : ExtStage0 c) {g : U (sig 1)}
    (hg : IncStage 0 g) : IncStage 0 (c g) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ v
  have hgv := hg ds c₀ q x hx hc₀ u₀ hu₀
  exact (hgv v).trans (hc ds c₀ q x hx hc₀ u₀ hu₀ g hgv v)

theorem extStage0_muK_one : ExtStage0 (muK 1) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have hdy : dy g v 1 = g (g v) := rfl
  have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) := by
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (hg (g v)).trans_le
      (hdy ▸ Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (j + 1)) x)) 0)
  exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c₀ u₀ x hg v v)

theorem evalM_evalStage_nodeB_gt {ds : List (Tree (sig 1))} {c₀ : C (sig 0)} {u₀ : U (sig 0)}
    {x : Tree (sig 0)} (t : Tree (sig 1)) {c : C (sig 1)}
    (hc : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (v : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t g v) x) := by
  induction t generalizing c g v with
  | z =>
    have hcg : ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g w) x) :=
      fun w => (hg w).trans (hc g hg w)
    have hdy : dy c g 1 = c (c g) := rfl
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (hc (c g) hcg v).trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) v) x)) 0)
  | s t ih =>
    have hc1 : ∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t g₁ w) x) :=
      fun g₁ hg₁ w => (hc g₁ hg₁ w).trans (ih hc hg₁ w)
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x) <
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c t) t g v) x) :=
      (ih hc hg v).trans (ih hc1 hg v)
    have hdy : dy (fun e => nodeB e t) c 1 = nodeB (nodeB c t) t := rfl
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e t) c (n + 1) g v) x)) 0)
  | lim f ih =>
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc hg v).trans_le
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (f (n + 1)) g v) x)) 0)
  | ask i f ih =>
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
    subst heq
    rw [nodeB, evalStage_ask_new]
    exact ih _ hc hg v

theorem extStage0_nodeB {c : C (sig 1)} (hc : ExtStage0 c) (t : Tree (sig 1)) :
    ExtStage0 (nodeB c t) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have h1 := hc ds c₀ q x hx hc₀ u₀ hu₀
  exact (h1 g hg v).trans (evalM_evalStage_nodeB_gt t h1 hg v)

theorem stageRel_nodeB_zero_le_weaken {c : C (sig 1)} (hc : ExtStage0 c) {g : U (sig 1)}
    (hg : IncStage 0 g) (y : Tree (sig 0)) (x : Tree (sig 0)) (v : Tree (sig 1)) :
    stageRel 0 x (nodeB c .z g v) (nodeB c (weaken y) g v) := by
  intro ds c₀ q hx hc₀ u₀ hu₀
  have hcs := hc ds c₀ q x hx hc₀ u₀ hu₀
  have hgs := hg ds c₀ q x hx hc₀ u₀ hu₀
  induction y with
  | z => exact le_rfl
  | s y ih =>
    change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.s (weaken y)) g v) x)
    have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken y) g v) x) := ih
    have hc1 : ∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken y) g₁ w) x) :=
      fun g₁ hg₁ w => (hcs g₁ hg₁ w).trans (evalM_evalStage_nodeB_gt (weaken y) hcs hg₁ w)
    have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken y) g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y)) (weaken y) g v) x) :=
      (evalM_evalStage_nodeB_gt (weaken y) hc1 hgs v).le
    have hdy : dy (fun e => nodeB e (weaken y)) c 1 = nodeB (nodeB c (weaken y)) (weaken y) := rfl
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (h1.trans h2).trans
      (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken y)) c (n + 1) g v) x)) 0)
  | lim f ih =>
    change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.lim fun n => weaken (f n)) g v) x)
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih 1).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken (f (n + 1))) g v) x)) 0)
  | ask i _ => exact absurd i.isLt (by simp [sig])

/-- Family-level `U (sig 1)` reflection strength: `G` advances `MultiStrongKF 2 0` from `α`
to `nextRef β α` uniformly above threshold `q`. -/
def GoodU (q β : O) (G : Fam (U (sig 1))) : Prop :=
  (∀ u, G u → IncStage 0 u) ∧
  ∀ ⦃p α : O⦄ ⦃P : Fam (Tree (sig 1))⦄, q ≤ p → ΩN 1 ≤ α → α < ΩN 2 →
    MultiStrongKF 2 0 (by omega) p α P →
    MultiStrongKF 2 0 (by omega) p (nextRef β α) (pair (fun v u => u v) P G)

/-- Family-level `C (sig 1)` reflection-shift strength: `K` shifts `GoodU p β G` to
`GoodU p (β + δ)` uniformly above threshold `q`. -/
def GoodC (q δ : O) (K : Fam (C (sig 1))) : Prop :=
  (∀ c, K c → ExtStage0 c) ∧
  ∀ ⦃p β : O⦄ ⦃G : Fam (U (sig 1))⦄, q ≤ p → β < ΩN 1 →
    GoodU p β G → GoodU p (β + δ) (pair (fun u c => c u) G K)

theorem goodU_weaken {p q β₁ β₂ : O} {G : Fam (U (sig 1))}
    (hG : GoodU p β₂ G) (hpq : p ≤ q) (hβ₂ : β₂ < ΩN 1) (h12 : β₁ ≤ β₂) :
    GoodU q β₁ G := by
  refine ⟨hG.1, fun p' α P hqp' hα_ge hα_lt hP => ?_⟩
  exact multiStrongKF_weaken (hG.2 (hpq.trans hqp') hα_ge hα_lt hP) le_rfl
    (nextRef_mono_left hβ₂ hα_lt h12)

theorem goodU_pendingK_zero : GoodU 0 0 (one (pendingK 1 0)) := by
  refine ⟨by rintro _ rfl; exact incStage_pendingK 0 0, ?_⟩
  intro p α P _ _ _ hP
  have htow : MultiStrongKF 2 0 (by omega) p (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))
      (fun w => ∃ u, P u ∧ w = nodeF (seedK 1) .z u) :=
    towerKF hP
  have hproj : MultiStrongKF 2 0 (by omega) p (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))
      (pair (fun v u => u v) P (one (pendingK 1 0))) := by
    apply (MTest 2 0 (by omega)).project htow
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    exact ⟨nodeF (seedK 1) .z v, ⟨v, hv, rfl⟩, stageRel_nodeF_seedK_le_pendingK 0 0 x v⟩
  exact multiStrongKF_weaken hproj le_rfl nextRef_zero_le_nfp_opow

theorem goodC_muK_one : GoodC 0 1 (one (muK 1)) := by
  refine ⟨by rintro _ rfl; exact extStage0_muK_one, ?_⟩
  intro p β G _ hβ hG
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, _, rfl, rfl⟩
    exact incStage_muK (hG.1 u hu)
  · intro p' α P hpp' hα_ge hα_lt hP
    let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (one (muK 1)))
    have hiter : ∀ j : ℕ, ∃ H : Fam (Tree (sig 1)),
        (nextRef β)^[j] α < ΩN 2 ∧
        ΩN 1 ≤ (nextRef β)^[j] α ∧
        MultiStrongKF 2 0 (by omega) p' ((nextRef β)^[j] α) H ∧
        (∀ v, P v → ∀ u, G u → H (u^[j] v)) := by
      intro j
      induction j with
      | zero =>
        exact ⟨P, hα_lt, hα_ge, hP, fun _ hv _ _ => hv⟩
      | succ j ih =>
        obtain ⟨H, hlt, hge, hH, hmem⟩ := ih
        refine ⟨pair (fun v u => u v) H G, ?_, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply']; exact (nextRef_spec hβ hlt).2.1
        · rw [Function.iterate_succ_apply']; exact hge.trans (nextRef_spec hβ hlt).1.le
        · rw [Function.iterate_succ_apply']; exact hG.2 hpp' hge hlt hH
        · intro v hv u hu
          rw [Function.iterate_succ_apply']
          exact ⟨u^[j] v, hmem v hv u hu, u, hu, rfl⟩
    have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
        ((nextRef β)^[2 ^ (n + 1)] α) := by
      intro n
      obtain ⟨H, _, _, hH, hmem⟩ := hiter (2 ^ (n + 1))
      refine ⟨H, hH, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨dy u v (n + 1), hmem v hv u hu, ?_⟩
      intro ds c₀ q₀ hx hc₀ u₀ hu₀
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (dy u v (n + 1)) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeF u .z v) x) := by
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u v (j + 1)) x)) n
      exact h1.trans (stageRel_nodeF_zero_le_muK (hG.1 u hu) x v ds c₀ q₀ hx hc₀ u₀ hu₀)
    have hjoin : MultiStrongKF 2 0 (by omega) p' (Ordinal.nfp (nextRef β) (α + 1)) Q := by
      refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub 0⟩ ?_
      intro a _ pa _ z hz _
      obtain ⟨m, hm⟩ := lt_nfp_exists_q hz
      have hstep : (nextRef β)^[m] (α + 1) ≤ (nextRef β)^[m + 1] α := by
        rw [Function.iterate_succ_apply]
        have h1 : α + 1 ≤ nextRef β α := Order.add_one_le_of_lt (nextRef_spec hβ hα_lt).1
        have hmono : ∀ k a b, a < ΩN 2 → b < ΩN 2 → a ≤ b →
            (nextRef β)^[k] a ≤ (nextRef β)^[k] b ∧ (nextRef β)^[k] b < ΩN 2 := by
          intro k
          induction k with
          | zero => intro a b _ hb hab; exact ⟨hab, hb⟩
          | succ k ihk =>
            intro a b ha hb hab
            obtain ⟨h1', h2'⟩ := ihk a b ha hb hab
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact ⟨nextRef_mono_right hβ h2' h1', (nextRef_spec hβ h2').2.1⟩
        exact (hmono m (α + 1) (nextRef β α) (omegaN_succ_succ hα_lt) (nextRef_spec hβ hα_lt).2.1 h1).1
      have hinc : ∀ k₁ k₂, k₁ ≤ k₂ → (nextRef β)^[k₁] α ≤ (nextRef β)^[k₂] α := by
        intro k₁ k₂ h12
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
        clear h12
        induction d with
        | zero => simp
        | succ d ihd =>
          have hlt_d : (nextRef β)^[k₁ + d] α < ΩN 2 := (hiter (k₁ + d)).choose_spec.1
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact ihd.trans (nextRef_spec hβ hlt_d).1.le
      have hpow : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
      exact ⟨p', pa, _, hm.trans_le (hstep.trans (hinc (m + 1) (2 ^ (m + 1)) hpow)), hsub m⟩
    exact multiStrongKF_weaken hjoin le_rfl (nextRef_succ_le_nfp hβ hα_lt)

private theorem omegaN_succ_mul {k : ℕ} {a b : O} (ha : a < ΩN (k + 1)) (hb : b < ΩN (k + 1)) :
    a * b < ΩN (k + 1) := by
  have h1 : a * b ≤ ω ^ a * ω ^ b :=
    mul_le_mul' (right_le_opow a one_lt_omega0) (right_le_opow b one_lt_omega0)
  rw [← opow_add] at h1
  exact h1.trans_lt (omegaN_succ_pow (omegaN_succ_add ha hb))

theorem goodC_nodeB_zero {q δ : O} {K : Fam (C (sig 1))}
    (hδ_pos : 0 < δ) (hδ_lt : δ < ΩN 1) (hK : GoodC q δ K) :
    GoodC q (δ * ω) (fun d => ∃ c, K c ∧ d = nodeB c .z) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact extStage0_nodeB (hK.1 c hc) .z
  · intro p β G hqp hβ hG
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
      exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) .z) (hG.1 u hu)
    · intro p' α P hpp' hα_ge hα_lt hP
      let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z))
      have hiter : ∀ j : ℕ, ∃ G' : Fam (U (sig 1)),
          GoodU p (β + δ * (j : O)) G' ∧
          (∀ u, G u → ∀ c, K c → G' (c^[j] u)) := by
        intro j
        induction j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨G, hG, fun _ hu _ _ => hu⟩
        | succ j ih =>
          obtain ⟨G', hG', hmem⟩ := ih
          have hβj : β + δ * (j : O) < ΩN 1 :=
            omegaN_succ_add hβ (omegaN_succ_mul hδ_lt ((Ordinal.natCast_lt_omega0 j).trans (omega0_lt_omegaN_succ 0)))
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
          refine ⟨pair (fun u c => c u) G' K, hK.2 hqp hβj hG', ?_⟩
          intro u hu c hc
          rw [Function.iterate_succ_apply']
          exact ⟨c^[j] u, hmem u hu c hc, c, hc, rfl⟩
      have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
          (nextRef (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α) := by
        intro n
        obtain ⟨G', hG', hmem⟩ := hiter (2 ^ (n + 1))
        refine ⟨pair (fun v u => u v) P G', ?_, ?_⟩
        · exact hG'.2 hpp' hα_ge hα_lt hP
        · rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
          refine ⟨dy c u (n + 1) v, ⟨v, hv, dy c u (n + 1), hmem u hu c hc, rfl⟩, ?_⟩
          intro ds c₀ q₀ hx hc₀ u₀ hu₀
          rw [nodeB, evalStage_lim, evalM_lim_tree]
          exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c u (j + 1) v) x)) n
      have hjoin : MultiStrongKF 2 0 (by omega) p'
          (⨆ n : ℕ, nextRef (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α) Q := by
        refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub 0⟩ ?_
        intro a _ pa _ z hz _
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
        exact ⟨p', pa, _, hn, hsub n⟩
      have hlam_lt : β + δ * ω < ΩN 1 :=
        omegaN_succ_add hβ (omegaN_succ_mul hδ_lt (omega0_lt_omegaN_succ 0))
      have hle : nextRef (β + δ * ω) α ≤ ⨆ n : ℕ, nextRef (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α := by
        apply nextRef_limit_le_iSup hlam_lt hα_ge hα_lt
        · intro n
          exact (isNormal_add_right β).strictMono
            ((isNormal_mul_right hδ_pos).strictMono (Ordinal.natCast_lt_omega0 _))
        · intro u hu
          have hnorm := (isNormal_add_right β).comp (isNormal_mul_right hδ_pos)
          obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hu
          exact ⟨j, hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))⟩
      exact multiStrongKF_weaken hjoin le_rfl hle

/-- Transfinite `nodeB` reflection-shift hierarchy: for every `i < ΩN 1`,
`aboveB K i := pair (fun c t => nodeB c (weaken t)) K (aboveK 0 i)` amplifies `GoodC q δ K`
by `ω ^ (1 + i)`. -/
theorem goodC_aboveB (i : O) (hi : i < ΩN 1) :
    ∀ {q δ : O} {K : Fam (C (sig 1))}, 0 < δ → δ < ΩN 1 → GoodC q δ K →
      GoodC q (δ * ω ^ (1 + i)) (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 i)) := by
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro q δ K hδ_pos hδ_lt hK
    rw [add_zero, opow_one]
    have h0 := goodC_nodeB_zero hδ_pos hδ_lt hK
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extStage0_nodeB (hK.1 c hc) (weaken y)
    · intro p β G hqp hβ hG
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu)
      · intro p' α P hpp' hα_ge hα_lt hP
        have hbase := (h0.2 hqp hβ hG).2 hpp' hα_ge hα_lt hP
        apply (MTest 2 0 (by omega)).project hbase
        rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩, rfl⟩
        refine ⟨nodeB c .z u v, ⟨v, hv, nodeB c .z u, ⟨u, hu, nodeB c .z, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        exact stageRel_nodeB_zero_le_weaken (hK.1 c hc) (hG.1 u hu) y x v
  | add_one j ih =>
    intro q δ K hδ_pos hδ_lt hK
    have hj_lt : j < ΩN 1 := (lt_add_one j).trans hi
    have h1j_lt : 1 + j < ΩN 1 := omegaN_succ_add (big (omegaN_succ_E 0)) hj_lt
    have hpow_lt : ω ^ (1 + j) < ΩN 1 := omegaN_succ_pow h1j_lt
    have hK1 : GoodC q (δ * ω ^ (1 + j)) (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 j)) :=
      ih hj_lt hδ_pos hδ_lt hK
    have hδ1_pos : 0 < δ * ω ^ (1 + j) := mul_pos hδ_pos (opow_pos _ omega0_pos)
    have hδ1_lt : δ * ω ^ (1 + j) < ΩN 1 := omegaN_succ_mul hδ_lt hpow_lt
    have hK2 : GoodC q ((δ * ω ^ (1 + j)) * ω ^ (1 + j))
        (pair (fun c t => nodeB c (weaken t))
          (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 j)) (aboveK 0 j)) :=
      ih hj_lt hδ1_pos hδ1_lt hK1
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extStage0_nodeB (hK.1 c hc) (weaken y)
    · intro p β G hqp hβ hG
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu)
      · intro p' α P hpp' hα_ge hα_lt hP
        have hstep2 := (hK2.2 hqp hβ hG).2 hpp' hα_ge hα_lt hP
        have hproj : MultiStrongKF 2 0 (by omega) p' (nextRef (β + (δ * ω ^ (1 + j)) * ω ^ (1 + j)) α)
            (pair (fun v u => u v) P (pair (fun u c => c u) G
              (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 (j + 1))))) := by
          apply (MTest 2 0 (by omega)).project hstep2
          rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩, rfl⟩
          have hsub : ∃ y' : Tree (sig 0), j ≤ evalM 0 y' ∧
              stageRel 0 x (nodeB (nodeB c (weaken y')) (weaken y') u v) (nodeB c (weaken y) u v) := by
            have hk : j < evalM 0 y := lt_of_lt_of_le (lt_add_one j) hy
            clear hy
            induction y with
            | z =>
              rw [evalM_zero_tree] at hk
              exact False.elim ((not_lt_of_ge (zero_le (a := j))) hk)
            | s y =>
              rw [evalM_succ_tree] at hk
              refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
              intro ds c₀ q₀ hx hc₀ u₀ hu₀
              change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y)) (weaken y) u v) x) ≤
                evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.s (weaken y)) u v) x)
              have hdy : dy (fun e => nodeB e (weaken y)) c 1 = nodeB (nodeB c (weaken y)) (weaken y) := rfl
              rw [nodeB, evalStage_lim, evalM_lim_tree]
              exact hdy ▸ Ordinal.le_iSup
                (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken y)) c (n + 1) u v) x)) 0
            | lim f ihf =>
              rw [evalM_lim_tree] at hk
              obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp hk
              obtain ⟨y', hy', hrel⟩ := ihf (b + 1) bh
              refine ⟨y', hy', fun ds c₀ q₀ hx hc₀ u₀ hu₀ => ?_⟩
              change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y')) (weaken y') u v) x) ≤
                evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.lim fun n => weaken (f n)) u v) x)
              rw [nodeB, evalStage_lim, evalM_lim_tree]
              exact (hrel ds c₀ q₀ hx hc₀ u₀ hu₀).trans
                (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken (f (n + 1))) u v) x)) b)
            | ask r _ => exact absurd r.isLt (by simp [sig])
          obtain ⟨y', hy', hrel⟩ := hsub
          exact ⟨nodeB (nodeB c (weaken y')) (weaken y') u v,
            ⟨v, hv, nodeB (nodeB c (weaken y')) (weaken y') u,
              ⟨u, hu, nodeB (nodeB c (weaken y')) (weaken y'),
                ⟨nodeB c (weaken y'), ⟨c, hc, y', hy', rfl⟩, y', hy', rfl⟩, rfl⟩, rfl⟩,
            hrel⟩
        have hβ2_lt : β + (δ * ω ^ (1 + j)) * ω ^ (1 + j) < ΩN 1 :=
          omegaN_succ_add hβ (omegaN_succ_mul hδ1_lt hpow_lt)
        have hle_exp : δ * ω ^ (1 + (j + 1)) ≤ (δ * ω ^ (1 + j)) * ω ^ (1 + j) := by
          rw [← add_assoc, opow_add_one, ← mul_assoc]
          exact mul_le_mul_right
            (by simpa [opow_one] using opow_le_opow_right omega0_pos (le_self_add (a := 1) (b := j))) _
        exact multiStrongKF_weaken hproj le_rfl
          (nextRef_mono_left hβ2_lt hα_lt (add_le_add le_rfl hle_exp))
  | limit lam hlim ih =>
    intro q δ K hδ_pos hδ_lt hK
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extStage0_nodeB (hK.1 c hc) (weaken y)
    · intro p β G hqp hβ hG
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu)
      · intro p' α P hpp' hα_ge hα_lt hP
        let Q := pair (fun v u => u v) P (pair (fun u c => c u) G
          (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 lam)))
        have hsub : ∀ j : Set.Iio lam,
            PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
              (nextRef (β + δ * ω ^ (1 + j.val)) α) := by
          intro j
          have hKj := ih j.val j.2 (j.2.trans hi) hδ_pos hδ_lt hK
          refine ⟨_, (hKj.2 hqp hβ hG).2 hpp' hα_ge hα_lt hP, ?_⟩
          rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, j.2.le.trans hy, rfl⟩, rfl⟩, rfl⟩,
            (MTest 2 0 (by omega)).refl x _⟩
        haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.pos⟩⟩
        have hjoin : MultiStrongKF 2 0 (by omega) p'
            (⨆ j : Set.Iio lam, nextRef (β + δ * ω ^ (1 + j.val)) α) Q := by
          refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub ⟨0, hlim.pos⟩⟩ ?_
          intro a _ pa _ z hz _
          obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
          exact ⟨p', pa, _, hj, hsub j⟩
        let f : O → O := fun x => β + δ * ω ^ (1 + x)
        have hf_norm : Order.IsNormal f :=
          ((isNormal_add_right β).comp (isNormal_mul_right hδ_pos)).comp
            ((isNormal_opow one_lt_omega0).comp (isNormal_add_right 1))
        have htarget_lt : β + δ * ω ^ (1 + lam) < ΩN 1 :=
          omegaN_succ_add hβ (omegaN_succ_mul hδ_lt (omegaN_succ_pow (omegaN_succ_add (big (omegaN_succ_E 0)) hi)))
        have hle : nextRef (β + δ * ω ^ (1 + lam)) α ≤
            ⨆ j : Set.Iio lam, nextRef (β + δ * ω ^ (1 + j.val)) α := by
          apply nextRef_limit_le_iSup htarget_lt hα_ge hα_lt
          · intro j
            exact hf_norm.strictMono j.2
          · intro u hu
            change u < f lam at hu
            rw [hf_norm.apply_of_isSuccLimit hlim] at hu
            obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hu
            exact ⟨j, hj⟩
        exact multiStrongKF_weaken hjoin le_rfl hle

end ReflectionOperatorAlgebra

/-! ### Section 4: `stageRel 0` Domination of `nodeB c (weaken x)` Below `zeroK 1` and `readScoped (zeroK 1)` -/

section StageRelZeroKOne

private abbrev slot0 : Fin (sig 1).length := newSlot (sig 0)

private theorem evalM_evalStage_foldReqB_zero_gt
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    (t₀ : Tree (sig 1)) {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (v : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x) <
      evalM 0 (evalStage 0 ds c₀ u₀ (((canonEnv 1).R.alg slot0).b c₁ t₀ g v) x) := by
  let H0 := fun a e => nodeB e ((canonEnv 1).R.liftReply slot0 a)
  have hfold : ∀ (t : Tree (sig 1)) {c' : C (sig 1)},
      (∀ g', (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g' w) x)) →
      ∀ {g' : U (sig 1)},
        (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (c' g' w) x) <
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g' w) x) := by
    intro t
    induction t with
    | z =>
      intro c' hc' g' hg' w
      rw [foldReqB]
      dsimp only
      rw [evalStage_ask_new]
      exact evalM_evalStage_nodeB_gt _ hc' hg' w
    | s t ih =>
      intro c' hc' g' hg' w
      have hc1 : ∀ g₁, (∀ y, evalM 0 (evalStage 0 ds c₀ u₀ y x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ y) x)) →
          ∀ y, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ y) x) <
            evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g₁ y) x) :=
        fun g₁ hg₁ y => (hc' g₁ hg₁ y).trans (ih hc' hg₁ y)
      have hstep := (ih hc' hg' w).trans (ih hc1 hg' w)
      have hdy : dy (fun e => foldReqB slot0 H0 e t) c' 1 =
          foldReqB slot0 H0 (foldReqB slot0 H0 c' t) t := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact hstep.trans_le
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB slot0 H0 e t) c' (n + 1) g' w) x)) 0)
    | lim f ih =>
      intro c' hc' g' hg' w
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg' w).trans_le
        (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' (f (n + 1)) g' w) x)) 0)
    | ask i f ih =>
      intro c' hc' g' hg' w
      have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
      subst heq
      rw [foldReqB, evalStage_ask_new]
      exact ih _ hc' hg' w
  rw [Ready.alg]
  exact hfold t₀ hc₁ hg v

/-- Pointwise `stageRel 0` domination of `nodeB c₁ (weaken x) g y` below `zeroK 1 c₁ g y`. -/
theorem evalM_evalStage_nodeB_weaken_le_zeroK_one
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (y : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g y) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (zeroK 1 c₁ g y) x) := by
  let H0 := fun a e => nodeB e ((canonEnv 1).R.liftReply slot0 a)
  have hfold : ∀ (t : Tree (sig 1)) {c' : C (sig 1)},
      (∀ g', (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g' w) x)) →
      ∀ {g' : U (sig 1)},
        (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken x) g' w) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g' w) x) := by
    intro t
    induction t with
    | z =>
      intro c' _ g' _ w
      rw [foldReqB]
      dsimp only
      rw [evalStage_ask_new]
      rfl
    | s t ih =>
      intro c' hc' g' hg' w
      let c₂ : C (sig 1) := foldReqB slot0 H0 c' t
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken x) g' w) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g' w) x) := ih hc' hg' w
      have hc₂ : ∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x)) →
          ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₁ v) x) := by
        intro g₁ hg₁ v
        have hgt := evalM_evalStage_foldReqB_zero_gt ds c₀ u₀ x t hc' hg₁ v
        rw [Ready.alg] at hgt
        exact (hc' g₁ hg₁ v).trans hgt
      have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g' w) x) <
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c₂ t g' w) x) := by
        have hgt := evalM_evalStage_foldReqB_zero_gt ds c₀ u₀ x t hc₂ hg' w
        rw [Ready.alg] at hgt
        exact hgt
      have hdy : dy (fun e => foldReqB slot0 H0 e t) c' 1 =
          foldReqB slot0 H0 c₂ t := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2.le).trans
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB slot0 H0 e t) c' (n + 1) g' w) x)) 0)
    | lim f ih =>
      intro c' hc' g' hg' w
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg' w).trans
        (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' (f (n + 1)) g' w) x)) 0)
    | ask i f ih =>
      intro c' hc' g' hg' w
      have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
      subst heq
      rw [foldReqB, evalStage_ask_new]
      exact ih _ hc' hg' w
  change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g y) x) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ (((canonEnv 1).R.alg slot0).b c₁ y g y) x)
  rw [Ready.alg]
  exact hfold y hc₁ hg y

/-- Pointwise `stageRel 0` domination of `nodeB c₁ (weaken x) g y` below `readScoped (zeroK 1) c₁ T g y`
for EVERY `T : Tree (sig 2)`. -/
theorem evalM_evalStage_nodeB_weaken_le_readScoped_one
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    (T : Tree (sig 2)) {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (y : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g y) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ T g y) x) := by
  induction T generalizing c₁ g y with
  | z =>
    rw [DotConeOwnerComposition.readScoped.eq_def]
    exact evalM_evalStage_nodeB_weaken_le_zeroK_one ds c₀ u₀ x hc₁ hg y
  | s T ih =>
    let c₂ : C (sig 1) := readScoped (zeroK 1) c₁ T
    have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g y) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g y) x) := ih hc₁ hg y
    have hc₂ : ∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₁ v) x) :=
      fun g₁ hg₁ v => (hc₁ g₁ hg₁ v).trans
        ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T hc₁ hg₁ v))
    have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g y) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₂ T g y) x) :=
      (lt_add_one _).le.trans (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T hc₂ hg y)
    have hdy : dy (fun d => readScoped (zeroK 1) d T) c₁ 1 = readScoped (zeroK 1) c₂ T := rfl
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
    exact (h1.trans h2).trans
      (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun d => readScoped (zeroK 1) d T) c₁ (n + 1) g y) x)) 0)
  | lim f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc₁ hg y).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (f (n + 1)) g y) x)) 0)
  | ask i f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    by_cases hi : i.val < (sig 1).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]
      have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
      subst hj
      rw [evalStage_ask_new]
      exact ih _ hc₁ hg y
    · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]
      exact ih _ hc₁ hg y

/-- `pendingK 1 (n + 1) y` pointwise dominates `nodeB (muK 1) (weaken x) (pendingK 1 n) y`
under `stageRel 0 x` for every `n : ℕ`, `x : Tree (sig 0)`, `y : Tree (sig 1)`. -/
theorem stageRel_nodeB_weaken_le_pendingK_succ (n : ℕ) (x : Tree (sig 0)) (y : Tree (sig 1)) :
    stageRel 0 x (nodeB (muK 1) (weaken x) (pendingK 1 n) y) (pendingK 1 (n + 1) y) := by
  intro ds c₀ q hx hc₀ u₀ hu₀
  exact evalM_evalStage_nodeB_weaken_le_readScoped_one ds c₀ u₀ x (pendingK 2 n .z)
    (extStage0_muK_one ds c₀ q x hx hc₀ u₀ hu₀)
    (incStage_pendingK 0 n ds c₀ q x hx hc₀ u₀ hu₀) y

end StageRelZeroKOne

/-! ### Section 5: Breaking the Countable Barrier — `psiN 2 1 (ΩN 1)` and `psiN 2 1 (psiN 2 1 0)` at `n = 1` -/

section BreakingCountableBarrier

private theorem psiN_mono_two_one {a b : O} (hab : a ≤ b) :
    psiN 2 1 a ≤ psiN 2 1 b :=
  genPsi_le (psiN_spec 2 1 b).1 ((psiN_spec 2 1 b).2.2.down hab)

/-- **`q`-Indexed Transfinite Strength of `pendingK 1 1 .z`:**
For every `q < ΩN 1`, `pendingK 1 1 .z` attains `MultiStrongKAt 2 0 _ q (psiN 2 1 (ω ^ (1 + q)))`. -/
theorem multiStrongKAt_pendingK_one_one {q : O} (hq : q < ΩN 1) :
    MultiStrongKAt 2 0 (by omega) q (psiN 2 1 (ω ^ (1 + q))) (pendingK 1 1 .z) := by
  have hB := goodC_aboveB q hq zero_lt_one (big (omegaN_succ_E 0)) goodC_muK_one
  have hU := hB.2 (zero_le (a := q)) (omegaN_pos 1) (goodU_weaken goodU_pendingK_zero (zero_le (a := q)) (omegaN_pos 1) le_rfl)
  have hF := hU.2 le_rfl le_rfl (omegaN_strictMono (Nat.lt_succ_self 1))
    (multiStrongKAt_omegaN_all (N := 2) (k := 0) (by omega) q .z)
  have hpow_lt : ω ^ (1 + q) < ΩN 1 :=
    omegaN_succ_pow (omegaN_succ_add (big (omegaN_succ_E 0)) hq)
  have heq : nextRef (0 + 1 * ω ^ (1 + q)) (ΩN 1) = psiN 2 1 (ω ^ (1 + q)) := by
    rw [zero_add, one_mul]
    exact nextRef_eq_psiN hpow_lt
  rw [heq] at hF
  apply (MTest 2 0 (by omega)).project hF
  rintro x hx _ rfl
  refine ⟨nodeB (muK 1) (weaken x) (pendingK 1 0) .z, ?_, stageRel_nodeB_weaken_le_pendingK_succ 0 x .z⟩
  exact ⟨.z, rfl, nodeB (muK 1) (weaken x) (pendingK 1 0),
    ⟨pendingK 1 0, rfl, nodeB (muK 1) (weaken x), ⟨muK 1, rfl, x, hx, rfl⟩, rfl⟩, rfl⟩

/-- **Breaking the Countable Barrier at `n = 1`:**
Unconditionally in ZFC, `pendingK 1 1 .z` attains `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1))`. -/
theorem multiStrongK_pendingK_one_one_psiN_omegaN_one :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ΩN 1)) (pendingK 1 1 .z) := by
  apply multiStrongK_psiN_join
  intro m a ea _ ha_lt x hx_lt hx_hull
  have hx_lt_a : x < a := oldHull_gen (N := 2) (k := 0) (by omega) ea hx_lt hx_hull
  have hq_lt_a : x + 1 < a := plus ea hx_lt_a (big ea)
  have hq_lt_Ω1 : x + 1 < ΩN 1 := hq_lt_a.trans ha_lt
  have hpow_lt : ω ^ (1 + (x + 1)) < ΩN 1 :=
    omegaN_succ_pow (omegaN_succ_add (big (omegaN_succ_E 0)) hq_lt_Ω1)
  have h1 : x + 1 ≤ 1 + (x + 1) := le_add_self
  have hx_lt_pow : x < ω ^ (1 + (x + 1)) :=
    (lt_add_one x).trans_le (h1.trans (right_le_opow _ one_lt_omega0))
  have hx_hull_psi : GenHull [baseN 2] (fsN 2 1) (psiN 2 1 (ω ^ (1 + (x + 1)))) x :=
    GenHull.old (hx_lt.trans (psiN_spec 2 1 (ω ^ (1 + (x + 1)))).1)
  have hpsi_lt : psiN 2 1 x < psiN 2 1 (ω ^ (1 + (x + 1))) :=
    psiN_lt_of_hull hx_lt_pow hx_hull_psi
  refine ⟨x + 1, hq_lt_a, psiN 2 1 (ω ^ (1 + (x + 1))), psiN_E 2 1 _, hpsi_lt, ?_⟩
  exact ⟨one (pendingK 1 1 .z), multiStrongKAt_pendingK_one_one hq_lt_Ω1 m,
    fun _ _ _ hv => ⟨_, hv, (stageT 2 0 (by omega) m).refl ..⟩⟩

/-- **Hull-Gap Upgrade (`psiN 2 1 (ΩN 1)` → `psiN 2 1 (psiN 2 1 0)`):**
Because `GenHull [baseN 2] (fsN 2 0) a` contains no elements in `[a, psiN 2 1 0)` for any
epsilon number `a < ΩN 1`, any tree achieving `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1))`
automatically achieves `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0))`. -/
theorem multiStrongK_psiN_omegaN_one_to_psiN_zero {T : Tree (sig 1)}
    (h : MultiStrongK 2 0 (by omega) (psiN 2 1 (ΩN 1)) T) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (psiN 2 1 0)) T := by
  apply multiStrongK_psiN_join
  intro m a ea ha_pos ha_lt x hx_lt hx_hull
  have hx_lt_a : x < a := by
    induction hx_hull with
    | old hz => exact hz
    | c hc =>
      simp only [List.mem_singleton] at hc
      subst hc
      exact False.elim (hx_lt.not_ge (psiN_spec 2 1 0).2.1.le)
    | @add u v _ _ ihu ihv =>
      exact plus ea (ihu (le_self_add.trans_lt hx_lt)) (ihv (le_add_self.trans_lt hx_lt))
    | @exp u _ ihu =>
      exact pow ea (ihu ((right_le_opow u one_lt_omega0).trans_lt hx_lt))
    | @app f u hf _ _ =>
      have hf_eq : f = psiN 2 1 := by
        have hfs : fsN 2 0 = [psiN 2 1] := rfl
        rw [hfs, List.mem_singleton] at hf
        exact hf
      subst hf_eq
      exact False.elim (hx_lt.not_ge (psiN_mono_two_one (zero_le (a := u))))
  have hx_lt_Ω1 : x < ΩN 1 := hx_lt_a.trans ha_lt
  have hpsi_lt : psiN 2 1 x < psiN 2 1 (ΩN 1) :=
    psiN_lt_of_hull hx_lt_Ω1 (GenHull.old (hx_lt_Ω1.trans (psiN_spec 2 1 (ΩN 1)).1))
  refine ⟨0, ha_pos, psiN 2 1 (ΩN 1), psiN_E 2 1 (ΩN 1), hpsi_lt, ?_⟩
  exact ⟨one T, h m, fun _ _ _ hv => ⟨_, hv, (stageT 2 0 (by omega) m).refl ..⟩⟩

/-- **Unconditional Level-2 Strength at `n = 1` Beyond `psiN 2 1 (ΩN 1)`:**
`pendingK 1 1 .z` attains `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0))`, strictly exceeding
`psiN 2 1 (ΩN 1)` since `ΩN 1 < psiN 2 1 0 = ε_{ΩN 1 + 1}`. -/
theorem multiStrongK_pendingK_one_one_psiN_psiN_zero :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (psiN 2 1 0)) (pendingK 1 1 .z) :=
  multiStrongK_psiN_omegaN_one_to_psiN_zero multiStrongK_pendingK_one_one_psiN_omegaN_one

/-- Strict separation: `psiN 2 1 (ΩN 1) < psiN 2 1 (psiN 2 1 0)`. -/
theorem psiN_omegaN_one_lt_psiN_psiN_zero :
    psiN 2 1 (ΩN 1) < psiN 2 1 (psiN 2 1 0) :=
  psiN_lt_of_hull (psiN_spec 2 1 0).1
    (GenHull.old ((psiN_spec 2 1 0).1.trans_le (psiN_mono_two_one (zero_le (a := psiN 2 1 0)))))

/-- **Successor-in-`psiN` Upgrade via `towerK`:**
If `MultiStrongK 2 0 _ (psiN 2 1 β) T`, then `nodeF (seedK 1) .z T` attains
`MultiStrongK 2 0 _ (psiN 2 1 (β + 1))`. -/
theorem multiStrongK_nodeF_seedK_psiN_succ {β : O} {T : Tree (sig 1)}
    (h : MultiStrongK 2 0 (by omega) (psiN 2 1 β) T) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (β + 1)) (nodeF (seedK 1) .z T) := by
  have htow : MultiStrongK 2 0 (by omega) (Ordinal.nfp (fun x : O => ω ^ x) (psiN 2 1 β + 1))
      (nodeF (seedK 1) .z T) :=
    towerK h
  have hE : E (Ordinal.nfp (fun x : O => ω ^ x) (psiN 2 1 β + 1)) := by
    rw [← phiStep_one_eq_nfp_opow]; exact phiStep_E 0 _
  have hgt : psiN 2 1 β < Ordinal.nfp (fun x : O => ω ^ x) (psiN 2 1 β + 1) := by
    rw [← phiStep_one_eq_nfp_opow]; exact phiStep_gt 1 _
  apply multiStrongK_psiN_join
  intro m a _ ha_pos _ x hx_lt _
  have hx_le : x ≤ β := Order.le_of_lt_add_one hx_lt
  refine ⟨0, ha_pos, Ordinal.nfp (fun x : O => ω ^ x) (psiN 2 1 β + 1), hE,
    (psiN_mono_two_one hx_le).trans_lt hgt, ?_⟩
  exact ⟨one (nodeF (seedK 1) .z T), htow m,
    fun _ _ _ hv => ⟨_, hv, (stageT 2 0 (by omega) m).refl ..⟩⟩

/-- **Iterated Tower Above `psiN 2 1 (psiN 2 1 0)` for All `n : ℕ`:**
`pendingK 1 (n + 1) .z` attains `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0 + n))` unconditionally. -/
theorem multiStrongK_pendingK_one_succ_psiN_add_nat (n : ℕ) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (psiN 2 1 0 + (n : O))) (pendingK 1 (n + 1) .z) := by
  induction n with
  | zero =>
    simpa using multiStrongK_pendingK_one_one_psiN_psiN_zero
  | succ n ih =>
    have hstep := multiStrongK_nodeF_seedK_psiN_succ ih
    rw [Nat.cast_succ, ← add_assoc]
    apply (MTest 2 0 (by omega)).project hstep
    rintro x _ _ rfl
    exact ⟨nodeF (seedK 1) .z (pendingK 1 (n + 1) .z), rfl,
      stageRel_nodeF_seedK_pendingK_le_succ 0 (n + 1) x⟩

end BreakingCountableBarrier

/-! ### Section 6: `R1Calculator` `< ε₀` Sanity Checks & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_q_indexed_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

#print axioms MTest
#print axioms multiStrongKAt_iff_le_strAt
#print axioms strAt_mono_q
#print axioms strAt_ask_new_of_uniform
#print axioms nextRef_spec
#print axioms nextRef_eq_psiN
#print axioms nextRef_succ_le_nfp
#print axioms nextRef_limit_le_iSup
#print axioms goodU_pendingK_zero
#print axioms goodC_muK_one
#print axioms goodC_nodeB_zero
#print axioms goodC_aboveB
#print axioms stageRel_nodeB_weaken_le_pendingK_succ
#print axioms multiStrongKAt_pendingK_one_one
#print axioms multiStrongK_pendingK_one_one_psiN_omegaN_one
#print axioms multiStrongK_psiN_omegaN_one_to_psiN_zero
#print axioms multiStrongK_pendingK_one_one_psiN_psiN_zero
#print axioms psiN_omegaN_one_lt_psiN_psiN_zero
#print axioms multiStrongK_nodeF_seedK_psiN_succ
#print axioms multiStrongK_pendingK_one_succ_psiN_add_nat
#print axioms r1_cone_down_q_indexed_check

end LogicUnity.CrossRepo.ConeDownQIndexedStrength
