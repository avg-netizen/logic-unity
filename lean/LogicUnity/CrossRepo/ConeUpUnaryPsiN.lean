import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.BOFixedPoint
import R1Calculator

/-!
# CONE Up: Direct Uniform Collapsing Upper Bound in Repo Unary `ConeBuchholzNCardinal.psiN`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Up direction: `B ≤ O` / `Bheight ≤ O`) by proving
the unconditional ZFC uniform `N`-cardinal collapsing upper bound on `DotConeCompactRank.compactTree n`
and `DotConeCompactRank.fundamentalTree m` **directly in the repository's own unary collapsing
hierarchy `ConeBuchholzNCardinal.psiN`** (without introducing any auxiliary binary collapsing
function):

1. **Section 1**: Monotonicity and hull-closure lemmas for `ConeBuchholzNCardinal.psiN`,
   cardinal proxies `cardProxy N k`, `HullBelow N r M`, and `ValidM N r M`.
2. **Section 2**: Scope-indexed `InTree` bound for `DotConeOwnerComposition.Tree (sig r)`,
   height dominance (`InTree → height ≤ a`), `weaken`, and `ReadyOk`.
3. **Section 3**: Index-shifting `ReflectU` (`β ↦ β + ω ^ γ` inside `psiN N r`) and `ReflectC`
   (`γ ↦ γ + ω ^ δ`), closing `nodeAlgs`, `reqAlgs`, `Ready.alg`, `boundedAlgs`, `seed`, `mu`,
   `zero`, `readScoped`, `singleHead`, and `singleton` solely inside `ConeBuchholzNCardinal.psiN`.
4. **Section 4**: Unconditional uniform upper bounds on `pendingPositive`, `compactTree n`,
   `compactTree 1 < psiN 1 0 (capN 1) ≤ howardThreshold`, `fundamentalTree m`,
   `Bheight ≤ ⨆ N, psiN (N + 1) 0 (capN (N + 1)) < ω₁`, and the direct reduction of `CONE Up`
   (`Bheight ≤ O`) to the Buchholz-side unary comparison
   `∀ N, ∃ k, psiN (N + 1) 0 (capN (N + 1)) ≤ index (level k)`.
5. **Section 5**: `R1Calculator` `by decide` checks below `ε₀` and `#print axioms` audit.
-/

namespace LogicUnity.CrossRepo.ConeUpUnaryPsiN

open Ordinal Order
open O6Gain2 (E ep)
open O10Gain2 (dy)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
  (ΩN baseN capN omegaN_strictMono omegaN_pos omegaN_zero omegaN_one
   omega0_lt_omegaN_succ baseN_lt_omegaN_succ baseN_strictMono baseN_mono
   aleph_succ_isRegular aleph0_lt_aleph_succ lt_omegaN_iff_card_lt
   iSup_lt_omegaN_succ omegaN_succ_add omegaN_succ_pow omegaN_succ_succ
   omegaN_succ_E capN_E baseN_lt_capN capN_one E_isPrincipal_add
   GenHull GenReflect genPsi genPsi_spec genPsi_le
   fsN psiN psiN_mem_fsN psiN_spec psiN_E psiN_lt_of_hull psiN_one_le_howard)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.DotConeCompactRank
open LogicUnity.CrossRepo.DotBuchholzReference (level index)
open LogicUnity.CrossRepo (howardThreshold)
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

/-! ### Section 1: Unary `psiN` Lemmas, Cardinal Proxies, `HullBelow`, and `ValidM` -/

section UnaryHull

theorem psiN_mono (N k : ℕ) {γ₁ γ₂ : O} (h : γ₁ ≤ γ₂) :
    psiN N k γ₁ ≤ psiN N k γ₂ := by
  have hs := psiN_spec N k γ₂
  exact genPsi_le hs.1 (hs.2.2.down h)

theorem one_lt_of_E {b : O} (hb : E b) : (1 : O) < b := by
  rw [← hb, ← opow_zero (ω : O)]
  exact (isNormal_opow one_lt_omega0).strictMono (ep hb)

theorem add_one_lt_of_E {a b : O} (hb : E b) (hab : a < b) : a + 1 < b :=
  E_isPrincipal_add hb hab (one_lt_of_E hb)

theorem opow_lt_of_E {a b : O} (hb : E b) (hab : a < b) : ω ^ a < b := by
  rw [← hb]
  exact (isNormal_opow one_lt_omega0).strictMono hab

theorem add_le_add_l (c : O) {a b : O} (h : a ≤ b) : c + a ≤ c + b :=
  (Ordinal.isNormal_add_right c).monotone h

theorem add_lt_add_l (c : O) {a b : O} (h : a < b) : c + a < c + b :=
  (Ordinal.isNormal_add_right c).strictMono h

theorem mul_lt_mul_l {c a b : O} (hc : 0 < c) (h : a < b) : c * a < c * b :=
  (Ordinal.isNormal_mul_right hc).strictMono h

theorem opow_add_one (a b : O) : a ^ (b + 1) = a ^ b * a := by
  rw [opow_add, opow_one]

theorem one_add_opow_le_opow_add_one (γ : O) : (1 : O) + ω ^ γ ≤ ω ^ γ + 1 := by
  rcases eq_or_lt_of_le (zero_le (a := γ)) with h0 | hpos
  · rw [← h0]; simp
  · have h1γ : (1 : O) ≤ γ := by simpa using Order.succ_le_of_lt hpos
    have hγ : (1 : O) + (γ - 1) = γ := Ordinal.add_sub_cancel_of_le h1γ
    set x := ω ^ (γ - 1)
    have h1x : (1 : O) ≤ x := by
      simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le (a := γ - 1))
    have hx : (1 : O) + (x - 1) = x := Ordinal.add_sub_cancel_of_le h1x
    have h1ω : (1 : O) + ω = ω := by simp
    have heq : (1 : O) + ω ^ γ = ω ^ γ := by
      calc (1 : O) + ω ^ γ
          = 1 + ω ^ ((1 : O) + (γ - 1)) := by rw [hγ]
        _ = 1 + ω * x := by rw [opow_add, opow_one]
        _ = 1 + ω * (1 + (x - 1)) := by rw [hx]
        _ = 1 + (ω + ω * (x - 1)) := by rw [mul_add, mul_one]
        _ = (1 + ω) + ω * (x - 1) := by rw [add_assoc]
        _ = ω + ω * (x - 1) := by rw [h1ω]
        _ = ω * (1 + (x - 1)) := by rw [mul_add, mul_one]
        _ = ω * x := by rw [hx]
        _ = ω ^ ((1 : O) + (γ - 1)) := by rw [opow_add, opow_one]
        _ = ω ^ γ := by rw [hγ]
    rw [heq]
    exact le_self_add

theorem opow_add_one_mul_nat_lt (γ : O) (n : ℕ) : (ω ^ γ + 1) * (n : O) < ω ^ (γ + 1) := by
  have h1 : ω ^ γ + 1 ≤ ω ^ γ * (2 : O) := by
    rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    have hle1 : (1 : O) ≤ ω ^ γ := by
      simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le (a := γ))
    exact add_le_add_l (ω ^ γ) hle1
  have h2 : (ω ^ γ + 1) * (n : O) ≤ ω ^ γ * (2 : O) * (n : O) :=
    mul_le_mul_left h1 (n : O)
  have h3 : ω ^ γ * (2 : O) * (n : O) = ω ^ γ * ((2 * n : ℕ) : O) := by
    simp [mul_assoc]
  have h4 : ω ^ γ * ((2 * n : ℕ) : O) < ω ^ γ * ω :=
    mul_lt_mul_l (opow_pos γ omega0_pos) (Ordinal.natCast_lt_omega0 (2 * n))
  rw [opow_add_one]
  exact h2.trans_lt (h3 ▸ h4)

theorem add_mul_nat_lt_opow (a α b' b : O) (n : ℕ) (hb : b' < b) :
    a + ω ^ (α + b') * (n : O) < a + ω ^ (α + b) := by
  have h1 : ω ^ (α + b') * (n : O) < ω ^ (α + b') * ω :=
    mul_lt_mul_l (opow_pos _ omega0_pos) (Ordinal.natCast_lt_omega0 n)
  have h2 : ω ^ (α + b') * ω = ω ^ (α + b' + 1) := (opow_add_one ω (α + b')).symm
  have h3 : α + b' + 1 ≤ α + b := by
    rw [add_assoc]
    exact add_le_add_l α (Order.succ_le_of_lt hb)
  have h4 : ω ^ (α + b' + 1) ≤ ω ^ (α + b) :=
    (isNormal_opow one_lt_omega0).monotone h3
  exact add_lt_add_l a (h1.trans_le (h2.le.trans h4))

theorem omegaN_succ_le_baseN {r j : ℕ} (hj : j < r) : ΩN (j + 1) ≤ baseN r := by
  cases r with
  | zero => omega
  | succ r' =>
    change ΩN (j + 1) ≤ ΩN (r' + 1)
    exact omegaN_strictMono.monotone (by omega)

/-- Cardinal proxy inside `GenHull [baseN N] (fsN N _)`: `psiN N k 0` for `k < N` and `baseN N`
otherwise. Lies in `(baseN k, ΩN (k + 1))` for every `k < N` and is generated in every hull. -/
noncomputable def cardProxy (N k : ℕ) : O :=
  if k < N then psiN N k 0 else baseN N

theorem baseN_lt_cardProxy {N k : ℕ} (hk : k < N) : baseN k < cardProxy N k := by
  simp only [cardProxy, if_pos hk]
  exact (psiN_spec N k 0).1

theorem baseN_le_cardProxy {N k : ℕ} (hk : k ≤ N) : baseN k ≤ cardProxy N k := by
  by_cases hlt : k < N
  · exact (baseN_lt_cardProxy hlt).le
  · have heq : k = N := by omega
    subst heq
    simp [cardProxy]

theorem cardProxy_lt_omegaN_succ {N k : ℕ} (hk : k < N) : cardProxy N k < ΩN (k + 1) := by
  simp only [cardProxy, if_pos hk]
  exact (psiN_spec N k 0).2.1

theorem cardProxy_lt_omegaN_of_lt {N j k : ℕ} (hjk : j < k) (hjN : j < N) :
    cardProxy N j < ΩN k :=
  (cardProxy_lt_omegaN_succ hjN).trans_le (omegaN_strictMono.monotone (Nat.succ_le_of_lt hjk))

theorem cardProxy_mono {N j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    cardProxy N j ≤ cardProxy N k := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_refl _
  · have hjN : j < N := lt_of_lt_of_le hlt hk
    have h1 : cardProxy N j < ΩN (j + 1) := cardProxy_lt_omegaN_succ hjN
    have h2 : ΩN (j + 1) ≤ baseN k := omegaN_succ_le_baseN hlt
    exact (h1.trans_le h2).le.trans (baseN_le_cardProxy hk)

theorem GenHull.natCast {const : List O} {fs : List (O → O)} {b : O} (hb : 0 < b) :
    ∀ n : ℕ, GenHull const fs b (n : O)
  | 0 => by simpa using GenHull.old hb
  | n + 1 => by
    rw [Nat.cast_succ]
    refine GenHull.add (GenHull.natCast hb n) ?_
    simpa [opow_zero] using GenHull.exp (GenHull.old hb)

theorem GenHull.mul_nat {const : List O} {fs : List (O → O)} {b x : O} (hb : 0 < b)
    (hx : GenHull const fs b x) : ∀ n : ℕ, GenHull const fs b (x * (n : O))
  | 0 => by simpa using GenHull.old hb
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact GenHull.add (GenHull.mul_nat hb hx n) hx

/-- Intersection of all level-`m` unary hulls `GenHull [baseN N] (fsN N m) (M m)` for `m < r`. -/
def HullBelow (N r : ℕ) (M : ℕ → O) : Set O :=
  {u : O | ∀ m < r, GenHull [baseN N] (fsN N m) (M m) u}

theorem hullBelow_mono {N r : ℕ} {M₁ M₂ : ℕ → O} (hM : ∀ m < r, M₁ m ≤ M₂ m) :
    HullBelow N r M₁ ⊆ HullBelow N r M₂ :=
  fun _ hu m hm => (hu m hm).up (hM m hm)

theorem hullBelow_antitone {N r₁ r₂ : ℕ} {M : ℕ → O} (hr : r₁ ≤ r₂) :
    HullBelow N r₂ M ⊆ HullBelow N r₁ M :=
  fun _ hu m hm => hu m (hm.trans_le hr)

theorem hullBelow_zero (N : ℕ) (M : ℕ → O) (u : O) : u ∈ HullBelow N 0 M :=
  fun _ hm => False.elim (Nat.not_lt_zero _ hm)

theorem hullBelow_baseN_top (N r : ℕ) (M : ℕ → O) : baseN N ∈ HullBelow N r M :=
  fun _ _ => GenHull.c (List.mem_cons_self ..)

theorem hullBelow_zero_mem {N r : ℕ} {M : ℕ → O} (hM : ∀ m < r, 0 < M m) :
    (0 : O) ∈ HullBelow N r M :=
  fun m hm => GenHull.old (hM m hm)

theorem hullBelow_add {N r : ℕ} {M : ℕ → O} {x y : O}
    (hx : x ∈ HullBelow N r M) (hy : y ∈ HullBelow N r M) :
    x + y ∈ HullBelow N r M :=
  fun m hm => GenHull.add (hx m hm) (hy m hm)

theorem hullBelow_exp {N r : ℕ} {M : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r M) :
    ω ^ x ∈ HullBelow N r M :=
  fun m hm => GenHull.exp (hx m hm)

theorem hullBelow_one {N r : ℕ} {M : ℕ → O} (hM : ∀ m < r, 0 < M m) :
    (1 : O) ∈ HullBelow N r M := by
  simpa [opow_zero] using hullBelow_exp (hullBelow_zero_mem hM)

theorem hullBelow_mul_nat {N r : ℕ} {M : ℕ → O} (hM : ∀ m < r, 0 < M m) {x : O}
    (hx : x ∈ HullBelow N r M) (n : ℕ) : x * (n : O) ∈ HullBelow N r M :=
  fun m hm => GenHull.mul_nat (hM m hm) (hx m hm) n

theorem hullBelow_psiN {N r k : ℕ} {M : ℕ → O} {γ : O}
    (hrk : r ≤ k) (hkN : k < N) (hγ : γ ∈ HullBelow N r M) :
    psiN N k γ ∈ HullBelow N r M :=
  fun m hm => GenHull.app (psiN_mem_fsN (hm.trans_le hrk) hkN) (hγ m hm)

theorem hullBelow_succ_of_lt {N r : ℕ} {M : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r M) (hlt : x < M r) :
    x ∈ HullBelow N (r + 1) M := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
  · exact hx m hlt'
  · exact GenHull.old hlt

theorem hullBelow_congr {N r : ℕ} {M₁ M₂ : ℕ → O} (hM : ∀ m < r, M₁ m = M₂ m) :
    HullBelow N r M₁ = HullBelow N r M₂ := by
  ext u
  constructor
  · intro hu m hm; rw [← hM m hm]; exact hu m hm
  · intro hu m hm; rw [hM m hm]; exact hu m hm

/-- Admissibility of a floor sequence `M : ℕ → O` up to level `r`. -/
def ValidM (N r : ℕ) (M : ℕ → O) : Prop :=
  ∀ k < r, cardProxy N k < M k ∧ M k < ΩN (k + 1) ∧ M k ∈ HullBelow N k M ∧ 0 < M k

theorem validM_pos {N r : ℕ} {M : ℕ → O} (hV : ValidM N r M) : ∀ m < r, 0 < M m :=
  fun m hm => (hV m hm).2.2.2

theorem validM_baseN_lt {N r : ℕ} (hrN : r ≤ N) {M : ℕ → O} (hV : ValidM N r M) :
    ∀ k < r, baseN k < M k :=
  fun k hk => (baseN_lt_cardProxy (hk.trans_le hrN)).trans (hV k hk).1

theorem validM_mono_r {N r₁ r₂ : ℕ} {M : ℕ → O} (hr : r₁ ≤ r₂) (hM : ValidM N r₂ M) :
    ValidM N r₁ M :=
  fun k hk => hM k (hk.trans_le hr)

theorem validM_update_top {N r : ℕ} {M : ℕ → O} {c : O}
    (hM : ValidM N r M) (hc1 : cardProxy N r < c) (hc2 : c < ΩN (r + 1))
    (hcH : c ∈ HullBelow N r M) (hc0 : 0 < c) :
    ValidM N (r + 1) (Function.update M r c) := by
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · have hne : k ≠ r := Nat.ne_of_lt hlt
    rw [Function.update_of_ne hne]
    have hcongr : HullBelow N k (Function.update M r c) = HullBelow N k M :=
      hullBelow_congr fun m hm => Function.update_of_ne (Nat.ne_of_lt (hm.trans hlt)) c M
    rw [hcongr]
    exact hM k hlt
  · rw [Function.update_self]
    have hcongr : HullBelow N k (Function.update M k c) = HullBelow N k M :=
      hullBelow_congr fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) c M
    rw [hcongr]
    exact ⟨hc1, hc2, hcH, hc0⟩

theorem cardProxy_mem_hullBelow {N r k : ℕ} (hrN : r ≤ N) (hkN : k ≤ N)
    {M : ℕ → O} (hV : ValidM N r M) :
    cardProxy N k ∈ HullBelow N r M := by
  intro m hm
  by_cases hk : k < N
  · simp only [cardProxy, if_pos hk]
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · exact GenHull.app (psiN_mem_fsN hmk hk) (GenHull.old (validM_pos hV m hm))
    · have hlt := (hV m hm).1
      simp only [cardProxy, if_pos hk] at hlt
      exact GenHull.old hlt
    · have hlt : psiN N k 0 < M m :=
        ((psiN_spec N k 0).2.1.trans_le (omegaN_succ_le_baseN hkm)).trans
          (validM_baseN_lt hrN hV m hm)
      exact GenHull.old hlt
  · have heq : k = N := by omega
    subst heq
    simp only [cardProxy, lt_irrefl, ↓reduceIte]
    exact GenHull.c (List.mem_cons_self ..)

end UnaryHull

/-! ### Section 2: Scope-Indexed `InTree` Bounds, `weaken`, and `ReadyOk` -/

section TreeBounds

theorem sig_len (r : ℕ) : (sig r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sig, extend, ih]

theorem sig_get : ∀ (r : ℕ) (j : Fin (sig r).length), (sig r).get j = Tree (sig j.val)
  | 0, j => Fin.elim0 j
  | r + 1, j => by
    by_cases h : j.val < (sig r).length
    · have hj : j = oldSlot ⟨j.val, h⟩ := Fin.ext rfl
      rw [hj]
      change (extend (sig r)).get (oldSlot ⟨j.val, h⟩) = _
      rw [oldSlot_get]
      exact sig_get r ⟨j.val, h⟩
    · have hj : j = newSlot (sig r) := eq_newSlot_of_not_old j h
      rw [hj]
      change (extend (sig r)).get (newSlot (sig r)) = Tree (sig (newSlot (sig r)).val)
      rw [newSlot_get]
      have hlen : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
      rw [hlen]

/-- Structural step for `InTree` at a fixed scope depth `r`. -/
def InTreeAux (N r : ℕ)
    (sub : ∀ j < r, (ℕ → O) → O → Tree (sig j) → Prop)
    (M : ℕ → O) (a : O) : Tree (sig r) → Prop
  | .z => True
  | .s t => ∃ b ∈ HullBelow N r M, b < a ∧ InTreeAux N r sub M b t
  | .lim f => ∀ n, InTreeAux N r sub M a (f n)
  | .ask j f =>
      ∀ (M' : ℕ → O), (∀ m < r, M m ≤ M' m) → ValidM N r M' →
        ∀ (x : Tree (sig j.val)),
          (∃ b < M' j.val, b < ΩN (j.val + 1) ∧
            sub j.val (Nat.lt_of_lt_of_eq j.isLt (sig_len r)) M' b x) →
          InTreeAux N r sub M' a (f (cast (sig_get r j).symm x))

/-- Scope-indexed ordinal bound on `Tree (sig r)` with Kripke-monotone floor `M : ℕ → O`. -/
def InTree (N : ℕ) (r : ℕ) : (ℕ → O) → O → Tree (sig r) → Prop :=
  InTreeAux N r (fun j _ => InTree N j)
termination_by r

theorem inTree_z (N r : ℕ) (M : ℕ → O) (a : O) : InTree N r M a .z := by
  rw [InTree]; trivial

theorem inTree_s_iff {N r : ℕ} {M : ℕ → O} {a : O} {t : Tree (sig r)} :
    InTree N r M a (.s t) ↔ ∃ b ∈ HullBelow N r M, b < a ∧ InTree N r M b t := by
  rw [InTree]; rfl

theorem inTree_lim_iff {N r : ℕ} {M : ℕ → O} {a : O} {f : ℕ → Tree (sig r)} :
    InTree N r M a (.lim f) ↔ ∀ n, InTree N r M a (f n) := by
  rw [InTree]; rfl

theorem inTree_ask_iff {N r : ℕ} {M : ℕ → O} {a : O}
    {j : Fin (sig r).length} {f : (sig r).get j → Tree (sig r)} :
    InTree N r M a (.ask j f) ↔
      ∀ (M' : ℕ → O), (∀ m < r, M m ≤ M' m) → ValidM N r M' →
        ∀ (x : Tree (sig j.val)),
          (∃ b < M' j.val, b < ΩN (j.val + 1) ∧ InTree N j.val M' b x) →
          InTree N r M' a (f (cast (sig_get r j).symm x)) := by
  rw [InTree]; rfl

theorem InTree.mono_ord {N r : ℕ} {M : ℕ → O} {a₁ a₂ : O} {t : Tree (sig r)}
    (ha : a₁ ≤ a₂) (ht : InTree N r M a₁ t) : InTree N r M a₂ t := by
  induction t generalizing a₁ a₂ M with
  | z => exact inTree_z N r M a₂
  | s t ih =>
    rw [inTree_s_iff] at ht ⊢
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hbH, hba.trans_le ha, hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht ⊢
    exact fun n => ih n ha (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht ⊢
    intro M' hM' hV x hx
    exact ih _ ha (ht M' hM' hV x hx)

theorem InTree.mono_M {N r : ℕ} {M₁ M₂ : ℕ → O} {a : O} {t : Tree (sig r)}
    (hM : ∀ m < r, M₁ m ≤ M₂ m) (ht : InTree N r M₁ a t) : InTree N r M₂ a t := by
  induction t generalizing M₁ M₂ a with
  | z => exact inTree_z N r M₂ a
  | s t ih =>
    rw [inTree_s_iff] at ht ⊢
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hullBelow_mono hM hbH, hba, ih hM hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht ⊢
    exact fun n => ih n hM (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht ⊢
    intro M' hM' hV x hx
    exact ht M' (fun m hm => (hM m hm).trans (hM' m hm)) hV x hx

theorem InTree.congr_M {N r : ℕ} {M₁ M₂ : ℕ → O} {a : O} {t : Tree (sig r)}
    (hM : ∀ m < r, M₁ m = M₂ m) : InTree N r M₁ a t ↔ InTree N r M₂ a t :=
  ⟨InTree.mono_M fun m hm => (hM m hm).le, InTree.mono_M fun m hm => (hM m hm).ge⟩

theorem height_le_of_inTree {N : ℕ} {M : ℕ → O} {a : O} {t : Tree (sig 0)}
    (ht : InTree N 0 M a t) : DotConeCompactRank.height t ≤ a := by
  induction t generalizing a with
  | z => simp [DotConeCompactRank.height]
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b, _, hba, hbt⟩ := ht
    change DotConeCompactRank.height t + 1 ≤ a
    exact Order.succ_le_of_lt ((ih hbt).trans_lt hba)
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change (⨆ n, DotConeCompactRank.height (f (n + 1))) ≤ a
    exact Ordinal.iSup_le fun n => ih (n + 1) (ht (n + 1))
  | ask j _ => exact Fin.elim0 j

theorem InTree.cast_r {N r₁ r₂ : ℕ} {M : ℕ → O} {b : O} (h : r₁ = r₂)
    {x : Tree (sig r₁)} (hx : InTree N r₁ M b x) :
    InTree N r₂ M b (cast (by rw [h]) x) := by
  subst h; exact hx

theorem InTree.weaken {N r : ℕ} {M : ℕ → O} {a : O} {t : Tree (sig r)}
    (ha : a ≤ M r) (ht : InTree N r M a t) :
    InTree N (r + 1) M a (DotConeOwnerComposition.weaken t) := by
  induction t generalizing M a with
  | z => exact inTree_z N (r + 1) M a
  | s t ih =>
    rw [inTree_s_iff] at ht
    change InTree N (r + 1) M a (.s (DotConeOwnerComposition.weaken t))
    rw [inTree_s_iff]
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hullBelow_succ_of_lt hbH (hba.trans_le ha), hba, ih (hba.le.trans ha) hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N (r + 1) M a (.lim fun n => DotConeOwnerComposition.weaken (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n ha (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N (r + 1) M a (.ask (oldSlot j) fun y =>
      DotConeOwnerComposition.weaken (f (cast (oldSlot_get j) y)))
    rw [inTree_ask_iff]
    intro M' hM' hV x hx
    have hM'r : ∀ m < r, M m ≤ M' m := fun m hm => hM' m (Nat.lt_succ_of_lt hm)
    have ha' : a ≤ M' r := ha.trans (hM' r (Nat.lt_succ_self r))
    have hfx : InTree N r M' a (f (cast (sig_get r j).symm x)) :=
      ht M' hM'r (validM_mono_r (Nat.le_succ r) hV) x hx
    have hres := ih _ ha' hfx
    have hcast :
        cast (oldSlot_get j) (cast (sig_get (r + 1) (oldSlot j)).symm x) =
        cast (sig_get r j).symm x := cast_cast _ _ x
    exact hcast.symm ▸ hres

/-- Reply-lifting invariant for `Ready G` over `sig r`. -/
def ReadyOk (N r : ℕ) {G : Config (sig r)} (R : Ready G) : Prop :=
  ∀ (M : ℕ → O) (j : Fin (sig r).length) (x : Tree (sig j.val)) (b : O),
    (∀ k < r, baseN k < M k) → b < M j.val → b < ΩN (j.val + 1) →
    InTree N j.val M b x →
    InTree N r M b (R.liftReply j (cast (sig_get r j).symm x))

theorem readyOk_R0 (N : ℕ) : ReadyOk N 0 R0 :=
  fun _ j => Fin.elim0 j

theorem ReadyOk.push {N r : ℕ} {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    ReadyOk N (r + 1) (R.push o ho) := by
  intro M i x b hM hbM hbΩ hx
  by_cases hi : i.val < (sig r).length
  · have hir : i.val < r := Nat.lt_of_lt_of_eq hi (sig_len r)
    have hbMr : b ≤ M r :=
      ((hbΩ.trans_le (omegaN_succ_le_baseN hir)).trans (hM r (Nat.lt_succ_self r))).le
    have hsub := hR M ⟨i.val, hi⟩ x b (fun k hk => hM k (Nat.lt_succ_of_lt hk)) hbM hbΩ hx
    have hweak := hsub.weaken hbMr
    have hcast :
        cast (castSlotOld i hi) (cast (sig_get (r + 1) i).symm x) =
        cast (sig_get r ⟨i.val, hi⟩).symm x := cast_cast _ _ x
    change InTree N (r + 1) M b
      (if h : i.val < (sig r).length then
        DotConeOwnerComposition.weaken (R.liftReply ⟨i.val, h⟩
          (cast (castSlotOld i h) (cast (sig_get (r + 1) i).symm x)))
      else
        DotConeOwnerComposition.weaken (cast (castSlotNew i h) (cast (sig_get (r + 1) i).symm x)))
    rw [dif_pos hi, hcast]
    exact hweak
  · have heq : i = newSlot (sig r) := eq_newSlot_of_not_old i hi
    subst heq
    have hval : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
    have hbMr : b ≤ M r := by rw [← hval]; exact hbM.le
    change InTree N (r + 1) M b
      (if h : (newSlot (sig r)).val < (sig r).length then
        DotConeOwnerComposition.weaken (R.liftReply ⟨(newSlot (sig r)).val, h⟩
          (cast (castSlotOld (newSlot (sig r)) h) (cast (sig_get (r + 1) (newSlot (sig r))).symm x)))
      else
        DotConeOwnerComposition.weaken
          (cast (castSlotNew (newSlot (sig r)) h) (cast (sig_get (r + 1) (newSlot (sig r))).symm x)))
    rw [dif_neg hi]
    have hcast :
        cast (castSlotNew (newSlot (sig r)) hi) (cast (sig_get (r + 1) (newSlot (sig r))).symm x) =
        cast (by rw [hval]) x := cast_cast _ _ x
    rw [hcast]
    exact (hx.cast_r hval).weaken hbMr

end TreeBounds

/-! ### Section 3: Index-Shifting Unary `psiN` Closure of `Algs`, `seed`, `mu`, `zero`, `readScoped`, `singleton` -/

section OperatorBounds

/-- `u : U (sig r)` shifts the unary `psiN N r` index by `ω ^ γ`, Kripke-monotone in `M`. -/
def ReflectU (N r : ℕ) (M : ℕ → O) (γ : O) (u : U (sig r)) : Prop :=
  ∀ (M' : ℕ → O) (β : O),
    (∀ m < r + 1, M m ≤ M' m) →
    ValidM N (r + 1) M' →
    β ∈ HullBelow N (r + 1) M' →
    M' r < psiN N r β →
    ∀ (a : O) (v : Tree (sig r)),
      a < psiN N r β → a ∈ HullBelow N r M' → InTree N r M' a v →
      InTree N r M' (psiN N r (β + ω ^ γ)) (u v)

theorem ReflectU.mono_M {N r : ℕ} {M₁ M₂ : ℕ → O} {γ : O} {u : U (sig r)}
    (hM : ∀ m < r + 1, M₁ m ≤ M₂ m) (hu : ReflectU N r M₁ γ u) :
    ReflectU N r M₂ γ u :=
  fun M' β hM' => hu M' β (fun m hm => (hM m hm).trans (hM' m hm))

theorem ReflectU.mono_γ {N r : ℕ} {M : ℕ → O} {γ₁ γ₂ : O} {u : U (sig r)}
    (hγ : γ₁ ≤ γ₂) (hu : ReflectU N r M γ₁ u) :
    ReflectU N r M γ₂ u := by
  intro M' β hM' hV' hβH hMβ a v haβ haH hv
  exact (hu M' β hM' hV' hβH hMβ a v haβ haH hv).mono_ord
    (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone hγ)))

/-- `c : C (sig r)` shifts the exponent `γ` of `ReflectU` by `ω ^ δ`, Kripke-monotone in `M`. -/
def ReflectC (N r : ℕ) (M : ℕ → O) (δ : O) (c : C (sig r)) : Prop :=
  ∀ (M' : ℕ → O) (γ : O) (u : U (sig r)),
    (∀ m < r + 1, M m ≤ M' m) →
    ValidM N (r + 1) M' →
    γ ∈ HullBelow N (r + 1) M' →
    ReflectU N r M' γ u →
    ReflectU N r M' (γ + ω ^ δ) (c u)

theorem ReflectC.mono_M {N r : ℕ} {M₁ M₂ : ℕ → O} {δ : O} {c : C (sig r)}
    (hM : ∀ m < r + 1, M₁ m ≤ M₂ m) (hc : ReflectC N r M₁ δ c) :
    ReflectC N r M₂ δ c :=
  fun M' γ u hM' => hc M' γ u (fun m hm => (hM m hm).trans (hM' m hm))

theorem ReflectC.mono_δ {N r : ℕ} {M : ℕ → O} {δ₁ δ₂ : O} {c : C (sig r)}
    (hδ : δ₁ ≤ δ₂) (hc : ReflectC N r M δ₁ c) :
    ReflectC N r M δ₂ c :=
  fun M' γ u hM' hV' hγ hu =>
    (hc M' γ u hM' hV' hγ hu).mono_γ
      (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hδ))

/-- Bump `M` at index `r` to `max (M r) (a + 1)` below an epsilon ordinal `B < ΩN (r + 1)`. -/
private theorem validM_bump {N r : ℕ} {M : ℕ → O} {B a : O}
    (hV : ValidM N (r + 1) M) (hMB : M r < B) (hBΩ : B < ΩN (r + 1)) (hEB : E B)
    (haB : a < B) (haH : a ∈ HullBelow N r M) :
    let M2 := Function.update M r (max (M r) (a + 1))
    (∀ m < r + 1, M m ≤ M2 m) ∧
    ValidM N (r + 1) M2 ∧
    M2 r < B ∧
    a < M2 r := by
  have hVr := hV r (Nat.lt_succ_self r)
  have hc1 : cardProxy N r < max (M r) (a + 1) := hVr.1.trans_le (le_max_left ..)
  have hcB : max (M r) (a + 1) < B := max_lt hMB (add_one_lt_of_E hEB haB)
  have hc2 : max (M r) (a + 1) < ΩN (r + 1) := hcB.trans hBΩ
  have hc0 : 0 < max (M r) (a + 1) := hVr.2.2.2.trans_le (le_max_left ..)
  have hcH : max (M r) (a + 1) ∈ HullBelow N r M := by
    rcases le_total (M r) (a + 1) with hle | hle
    · rw [max_eq_right hle]
      exact hullBelow_add haH (hullBelow_one (validM_pos (validM_mono_r (Nat.le_succ r) hV)))
    · rw [max_eq_left hle]; exact hVr.2.2.1
  refine ⟨?_, validM_update_top (validM_mono_r (Nat.le_succ r) hV) hc1 hc2 hcH hc0, ?_, ?_⟩
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
    · rw [Function.update_self]; exact le_max_left ..
  · rw [Function.update_self]; exact hcB
  · rw [Function.update_self]; exact (lt_add_one a).trans_le (le_max_right ..)

/-- Lift an updated lower floor `M''` (agreeing with `ValidM N r`) by preserving `M' r` at index `r`. -/
private theorem validM_keep_top {N r : ℕ} {M' M'' : ℕ → O}
    (hM' : ∀ m < r, M' m ≤ M'' m)
    (hV' : ValidM N (r + 1) M')
    (hV'' : ValidM N r M'') :
    let M2 := Function.update M'' r (M' r)
    (∀ m < r, M2 m = M'' m) ∧
    (∀ m < r + 1, M' m ≤ M2 m) ∧
    ValidM N (r + 1) M2 ∧
    M2 r = M' r := by
  have hVr := hV' r (Nat.lt_succ_self r)
  have hcH : M' r ∈ HullBelow N r M'' := hullBelow_mono hM' hVr.2.2.1
  refine ⟨?_, ?_, validM_update_top hV'' hVr.1 hVr.2.1 hcH hVr.2.2.2,
    Function.update_self r (M' r) M''⟩
  · intro m hm; exact Function.update_of_ne (Nat.ne_of_lt hm) (M' r) M''
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact hM' m hlt
    · rw [Function.update_self]

/-- Iterating a `ReflectU` operator `u` `k` times stays below `psiN N r (β + ω ^ (γ + 1))`. -/
private theorem reflectU_iter {N r : ℕ} (hrN : r < N) {M : ℕ → O} {γ : O} {u : U (sig r)}
    (hγH : γ ∈ HullBelow N (r + 1) M)
    (hu : ReflectU N r M γ u) :
    ReflectU N r M (γ + 1) (fun v => .lim (dy u v)) := by
  intro M' β hM' hV' hβH hMβ a v haβ haH hv
  rw [inTree_lim_iff]
  intro n
  have hpos := validM_pos hV'
  have hγM' : γ ∈ HullBelow N (r + 1) M' := hullBelow_mono hM' hγH
  have hstepH : ω ^ γ + 1 ∈ HullBelow N (r + 1) M' :=
    hullBelow_add (hullBelow_exp hγM') (hullBelow_one hpos)
  have hiter : ∀ k : ℕ,
      InTree N r M' (psiN N r (β + (ω ^ γ + 1) * (k : O))) (u^[k] v) := by
    intro k
    induction k with
    | zero =>
      simpa using hv.mono_ord haβ.le
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set βk := β + (ω ^ γ + 1) * (k : O)
      set βk' := βk + 1
      have hβkH : βk ∈ HullBelow N (r + 1) M' :=
        hullBelow_add hβH (hullBelow_mul_nat hpos hstepH k)
      have hβk'H : βk' ∈ HullBelow N (r + 1) M' :=
        hullBelow_add hβkH (hullBelow_one hpos)
      have hMβk' : M' r < psiN N r βk' :=
        hMβ.trans_le (psiN_mono N r (le_self_add.trans le_self_add))
      have hβk_hull : GenHull [baseN N] (fsN N r) (psiN N r βk') βk :=
        (hβkH r (Nat.lt_succ_self r)).up hMβk'.le
      have hak_lt : psiN N r βk < psiN N r βk' :=
        psiN_lt_of_hull (lt_add_one βk) hβk_hull
      have hak_H : psiN N r βk ∈ HullBelow N r M' :=
        hullBelow_psiN (le_refl r) hrN (hullBelow_antitone (Nat.le_succ r) hβkH)
      have hres := hu M' βk' hM' hV' hβk'H hMβk' (psiN N r βk) (u^[k] v) hak_lt hak_H ih
      have hle : βk' + ω ^ γ ≤ β + (ω ^ γ + 1) * ((k + 1 : ℕ) : O) := by
        rw [Nat.cast_succ, mul_add_one, ← add_assoc]
        dsimp only [βk', βk]
        rw [add_assoc (β + (ω ^ γ + 1) * (k : O)) 1 (ω ^ γ)]
        exact add_le_add_l _ (one_add_opow_le_opow_add_one γ)
      exact hres.mono_ord (psiN_mono N r hle)
  have hlt : β + (ω ^ γ + 1) * ((2 ^ n : ℕ) : O) ≤ β + ω ^ (γ + 1) :=
    add_le_add_l β (opow_add_one_mul_nat_lt γ (2 ^ n)).le
  exact (hiter (2 ^ n)).mono_ord (psiN_mono N r hlt)

/-- Iterating a `ReflectC` operator `c` `k` times shifts reflection by `ω ^ (δ + 1)`. -/
private theorem reflectC_iter {N r : ℕ} {M : ℕ → O} {δ : O} {c : C (sig r)}
    (hδH : δ ∈ HullBelow N (r + 1) M)
    (hc : ReflectC N r M δ c) :
    ReflectC N r M (δ + 1) (fun u v => .lim fun n => dy c u n v) := by
  intro M' γ u hM' hV' hγH hu
  have hpos := validM_pos hV'
  have hδM' : δ ∈ HullBelow N (r + 1) M' := hullBelow_mono hM' hδH
  have hstep : ∀ k : ℕ, ReflectU N r M' (γ + ω ^ δ * (k : O)) (c^[k] u) := by
    intro k
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      have hkH : γ + ω ^ δ * (k : O) ∈ HullBelow N (r + 1) M' :=
        hullBelow_add hγH (hullBelow_mul_nat hpos (hullBelow_exp hδM') k)
      exact hc M' (γ + ω ^ δ * (k : O)) (c^[k] u) hM' hV' hkH ih
  intro M'' β hM'' hV'' hβH hMβ a v haβ haH hv
  rw [inTree_lim_iff]
  intro n
  have hlt : γ + ω ^ δ * ((2 ^ n : ℕ) : O) < γ + ω ^ (δ + 1) := by
    have h1 : ω ^ δ * ((2 ^ n : ℕ) : O) < ω ^ δ * ω :=
      mul_lt_mul_l (opow_pos _ omega0_pos) (Ordinal.natCast_lt_omega0 (2 ^ n))
    rw [opow_add_one]
    exact add_lt_add_l γ h1
  exact (hstep (2 ^ n) M'' β hM'' hV'' hβH hMβ a v haβ haH hv).mono_ord
    (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone hlt.le)))

/-- Safety invariant for the items component `A.i` (valid for all `r ≤ N`). -/
def SafeI (N r : ℕ) (α : O) (A : Algs (sig r)) : Prop :=
  ∀ (M : ℕ → O) (a b : O) (d t : Tree (sig r)),
    ValidM N r M → a ∈ HullBelow N r M →
    InTree N r M a d → InTree N r M b t →
    InTree N r M (a + ω ^ (α + b)) (A.i d t)

theorem SafeI.mono_α {N r : ℕ} {α₁ α₂ : O} {A : Algs (sig r)}
    (hα : α₁ ≤ α₂) (hA : SafeI N r α₁ A) : SafeI N r α₂ A :=
  fun M a b d t hV haH hd ht =>
    (hA M a b d t hV haH hd ht).mono_ord
      (add_le_add_l a ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hα b)))

theorem safeI_nodeAlgs (N r : ℕ) : SafeI N r 0 (nodeAlgs (sig r)) := by
  intro M a b d t hV haH hd ht
  induction t generalizing M a b d with
  | z =>
    change InTree N r M (a + ω ^ (0 + b)) (.s d)
    rw [inTree_s_iff]
    refine ⟨a, haH, ?_, hd⟩
    simpa using add_lt_add_l a (opow_pos (0 + b) omega0_pos)
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
    change InTree N r M (a + ω ^ (0 + b)) (.lim (dy (fun u => nodeI u t) d))
    rw [inTree_lim_iff]
    intro n
    have hpos := validM_pos hV
    have hiter : ∀ k : ℕ,
        InTree N r M (a + ω ^ (0 + b') * (k : O)) ((fun u => nodeI u t)^[k] d) := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : a + ω ^ (0 + b') * (k : O) ∈ HullBelow N r M :=
          hullBelow_add haH (hullBelow_mul_nat hpos (hullBelow_exp (hullBelow_add (hullBelow_zero_mem hpos) hb'H)) k)
        exact ih M (a + ω ^ (0 + b') * (k : O)) b' _ hV hkH ihk hbt
    exact (hiter (2 ^ n)).mono_ord (add_mul_nat_lt_opow a 0 b' b (2 ^ n) hb'b).le
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N r M (a + ω ^ (0 + b)) (.lim fun n => nodeI d (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n M a b d hV haH hd (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N r M (a + ω ^ (0 + b)) (.ask j fun x => nodeI d (f x))
    rw [inTree_ask_iff]
    intro M' hM' hV' x hx
    exact ih _ M' a b d hV' (hullBelow_mono hM' haH) (hd.mono_M hM') (ht M' hM' hV' x hx)

theorem safeI_reqAlgs {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) {α : O} {A : Algs (sig r)}
    (hα : α < ΩN (j.val + 1)) (hA : SafeI N r α A) :
    SafeI N r (cardProxy N (j.val + 1)) (reqAlgs j (R.liftReply j) A) := by
  have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
  have hjN : j.val + 1 ≤ N := by omega
  intro M a b d t hV haH hd ht
  induction t generalizing M a b d with
  | z =>
    change InTree N r M (a + ω ^ (cardProxy N (j.val + 1) + b))
      (.ask j fun x => A.i d (R.liftReply j x))
    rw [inTree_ask_iff]
    intro M' hM' hV' x hx
    obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
    have hlift : InTree N r M' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
      hR M' j x bx (validM_baseN_lt hrN hV') hbxM hbxΩ hbxT
    have hres := hA M' a bx d _ hV' (hullBelow_mono hM' haH) (hd.mono_M hM') hlift
    have hlt : α + bx < ΩN (j.val + 1) := omegaN_succ_add hα hbxΩ
    have hle_cp : ΩN (j.val + 1) ≤ cardProxy N (j.val + 1) :=
      baseN_le_cardProxy hjN
    have hpow : ω ^ (α + bx) ≤ ω ^ (cardProxy N (j.val + 1) + b) :=
      (isNormal_opow one_lt_omega0).monotone ((hlt.le.trans hle_cp).trans le_self_add)
    exact hres.mono_ord (add_le_add_l a hpow)
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
    change InTree N r M (a + ω ^ (cardProxy N (j.val + 1) + b))
      (.lim (dy (fun u => foldReqI j (fun x d => A.i d (R.liftReply j x)) u t) d))
    rw [inTree_lim_iff]
    intro n
    have hpos := validM_pos hV
    have hcpH : cardProxy N (j.val + 1) ∈ HullBelow N r M :=
      cardProxy_mem_hullBelow hrN hjN hV
    have hiter : ∀ k : ℕ,
        InTree N r M (a + ω ^ (cardProxy N (j.val + 1) + b') * (k : O))
          ((fun u => foldReqI j (fun x d => A.i d (R.liftReply j x)) u t)^[k] d) := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : a + ω ^ (cardProxy N (j.val + 1) + b') * (k : O) ∈ HullBelow N r M :=
          hullBelow_add haH (hullBelow_mul_nat hpos (hullBelow_exp (hullBelow_add hcpH hb'H)) k)
        exact ih M (a + ω ^ (cardProxy N (j.val + 1) + b') * (k : O)) b' _ hV hkH ihk hbt
    exact (hiter (2 ^ n)).mono_ord (add_mul_nat_lt_opow a (cardProxy N (j.val + 1)) b' b (2 ^ n) hb'b).le
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N r M (a + ω ^ (cardProxy N (j.val + 1) + b))
      (.lim fun n => foldReqI j (fun x d => A.i d (R.liftReply j x)) d (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n M a b d hV haH hd (ht n)
  | ask j' f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N r M (a + ω ^ (cardProxy N (j.val + 1) + b))
      (.ask j' fun x => foldReqI j (fun x d => A.i d (R.liftReply j x)) d (f x))
    rw [inTree_ask_iff]
    intro M' hM' hV' x hx
    exact ih _ M' a b d hV' (hullBelow_mono hM' haH) (hd.mono_M hM') (ht M' hM' hV' x hx)

theorem safeI_alg {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) :
    SafeI N r (cardProxy N (j.val + 1)) (R.alg j) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    subst hn
    rw [Ready.alg]
    split
    · exact safeI_reqAlgs hrN hR j (omegaN_pos _) (safeI_nodeAlgs N r)
    · next j' hj' =>
      have hlt : j' < j.val := R.wellTyped j j' hj'
      have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
      have hj'N : j' + 1 < N := by omega
      have hsub := ih j' hlt ⟨j', hlt.trans j.isLt⟩ rfl
      exact safeI_reqAlgs hrN hR j (cardProxy_lt_omegaN_of_lt (Nat.succ_lt_succ hlt) hj'N) hsub

theorem safeI_boundedAlgs {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    SafeI N r (cardProxy N r) (boundedAlgs R o ho) := by
  unfold boundedAlgs
  cases o with
  | none => exact (safeI_nodeAlgs N r).mono_α zero_le
  | some j =>
    have hj : j < (sig r).length := ho j rfl
    have hjr : j < r := Nat.lt_of_lt_of_eq hj (sig_len r)
    exact (safeI_alg hrN hR ⟨j, hj⟩).mono_α (cardProxy_mono hjr hrN)

/-- Safety invariant for the forest/body components `A.f` and `A.b` (for `r < N`). -/
structure SafeFB (N r : ℕ) (α : O) (A : Algs (sig r)) : Prop where
  f_ok : ∀ (M : ℕ → O) (γ b : O) (u : U (sig r)) (t : Tree (sig r)),
    ValidM N (r + 1) M → γ ∈ HullBelow N (r + 1) M → b ≤ M r →
    ReflectU N r M γ u → InTree N r M b t →
    ReflectU N r M (γ + ω ^ (α + b)) (A.f u t)
  b_ok : ∀ (M : ℕ → O) (δ b : O) (c : C (sig r)) (t : Tree (sig r)),
    ValidM N (r + 1) M → δ ∈ HullBelow N (r + 1) M → b ≤ M r →
    ReflectC N r M δ c → InTree N r M b t →
    ReflectC N r M (δ + ω ^ (α + b)) (A.b c t)

theorem SafeFB.mono_α {N r : ℕ} {α₁ α₂ : O} {A : Algs (sig r)}
    (hα : α₁ ≤ α₂) (hA : SafeFB N r α₁ A) : SafeFB N r α₂ A where
  f_ok M γ b u t hV hγH hbM hu ht :=
    (hA.f_ok M γ b u t hV hγH hbM hu ht).mono_γ
      (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hα b)))
  b_ok M δ b c t hV hδH hbM hc ht :=
    (hA.b_ok M δ b c t hV hδH hbM hc ht).mono_δ
      (add_le_add_l δ ((isNormal_opow one_lt_omega0).monotone (add_le_add_left hα b)))

theorem safeFB_nodeAlgs {N r : ℕ} (hrN : r < N) : SafeFB N r 0 (nodeAlgs (sig r)) where
  f_ok := by
    intro M γ b u t hV hγH hbM hu ht
    induction t generalizing M γ b u with
    | z =>
      have h1 : γ + 1 ≤ γ + ω ^ (0 + b) :=
        add_le_add_l γ (by simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le : (0 : O) ≤ 0 + b))
      exact (reflectU_iter hrN hγH hu).mono_γ h1
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hpos := validM_pos hV
      have hiter : ∀ k : ℕ,
          ReflectU N r M (γ + ω ^ (0 + b') * (k : O)) ((fun e => nodeF e t)^[k] u) := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : γ + ω ^ (0 + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hγH (hullBelow_mul_nat hpos (hullBelow_exp (hullBelow_add (hullBelow_zero_mem hpos) hb'H1)) k)
          exact ih M (γ + ω ^ (0 + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (0 + b))))
        (.lim fun n => dy (fun e => nodeF e t) u n v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow γ 0 b' b (2 ^ n) hb'b
      exact (hiter (2 ^ n) M' β hM' hV' hβH hMβ a v haβ haH hv).mono_ord
        (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone hlt.le)))
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (0 + b)))) (.lim fun n => nodeF u (f n) v)
      rw [inTree_lim_iff]
      exact fun n => ih n M γ b u hV hγH hbM hu (ht n) M' β hM' hV' hβH hMβ a v haβ haH hv
    | ask j f ih =>
      rw [inTree_ask_iff] at ht
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (0 + b)))) (.ask j fun x => nodeF u (f x) v)
      rw [inTree_ask_iff]
      intro M'' hM'' hV'' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM'' hV' hV''
      let M2 := Function.update M'' r (M' r)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hle2 m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j).symm x)) :=
        (InTree.congr_M hcongr).mpr
          (ht M'' (fun m hm => (hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m hm)) hV'' x hx)
      have hres := ih _ M2 γ b u hV2 (hullBelow_mono hM2 hγH)
        (hbM.trans (hM2 r (Nat.lt_succ_self r))) (hu.mono_M hM2) hfx
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM'' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM''))
      exact (InTree.congr_M hcongr).mp hres
  b_ok := by
    intro M δ b c t hV hδH hbM hc ht
    induction t generalizing M δ b c with
    | z =>
      have h1 : δ + 1 ≤ δ + ω ^ (0 + b) :=
        add_le_add_l δ (by simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le : (0 : O) ≤ 0 + b))
      exact (reflectC_iter hδH hc).mono_δ h1
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hpos := validM_pos hV
      have hiter : ∀ k : ℕ,
          ReflectC N r M (δ + ω ^ (0 + b') * (k : O)) ((fun e => nodeB e t)^[k] c) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : δ + ω ^ (0 + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hδH (hullBelow_mul_nat hpos (hullBelow_exp (hullBelow_add (hullBelow_zero_mem hpos) hb'H1)) k)
          exact ih M (δ + ω ^ (0 + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (0 + b)))))
        (.lim fun n => dy (fun e => nodeB e t) c n u v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow δ 0 b' b (2 ^ n) hb'b
      exact (hiter (2 ^ n) M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv).mono_ord
        (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone
          (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le)))))
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (0 + b)))))
        (.lim fun n => nodeB c (f n) u v)
      rw [inTree_lim_iff]
      exact fun n => ih n M δ b c hV hδH hbM hc (ht n) M' γ u hM' hV' hγH hu
        M'' β hM'' hV'' hβH hMβ a v haβ haH hv
    | ask j f ih =>
      rw [inTree_ask_iff] at ht
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (0 + b)))))
        (.ask j fun x => nodeB c (f x) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j).symm x)) :=
        (InTree.congr_M hcongr).mpr
          (ht M''' (fun m hm => ((hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m (Nat.lt_succ_of_lt hm))).trans (hM''' m hm)) hV''' x hx)
      have hres := ih _ M2 δ b c hV2 (hullBelow_mono hM2 hδH)
        (hbM.trans (hM2 r (Nat.lt_succ_self r))) (hc.mono_M hM2) hfx
        M2 γ u (fun _ _ => le_refl _) hV2 (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact (InTree.congr_M hcongr).mp hres

theorem safeFB_reqAlgs {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) {α : O} {A : Algs (sig r)}
    (hα : α < ΩN (j.val + 1)) (hA : SafeFB N r α A) :
    SafeFB N r (cardProxy N (j.val + 1)) (reqAlgs j (R.liftReply j) A) := by
  have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
  have hjN : j.val + 1 ≤ N := by omega
  have hr1N : r + 1 ≤ N := hrN
  refine ⟨?_, ?_⟩
  · -- f_ok
    intro M γ b u t hV hγH hbM hu ht
    induction t generalizing M γ b u with
    | z =>
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (cardProxy N (j.val + 1) + b))))
        (.ask j fun x => A.f u (R.liftReply j x) v)
      rw [inTree_ask_iff]
      intro M'' hM'' hV'' x hx
      obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM'' hV' hV''
      let M2 := Function.update M'' r (M' r)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hle2 m hm)
      have hlift : InTree N r M'' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
        hR M'' j x bx (validM_baseN_lt (Nat.le_of_lt hrN) hV'') hbxM hbxΩ hbxT
      have hbxM2 : bx ≤ M2 r := by
        change bx ≤ Function.update M'' r (M' r) r
        rw [htop2]
        exact ((hbxΩ.trans_le (omegaN_succ_le_baseN hjr)).trans
          (validM_baseN_lt hr1N hV' r (Nat.lt_succ_self r))).le
      have hf := hA.f_ok M2 γ bx u _ hV2
        (hullBelow_mono hM2 hγH) hbxM2 (hu.mono_M hM2) ((InTree.congr_M hcongr).mpr hlift)
      have hle_cp : ΩN (j.val + 1) ≤ cardProxy N (j.val + 1) := baseN_le_cardProxy hjN
      have hpow : ω ^ (α + bx) ≤ ω ^ (cardProxy N (j.val + 1) + b) :=
        (isNormal_opow one_lt_omega0).monotone
          (((omegaN_succ_add hα hbxΩ).le.trans hle_cp).trans le_self_add)
      have hres := (hf M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM'' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM''))).mono_ord
        (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone (add_le_add_l γ hpow))))
      exact (InTree.congr_M hcongr).mp hres
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hpos := validM_pos hV
      have hcpH : cardProxy N (j.val + 1) ∈ HullBelow N (r + 1) M :=
        cardProxy_mem_hullBelow hr1N hjN hV
      have hiter : ∀ k : ℕ,
          ReflectU N r M (γ + ω ^ (cardProxy N (j.val + 1) + b') * (k : O))
            ((fun e => foldReqF j (fun x u => A.f u (R.liftReply j x)) e t)^[k] u) := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : γ + ω ^ (cardProxy N (j.val + 1) + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hγH (hullBelow_mul_nat hpos (hullBelow_exp (hullBelow_add hcpH hb'H1)) k)
          exact ih M (γ + ω ^ (cardProxy N (j.val + 1) + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (cardProxy N (j.val + 1) + b))))
        (.lim fun n => dy (fun e => foldReqF j (fun x u => A.f u (R.liftReply j x)) e t) u n v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow γ (cardProxy N (j.val + 1)) b' b (2 ^ n) hb'b
      exact (hiter (2 ^ n) M' β hM' hV' hβH hMβ a v haβ haH hv).mono_ord
        (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone hlt.le)))
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (cardProxy N (j.val + 1) + b))))
        (.lim fun n => foldReqF j (fun x u => A.f u (R.liftReply j x)) u (f n) v)
      rw [inTree_lim_iff]
      exact fun n => ih n M γ b u hV hγH hbM hu (ht n) M' β hM' hV' hβH hMβ a v haβ haH hv
    | ask j' f ih =>
      rw [inTree_ask_iff] at ht
      intro M' β hM' hV' hβH hMβ a v haβ haH hv
      change InTree N r M' (psiN N r (β + ω ^ (γ + ω ^ (cardProxy N (j.val + 1) + b))))
        (.ask j' fun x => foldReqF j (fun x u => A.f u (R.liftReply j x)) u (f x) v)
      rw [inTree_ask_iff]
      intro M'' hM'' hV'' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM'' hV' hV''
      let M2 := Function.update M'' r (M' r)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hle2 m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j').symm x)) :=
        (InTree.congr_M hcongr).mpr
          (ht M'' (fun m hm => (hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m hm)) hV'' x hx)
      have hres := ih _ M2 γ b u hV2 (hullBelow_mono hM2 hγH)
        (hbM.trans (hM2 r (Nat.lt_succ_self r))) (hu.mono_M hM2) hfx
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM'' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM''))
      exact (InTree.congr_M hcongr).mp hres
  · -- b_ok
    intro M δ b c t hV hδH hbM hc ht
    induction t generalizing M δ b c with
    | z =>
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (cardProxy N (j.val + 1) + b)))))
        (.ask j fun x => A.b c (R.liftReply j x) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      have hlift : InTree N r M''' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
        hR M''' j x bx (validM_baseN_lt (Nat.le_of_lt hrN) hV''') hbxM hbxΩ hbxT
      have hbxM2 : bx ≤ M2 r := by
        change bx ≤ Function.update M''' r (M'' r) r
        rw [htop2]
        exact ((hbxΩ.trans_le (omegaN_succ_le_baseN hjr)).trans
          (validM_baseN_lt hr1N hV'' r (Nat.lt_succ_self r))).le
      have hb := hA.b_ok M2 δ bx c _ hV2
        (hullBelow_mono hM2 hδH) hbxM2 (hc.mono_M hM2) ((InTree.congr_M hcongr).mpr hlift)
      have hle_cp : ΩN (j.val + 1) ≤ cardProxy N (j.val + 1) := baseN_le_cardProxy hjN
      have hpow : ω ^ (α + bx) ≤ ω ^ (cardProxy N (j.val + 1) + b) :=
        (isNormal_opow one_lt_omega0).monotone
          (((omegaN_succ_add hα hbxΩ).le.trans hle_cp).trans le_self_add)
      have hres := (hb M2 γ u (fun _ _ => le_refl _) hV2
        (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))).mono_ord
        (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone
          (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_l δ hpow))))))
      exact (InTree.congr_M hcongr).mp hres
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ M r := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) M := hullBelow_succ_of_lt hb'H (hb'b.trans_le hbM)
      have hpos := validM_pos hV
      have hcpH : cardProxy N (j.val + 1) ∈ HullBelow N (r + 1) M :=
        cardProxy_mem_hullBelow hr1N hjN hV
      have hiter : ∀ k : ℕ,
          ReflectC N r M (δ + ω ^ (cardProxy N (j.val + 1) + b') * (k : O))
            ((fun e => foldReqB j (fun x c => A.b c (R.liftReply j x)) e t)^[k] c) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : δ + ω ^ (cardProxy N (j.val + 1) + b') * (k : O) ∈ HullBelow N (r + 1) M :=
            hullBelow_add hδH (hullBelow_mul_nat hpos (hullBelow_exp (hullBelow_add hcpH hb'H1)) k)
          exact ih M (δ + ω ^ (cardProxy N (j.val + 1) + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (cardProxy N (j.val + 1) + b)))))
        (.lim fun n => dy (fun e => foldReqB j (fun x c => A.b c (R.liftReply j x)) e t) c n u v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow δ (cardProxy N (j.val + 1)) b' b (2 ^ n) hb'b
      exact (hiter (2 ^ n) M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv).mono_ord
        (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone
          (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le)))))
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (cardProxy N (j.val + 1) + b)))))
        (.lim fun n => foldReqB j (fun x c => A.b c (R.liftReply j x)) c (f n) u v)
      rw [inTree_lim_iff]
      exact fun n => ih n M δ b c hV hδH hbM hc (ht n) M' γ u hM' hV' hγH hu
        M'' β hM'' hV'' hβH hMβ a v haβ haH hv
    | ask j' f ih =>
      rw [inTree_ask_iff] at ht
      intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (cardProxy N (j.val + 1) + b)))))
        (.ask j' fun x => foldReqB j (fun x c => A.b c (R.liftReply j x)) c (f x) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      have hfx : InTree N r M2 b (f (cast (sig_get r j').symm x)) :=
        (InTree.congr_M hcongr).mpr
          (ht M''' (fun m hm => ((hM' m (Nat.lt_succ_of_lt hm)).trans (hM'' m (Nat.lt_succ_of_lt hm))).trans (hM''' m hm)) hV''' x hx)
      have hres := ih _ M2 δ b c hV2 (hullBelow_mono hM2 hδH)
        (hbM.trans (hM2 r (Nat.lt_succ_self r))) (hc.mono_M hM2) hfx
        M2 γ u (fun _ _ => le_refl _) hV2 (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact (InTree.congr_M hcongr).mp hres

theorem safeFB_alg {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) :
    SafeFB N r (cardProxy N (j.val + 1)) (R.alg j) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    subst hn
    rw [Ready.alg]
    split
    · exact safeFB_reqAlgs hrN hR j (omegaN_pos _) (safeFB_nodeAlgs hrN)
    · next j' hj' =>
      have hlt : j' < j.val := R.wellTyped j j' hj'
      have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
      have hj'N : j' + 1 < N := by omega
      have hsub := ih j' hlt ⟨j', hlt.trans j.isLt⟩ rfl
      exact safeFB_reqAlgs hrN hR j (cardProxy_lt_omegaN_of_lt (Nat.succ_lt_succ hlt) hj'N) hsub

theorem safeFB_boundedAlgs {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    SafeFB N r (cardProxy N r) (boundedAlgs R o ho) := by
  unfold boundedAlgs
  cases o with
  | none => exact (safeFB_nodeAlgs hrN).mono_α zero_le
  | some j =>
    have hj : j < (sig r).length := ho j rfl
    have hjr : j < r := Nat.lt_of_lt_of_eq hj (sig_len r)
    exact (safeFB_alg hrN hR ⟨j, hj⟩).mono_α (cardProxy_mono hjr (Nat.le_of_lt hrN))

theorem reflectU_seed {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (M : ℕ → O) :
    ReflectU N r M 0 (seed R o ho) := by
  intro M' β _ hV' _ hMβ a v haβ haH hv
  have hres := safeI_boundedAlgs (Nat.le_of_lt hrN) hR o ho M' a a v v
    (validM_mono_r (Nat.le_succ r) hV') haH hv hv
  have hE : E (psiN N r β) := psiN_E N r β
  have hcp : cardProxy N r < psiN N r β := (hV' r (Nat.lt_succ_self r)).1.trans hMβ
  have hsum : cardProxy N r + a < psiN N r β := E_isPrincipal_add hE hcp haβ
  have hpow : ω ^ (cardProxy N r + a) < psiN N r β := opow_lt_of_E hE hsum
  have hlt : a + ω ^ (cardProxy N r + a) < psiN N r β := E_isPrincipal_add hE haβ hpow
  exact hres.mono_ord (hlt.le.trans (psiN_mono N r le_self_add))

theorem reflectC_mu {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (M : ℕ → O) :
    ReflectC N r M (baseN N) (mu R o ho) := by
  intro M' γ u _ _ hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
  have hBΩ : psiN N r β < ΩN (r + 1) := (psiN_spec N r β).2.1
  obtain ⟨hle2, hV2, hM2B, haM2⟩ :=
    validM_bump hV'' hMβ hBΩ (psiN_E N r β) haβ haH
  let M2 := Function.update M'' r (max (M'' r) (a + 1))
  have hcongr : ∀ m < r, M2 m = M'' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hM2' : ∀ m < r + 1, M' m ≤ M2 m :=
    fun m hm => (hM'' m hm).trans (hle2 m hm)
  have hf := (safeFB_boundedAlgs hrN hR o ho).f_ok M2 γ a u v hV2
    (hullBelow_mono hM2' hγH) haM2.le (hu.mono_M hM2')
    ((InTree.congr_M hcongr).mpr hv)
  have hpow : ω ^ (cardProxy N r + a) < ΩN (r + 1) :=
    omegaN_succ_pow (omegaN_succ_add (cardProxy_lt_omegaN_succ hrN) (haβ.trans hBΩ))
  have hpow' : ω ^ (cardProxy N r + a) ≤ ω ^ (baseN N) := by
    have h1 : ΩN (r + 1) ≤ baseN N := baseN_mono hrN
    exact (hpow.le.trans h1).trans (right_le_opow _ one_lt_omega0)
  have hres := (hf M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
    hM2B a v haβ (by rw [hullBelow_congr hcongr]; exact haH)
    ((InTree.congr_M hcongr).mpr hv)).mono_ord
    (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone (add_le_add_l γ hpow'))))
  exact (InTree.congr_M hcongr).mp hres

theorem reflectC_zero {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {M : ℕ → O} {δ : O} {c : C (sig r)}
    (hδH : δ ∈ HullBelow N (r + 1) M)
    (hc : ReflectC N r M δ c) :
    ReflectC N r M (δ + baseN N) (zero R o ho c) := by
  intro M' γ u hM' _ hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
  have hBΩ : psiN N r β < ΩN (r + 1) := (psiN_spec N r β).2.1
  obtain ⟨hle2, hV2, hM2B, haM2⟩ :=
    validM_bump hV'' hMβ hBΩ (psiN_E N r β) haβ haH
  let M2 := Function.update M'' r (max (M'' r) (a + 1))
  have hcongr : ∀ m < r, M2 m = M'' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hM2' : ∀ m < r + 1, M' m ≤ M2 m :=
    fun m hm => (hM'' m hm).trans (hle2 m hm)
  have hM2 : ∀ m < r + 1, M m ≤ M2 m :=
    fun m hm => (hM' m hm).trans (hM2' m hm)
  have hb := (safeFB_boundedAlgs hrN hR o ho).b_ok M2 δ a c v hV2
    (hullBelow_mono hM2 hδH) haM2.le (hc.mono_M hM2)
    ((InTree.congr_M hcongr).mpr hv)
  have hpow : ω ^ (cardProxy N r + a) ≤ baseN N :=
    (omegaN_succ_pow (omegaN_succ_add (cardProxy_lt_omegaN_succ hrN) (haβ.trans hBΩ))).le.trans
      (baseN_mono hrN)
  have hres := (hb M2 γ u (fun _ _ => le_refl _) hV2 (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
    M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH) hM2B a v haβ
    (by rw [hullBelow_congr hcongr]; exact haH)
    ((InTree.congr_M hcongr).mpr hv)).mono_ord
    (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone
      (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_l δ hpow))))))
  exact (InTree.congr_M hcongr).mp hres

/-- Scoped reading theorem in unary `psiN`: `readScoped (zero R o ho) c t` shifts `ReflectC`
by `ω ^ (baseN N + e)` whenever `t : Tree (sig (r + 1))` satisfies `InTree N (r + 1) M e t`. -/
theorem reflectC_readScoped {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {M : ℕ → O} {δ e : O} {c : C (sig r)} {t : Tree (sig (r + 1))}
    (hV : ValidM N (r + 1) M)
    (hδH : δ ∈ HullBelow N (r + 1) M)
    (hc : ReflectC N r M δ c)
    (ht : InTree N (r + 1) M e t) :
    ReflectC N r M (δ + ω ^ (baseN N + e)) (readScoped (zero R o ho) c t) := by
  induction t generalizing M δ e c with
  | z =>
    have hle : δ + baseN N ≤ δ + ω ^ (baseN N + e) := by
      refine add_le_add_l δ ?_
      exact (right_le_opow _ one_lt_omega0).trans
        ((isNormal_opow one_lt_omega0).monotone le_self_add)
    exact (reflectC_zero hrN hR o ho hδH hc).mono_δ hle
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨e', he'H, he'e, hte'⟩ := ht
    have hpos := validM_pos hV
    have hiter : ∀ k : ℕ,
        ReflectC N r M (δ + ω ^ (baseN N + e') * (k : O))
          ((fun d => readScoped (zero R o ho) d t)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : δ + ω ^ (baseN N + e') * (k : O) ∈ HullBelow N (r + 1) M :=
          hullBelow_add hδH (hullBelow_mul_nat hpos
            (hullBelow_exp (hullBelow_add (hullBelow_baseN_top N (r + 1) M) he'H)) k)
        exact ih hV hkH ihk hte'
    intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
    change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (baseN N + e)))))
      (.lim fun n => dy (fun d => readScoped (zero R o ho) d t) c n u v)
    rw [inTree_lim_iff]
    intro n
    have hlt := add_mul_nat_lt_opow δ (baseN N) e' e (2 ^ n) he'e
    exact (hiter (2 ^ n) M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv).mono_ord
      (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone
        (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le)))))
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
    change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (baseN N + e)))))
      (.lim fun n => readScoped (zero R o ho) c (f n) u v)
    rw [inTree_lim_iff]
    exact fun n => ih n hV hδH hc (ht n) M' γ u hM' hV' hγH hu
      M'' β hM'' hV'' hβH hMβ a v haβ haH hv
  | ask i f ih =>
    rw [inTree_ask_iff] at ht
    intro M' γ u hM' hV' hγH hu M'' β hM'' hV'' hβH hMβ a v haβ haH hv
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    by_cases hi : i.val < (sig r).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig r).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
      rw [ownerEnv_oldSlot]
      change InTree N r M'' (psiN N r (β + ω ^ (γ + ω ^ (δ + ω ^ (baseN N + e)))))
        (.ask j fun b => readScoped (zero R o ho) c (f (cast (oldSlot_get j).symm b)) u v)
      rw [inTree_ask_iff]
      intro M''' hM''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validM_keep_top hM''' hV'' hV'''
      let M2 := Function.update M''' r (M'' r)
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m := fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m := fun m hm => (hM' m hm).trans (hM2' m hm)
      obtain ⟨bx, hbxM, hbxΩ, hbxT⟩ := hx
      have hbxM2 : bx < M2 j.val := by
        change bx < Function.update M''' r (M'' r) j.val
        rw [Function.update_of_ne (Nat.ne_of_lt hjr)]
        exact hbxM
      have hbxT2 : InTree N j.val M2 bx x :=
        (InTree.congr_M fun m hm => hcongr m (hm.trans hjr)).mpr hbxT
      have hfx : InTree N (r + 1) M2 e
          (f (cast (sig_get (r + 1) (oldSlot j)).symm x)) :=
        ht M2 hM2 hV2 x ⟨bx, hbxM2, hbxΩ, hbxT2⟩
      have hcast :
          cast (oldSlot_get j).symm (cast (sig_get r j).symm x) =
          cast (sig_get (r + 1) (oldSlot j)).symm x :=
        cast_cast _ _ x
      have hres := ih _ hV2 (hullBelow_mono hM2 hδH) (hc.mono_M hM2) hfx
        M2 γ u (fun _ _ => le_refl _) hV2 (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH)
        (by dsimp [M2]; rw [htop2]; exact hMβ) a v haβ
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hM''' haH)
        ((InTree.congr_M hcongr).mpr (hv.mono_M hM'''))
      exact hcast.symm ▸ (InTree.congr_M hcongr).mp hres
    · have heq : i = newSlot (sig r) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]
      have hBΩ : psiN N r β < ΩN (r + 1) := (psiN_spec N r β).2.1
      obtain ⟨hle2, hV2, hM2B, haM2⟩ :=
        validM_bump hV'' hMβ hBΩ (psiN_E N r β) haβ haH
      let M2 := Function.update M'' r (max (M'' r) (a + 1))
      have hcongr : ∀ m < r, M2 m = M'' m :=
        fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
      have hM2' : ∀ m < r + 1, M' m ≤ M2 m :=
        fun m hm => (hM'' m hm).trans (hle2 m hm)
      have hM2 : ∀ m < r + 1, M m ≤ M2 m :=
        fun m hm => (hM' m hm).trans (hM2' m hm)
      have hval : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
      have hv_cast : InTree N (newSlot (sig r)).val M2 a (cast (by rw [hval]) v) :=
        ((InTree.congr_M hcongr).mpr hv).cast_r hval.symm
      have hfx : InTree N (r + 1) M2 e
          (f (cast (sig_get (r + 1) (newSlot (sig r))).symm (cast (by rw [hval]) v))) :=
        ht M2 hM2 hV2 (cast (by rw [hval]) v)
          ⟨a, by rw [hval]; exact haM2, by rw [hval]; exact haβ.trans hBΩ, hv_cast⟩
      have hcast :
          cast (sig_get (r + 1) (newSlot (sig r))).symm (cast (by rw [hval]) v) =
          cast (newSlot_get (sig r)).symm v :=
        cast_cast _ _ v
      rw [hcast] at hfx
      have hres := ih _ hV2 (hullBelow_mono hM2 hδH) (hc.mono_M hM2) hfx
        M2 γ u (fun _ _ => le_refl _) hV2 (hullBelow_mono hM2' hγH) (hu.mono_M hM2')
        M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH) hM2B a v haβ
        (by rw [hullBelow_congr hcongr]; exact haH)
        ((InTree.congr_M hcongr).mpr hv)
      exact (InTree.congr_M hcongr).mp hres

theorem inTree_singleHead {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {M : ℕ → O} {a : O} {v : Tree (sig r)}
    (hV : ValidM N (r + 1) M) (haM : a ≤ M r) (hv : InTree N r M a v) :
    InTree N (r + 1) M (ω ^ (cardProxy N (r + 1) + a)) (singleHead R o ho v) := by
  have hR' : ReadyOk N (r + 1) (R.push o ho) := hR.push o ho
  have ho' : Bounded (sig (r + 1)).length o := ho.mono (by simp [sig, extend])
  have hres := safeI_boundedAlgs (Nat.succ_le_of_lt hrN) hR' o ho' M 0 a .z
    (DotConeOwnerComposition.weaken v) hV (hullBelow_zero_mem (validM_pos hV))
    (inTree_z N (r + 1) M 0) (hv.weaken haM)
  rw [zero_add] at hres
  exact hres

theorem reflectU_singleton {N r : ℕ} (hrN : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (M : ℕ → O) :
    ReflectU N r M (ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)))) (singleton R o ho) := by
  intro M' β _ hV' hβH hMβ a v haβ haH hv
  have hBΩ : psiN N r β < ΩN (r + 1) := (psiN_spec N r β).2.1
  obtain ⟨hle2, hV2, hM2B, haM2⟩ :=
    validM_bump hV' hMβ hBΩ (psiN_E N r β) haβ haH
  let M2 := Function.update M' r (max (M' r) (a + 1))
  have hcongr : ∀ m < r, M2 m = M' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hv2 : InTree N r M2 a v := (InTree.congr_M hcongr).mpr hv
  have hhead : InTree N (r + 1) M2 (ω ^ (cardProxy N (r + 1) + a)) (singleHead R o ho v) :=
    inTree_singleHead hrN hR o ho hV2 haM2.le hv2
  have hmu : ReflectC N r M2 (baseN N) (mu R o ho) := reflectC_mu hrN hR o ho M2
  have hread := reflectC_readScoped hrN hR o ho hV2 (hullBelow_baseN_top N (r + 1) M2) hmu hhead
  have hseed : ReflectU N r M2 0 (seed R o ho) := reflectU_seed hrN hR o ho M2
  have hu := hread M2 0 (seed R o ho) (fun _ _ => le_refl _) hV2
    (hullBelow_zero_mem (validM_pos hV2)) hseed
  have hcpN : cardProxy N (r + 1) ≤ baseN N := by
    by_cases hlt : r + 1 < N
    · exact (cardProxy_lt_omegaN_succ hlt).le.trans (baseN_mono (Nat.succ_le_of_lt hlt))
    · have heq : r + 1 = N := by omega
      rw [heq]; simp [cardProxy]
  have haN : a ≤ baseN N := (haβ.trans hBΩ).le.trans (baseN_mono hrN)
  have hle :
      0 + ω ^ (baseN N + ω ^ (baseN N + ω ^ (cardProxy N (r + 1) + a))) ≤
      ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N))) := by
    rw [zero_add]
    refine (isNormal_opow one_lt_omega0).monotone ?_
    refine add_le_add_l (baseN N) ?_
    refine (isNormal_opow one_lt_omega0).monotone ?_
    refine add_le_add_l (baseN N) ?_
    exact (isNormal_opow one_lt_omega0).monotone (add_le_add hcpN haN)
  have hres := (hu M2 β (fun _ _ => le_refl _) hV2 (hullBelow_mono hle2 hβH) hM2B a v haβ
    (by rw [hullBelow_congr hcongr]; exact haH) hv2).mono_ord
    (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone hle)))
  exact (InTree.congr_M hcongr).mp hres

end OperatorBounds

/-! ### Section 4: Uniform Upper Bounds on `pendingPositive`, `compactTree`, `fundamentalTree`, and `Bheight` -/

section UniformBounds

/-- Closed-form ordinal bound `γBound N n < capN N` for `pendingPositive n` inside the
repository's unary `ConeBuchholzNCardinal.psiN` hierarchy. Built solely from `baseN N`, `+`,
and `ω^(_)`, so it lies in `GenHull [baseN N] (fsN N k) b` for every `k` and `b`. -/
noncomputable def γBound (N : ℕ) : ℕ → O
  | 0 => ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)))
  | n + 1 => γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))

theorem γBound_mem_genHull (N k : ℕ) (b : O) :
    ∀ n, GenHull [baseN N] (fsN N k) b (γBound N n)
  | 0 =>
    have hb : GenHull [baseN N] (fsN N k) b (baseN N) := GenHull.c (List.mem_cons_self ..)
    GenHull.exp (GenHull.add hb (GenHull.exp (GenHull.add hb (GenHull.exp (GenHull.add hb hb)))))
  | n + 1 =>
    have hb : GenHull [baseN N] (fsN N k) b (baseN N) := GenHull.c (List.mem_cons_self ..)
    GenHull.add (γBound_mem_genHull N k b n)
      (GenHull.exp (GenHull.add hb (GenHull.exp (GenHull.add hb hb))))

theorem γBound_mem_hullBelow (N k : ℕ) (M : ℕ → O) (n : ℕ) :
    γBound N n ∈ HullBelow N k M :=
  fun m _ => γBound_mem_genHull N m (M m) n

theorem γBound_lt_capN (N : ℕ) : ∀ n, γBound N n < capN N
  | 0 => by
    have hE := capN_E N
    have hb : baseN N < capN N := baseN_lt_capN N
    have h1 : baseN N + baseN N < capN N := E_isPrincipal_add hE hb hb
    have h2 : ω ^ (baseN N + baseN N) < capN N := opow_lt_of_E hE h1
    have h3 : baseN N + ω ^ (baseN N + baseN N) < capN N := E_isPrincipal_add hE hb h2
    have h4 : ω ^ (baseN N + ω ^ (baseN N + baseN N)) < capN N := opow_lt_of_E hE h3
    have h5 : baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)) < capN N := E_isPrincipal_add hE hb h4
    exact opow_lt_of_E hE h5
  | n + 1 => by
    have hE := capN_E N
    have hb : baseN N < capN N := baseN_lt_capN N
    have h1 : baseN N + baseN N < capN N := E_isPrincipal_add hE hb hb
    have h2 : ω ^ (baseN N + baseN N) < capN N := opow_lt_of_E hE h1
    have h3 : baseN N + ω ^ (baseN N + baseN N) < capN N := E_isPrincipal_add hE hb h2
    have h4 : ω ^ (baseN N + ω ^ (baseN N + baseN N)) < capN N := opow_lt_of_E hE h3
    exact E_isPrincipal_add hE (γBound_lt_capN N n) h4

/-- Main inductive reflection bound on `pendingPositive n` directly in `ConeBuchholzNCardinal.psiN`. -/
theorem reflectU_pendingPositive (N : ℕ) :
    ∀ (n r : ℕ), r + n < N →
    ∀ {G : Config (sig r)} (R : Ready G), ReadyOk N r R →
    ∀ (o : DotConeForest.Form) (ho : Bounded (sig r).length o) (M : ℕ → O),
      ReflectU N r M (γBound N n) (pendingPositive n R o ho)
  | 0, r, hrN, _, R, hR, o, ho, M =>
    reflectU_singleton hrN hR o ho M
  | n + 1, r, hrnN, G, R, hR, o, ho, M => by
    have hrN : r < N := by omega
    have hr1nN : (r + 1) + n < N := by omega
    have hr1N : r + 1 < N := by omega
    have hr2N : r + 2 ≤ N := by omega
    have ih_cur : ReflectU N r M (γBound N n) (pendingPositive n R o ho) :=
      reflectU_pendingPositive N n r (by omega) R hR o ho M
    intro M' β hM' hV' hβH hMβ a v haβ haH hv
    -- Evaluate the pushed pendingPositive at scope r + 1 using M1 extending M' with cardProxy + 1
    let M1 := Function.update M' (r + 1) (cardProxy N (r + 1) + 1)
    have hcongr1 : ∀ m < r + 1, M1 m = M' m :=
      fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
    have hc1 : cardProxy N (r + 1) < cardProxy N (r + 1) + 1 := lt_add_one _
    have hc2 : cardProxy N (r + 1) + 1 < ΩN (r + 2) :=
      add_one_lt_of_E (omegaN_succ_E (r + 1)) (cardProxy_lt_omegaN_succ hr1N)
    have hc0 : (0 : O) < cardProxy N (r + 1) + 1 :=
      (zero_le (a := cardProxy N (r + 1))).trans_lt hc1
    have hcH : cardProxy N (r + 1) + 1 ∈ HullBelow N (r + 1) M' :=
      hullBelow_add (cardProxy_mem_hullBelow hrN (Nat.le_of_lt hr1N) hV')
        (hullBelow_one (validM_pos hV'))
    have hV1 : ValidM N (r + 2) M1 := validM_update_top hV' hc1 hc2 hcH hc0
    have h0_lt_psi1 : (0 : O) < psiN N (r + 1) 1 := ep (psiN_E N (r + 1) 1)
    have hM1_lt_psi1 : M1 (r + 1) < psiN N (r + 1) 1 := by
      change Function.update M' (r + 1) (cardProxy N (r + 1) + 1) (r + 1) < psiN N (r + 1) 1
      rw [Function.update_self]
      have hcp_eq : cardProxy N (r + 1) = psiN N (r + 1) 0 := by simp [cardProxy, hr1N]
      rw [hcp_eq]
      have h01 : psiN N (r + 1) 0 < psiN N (r + 1) 1 :=
        psiN_lt_of_hull zero_lt_one (GenHull.old h0_lt_psi1)
      exact add_one_lt_of_E (psiN_E N (r + 1) 1) h01
    have ih_push : ReflectU N (r + 1) M1 (γBound N n)
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o)) :=
      reflectU_pendingPositive N n (r + 1) hr1nN (R.push o ho) (hR.push o ho)
        (active G o) (active_bounded G o) M1
    set B1 := psiN N (r + 1) (1 + ω ^ γBound N n)
    have ht1 : InTree N (r + 1) M1 B1
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o) .z) :=
      ih_push M1 1 (fun _ _ => le_refl _) hV1 (hullBelow_one (validM_pos hV1)) hM1_lt_psi1
        0 .z h0_lt_psi1 (hullBelow_zero_mem (validM_pos (validM_mono_r (Nat.le_succ _) hV1)))
        (inTree_z N (r + 1) M1 0)
    have ht' : InTree N (r + 1) M' B1
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o) .z) :=
      (InTree.congr_M hcongr1).mp ht1
    have hmu : ReflectC N r M' (baseN N) (mu R o ho) := reflectC_mu hrN hR o ho M'
    have hread := reflectC_readScoped hrN hR o ho hV' (hullBelow_baseN_top N (r + 1) M') hmu ht'
    have hu := hread M' (γBound N n) (pendingPositive n R o ho) (fun _ _ => le_refl _) hV'
      (γBound_mem_hullBelow N (r + 1) M' n) (ih_cur.mono_M hM')
    have hB1N : B1 ≤ baseN N := (psiN_spec N (r + 1) _).2.1.le.trans (baseN_mono hr2N)
    have hle :
        γBound N n + ω ^ (baseN N + ω ^ (baseN N + B1)) ≤ γBound N (n + 1) := by
      change γBound N n + ω ^ (baseN N + ω ^ (baseN N + B1)) ≤
        γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))
      refine add_le_add_l (γBound N n) ((isNormal_opow one_lt_omega0).monotone ?_)
      exact add_le_add_l (baseN N) ((isNormal_opow one_lt_omega0).monotone (add_le_add_l (baseN N) hB1N))
    exact (hu M' β (fun _ _ => le_refl _) hV' hβH hMβ a v haβ haH hv).mono_ord
      (psiN_mono N r (add_le_add_l β ((isNormal_opow one_lt_omega0).monotone hle)))

/-- Unconditional ZFC uniform collapsing upper bound on `DotConeCompactRank.compactTree (n + 1)`
directly in the repository's unary `ConeBuchholzNCardinal.psiN`. -/
theorem compactTree_succ_height_lt_psiN (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) <
      psiN (n + 1) 0 (capN (n + 1)) := by
  let M : ℕ → O := fun _ => psiN (n + 1) 0 0 + 1
  have hcp0 : cardProxy (n + 1) 0 = psiN (n + 1) 0 0 := by simp [cardProxy]
  have hM0_lt_Ω1 : M 0 < ΩN 1 :=
    add_one_lt_of_E (omegaN_succ_E 0) (psiN_spec (n + 1) 0 0).2.1
  have hM0_pos : (0 : O) < M 0 :=
    (zero_le (a := psiN (n + 1) 0 0)).trans_lt (lt_add_one _)
  have hV : ValidM (n + 1) 1 M := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact ⟨by rw [hcp0]; exact lt_add_one _, hM0_lt_Ω1, hullBelow_zero (n + 1) M (M 0), hM0_pos⟩
  have href := reflectU_pendingPositive (n + 1) n 0 (by omega) R0 (readyOk_R0 (n + 1))
    none (bounded_none 0) M
  have h0_lt_psi1 : (0 : O) < psiN (n + 1) 0 1 := ep (psiN_E (n + 1) 0 1)
  have hM0_lt_psi1 : M 0 < psiN (n + 1) 0 1 := by
    have h01 : psiN (n + 1) 0 0 < psiN (n + 1) 0 1 :=
      psiN_lt_of_hull zero_lt_one (GenHull.old h0_lt_psi1)
    exact add_one_lt_of_E (psiN_E (n + 1) 0 1) h01
  have ht : InTree (n + 1) 0 M (psiN (n + 1) 0 (1 + ω ^ γBound (n + 1) n))
      (DotConeCompactRank.compactTree (n + 1)) :=
    href M 1 (fun _ _ => le_refl _) hV (hullBelow_one (validM_pos hV)) hM0_lt_psi1
      0 .z h0_lt_psi1 (hullBelow_zero (n + 1) M 0) (inTree_z (n + 1) 0 M 0)
  have hle : DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) ≤
      psiN (n + 1) 0 (1 + ω ^ γBound (n + 1) n) :=
    height_le_of_inTree ht
  have hlt_cap : 1 + ω ^ γBound (n + 1) n < capN (n + 1) :=
    E_isPrincipal_add (capN_E (n + 1)) (one_lt_of_E (capN_E (n + 1)))
      (opow_lt_of_E (capN_E (n + 1)) (γBound_lt_capN (n + 1) n))
  have hmem_cap : GenHull [baseN (n + 1)] (fsN (n + 1) 0) (psiN (n + 1) 0 (capN (n + 1)))
      (1 + ω ^ γBound (n + 1) n) :=
    GenHull.add
      (by simpa [opow_zero] using GenHull.exp (GenHull.old (ep (psiN_E (n + 1) 0 (capN (n + 1))))))
      (GenHull.exp (γBound_mem_genHull (n + 1) 0 _ n))
  exact hle.trans_lt (psiN_lt_of_hull hlt_cap hmem_cap)

/-- Base case `compactTree 0`: exact height `1`, strictly below `psiN 1 0 (capN 1)`. -/
theorem compactTree_zero_height :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 0) = 1 := by
  simp [DotConeCompactRank.compactTree, pendingExact, seed, boundedAlgs, nodeAlgs, nodeI,
    DotConeCompactRank.height]

theorem compactTree_zero_height_lt_psiN :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 0) < psiN 1 0 (capN 1) := by
  rw [compactTree_zero_height]
  exact one_lt_of_E (psiN_E 1 0 (capN 1))

/-- Level-1 specialization: `compactTree 1` has height strictly below `psiN 1 0 (capN 1)` and
hence strictly below the Bachmann–Howard ordinal `howardThreshold`. -/
theorem compactTree_one_height_lt_howard :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 1) < howardThreshold :=
  (compactTree_succ_height_lt_psiN 0).trans_le psiN_one_le_howard

/-- Uniform collapsing upper bound on every `DotConeCompactRank.compactTree n`. -/
theorem compactTree_height_lt_psiN (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree n) <
      psiN (max n 1) 0 (capN (max n 1)) := by
  cases n with
  | zero => simpa using compactTree_zero_height_lt_psiN
  | succ n =>
    have hmax : max (n + 1) 1 = n + 1 := Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le n))
    rw [hmax]
    exact compactTree_succ_height_lt_psiN n

/-- Uniform collapsing upper bound on every fundamental tree `DotConeCompactRank.fundamentalTree m`. -/
theorem fundamentalTree_height_lt_psiN (m : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.fundamentalTree m) <
      psiN (2 ^ (m + 1)) 0 (capN (2 ^ (m + 1))) := by
  unfold DotConeCompactRank.fundamentalTree
  have hpos : 0 < 2 ^ (m + 1) := Nat.pos_of_ne_zero (by positivity)
  have hsub : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
  rw [← hsub]
  exact compactTree_succ_height_lt_psiN (2 ^ (m + 1) - 1)

/-- Uniform countable supremum bound on `DotConeCompactRank.Bheight` matching
`ConeBuchholzNCardinal.O_le_iSup_psiN`. -/
theorem Bheight_le_iSup_psiN :
    DotConeCompactRank.Bheight ≤ ⨆ N : ℕ, psiN (N + 1) 0 (capN (N + 1)) := by
  unfold DotConeCompactRank.Bheight
  refine Ordinal.iSup_le fun m => ?_
  have hpos : 0 < 2 ^ (m + 1) := Nat.pos_of_ne_zero (by positivity)
  have hlt := fundamentalTree_height_lt_psiN m
  have hsub : (2 ^ (m + 1) - 1) + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
  rw [← hsub] at hlt
  exact hlt.le.trans (Ordinal.le_iSup (fun N : ℕ => psiN (N + 1) 0 (capN (N + 1))) (2 ^ (m + 1) - 1))

/-- Unconditional ZFC proof that `⨆ N, psiN (N + 1) 0 (capN (N + 1)) < ω₁` and hence `Bheight < ω₁`. -/
theorem iSup_psiN_lt_omega1 :
    (⨆ N : ℕ, psiN (N + 1) 0 (capN (N + 1))) < ΩN 1 := by
  have hnat : Cardinal.mk ℕ < Cardinal.lift.{0, 0} (Cardinal.aleph ((0 + 1 : ℕ) : O)) := by
    simp
  exact iSup_lt_omegaN_succ hnat fun N => (psiN_spec (N + 1) 0 (capN (N + 1))).2.1

theorem Bheight_lt_omega1 : DotConeCompactRank.Bheight < ΩN 1 :=
  Bheight_le_iSup_psiN.trans_lt iSup_psiN_lt_omega1

/-- **CONE Up Reduction (Unary `psiN`)**: `DotConeCompactRank.Bheight ≤ DotBuchholzReference.O`
reduces directly to the repository's unary Buchholz comparison
`∀ N, ∃ k, psiN (N + 1) 0 (capN (N + 1)) ≤ index (level k)`. -/
theorem Bheight_le_O_of_psiN_le_level
    (hBuchholz : ∀ N : ℕ, ∃ k : ℕ,
      psiN (N + 1) 0 (capN (N + 1)) ≤
        DotBuchholzReference.index (DotBuchholzReference.level k)) :
    DotConeCompactRank.Bheight ≤ DotBuchholzReference.O := by
  refine Bheight_le_iSup_psiN.trans ?_
  refine Ordinal.iSup_le fun N => ?_
  obtain ⟨k, hk⟩ := hBuchholz N
  exact hk.trans (Ordinal.typein_lt_type _ _).le

/-- Combined with `BOFixedPoint.bo_iff_height`, any lower bound `O ≤ Bheight` plus the unary
`psiN ≤ index (level k)` bound yields `HasRankRaw Named.bo O`. -/
theorem hasRankRaw_bo_O_of_psiN_bounds
    (hLower : DotBuchholzReference.O ≤ DotConeCompactRank.Bheight)
    (hBuchholz : ∀ N : ℕ, ∃ k : ℕ,
      psiN (N + 1) 0 (capN (N + 1)) ≤
        DotBuchholzReference.index (DotBuchholzReference.level k)) :
    LogicUnity.TrackA.Raw.HasRankRaw LogicUnity.Lanes.AstraA.Named.bo DotBuchholzReference.O :=
  BOFixedPoint.bo_iff_height.mpr (le_antisymm (Bheight_le_O_of_psiN_le_level hBuchholz) hLower)

end UniformBounds

/-! ### Section 5: `R1Calculator` Checks & Axiom Audit -/

theorem r1_endpoint_one :
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 := by
  decide

theorem r1_intervalCheck_one_one :
    R1Calculator.intervalCheck ⟨ONote.ofNat 1, by decide⟩ ⟨ONote.ofNat 1, by decide⟩ = true := by
  decide

#print axioms compactTree_zero_height
#print axioms compactTree_zero_height_lt_psiN
#print axioms compactTree_succ_height_lt_psiN
#print axioms compactTree_one_height_lt_howard
#print axioms compactTree_height_lt_psiN
#print axioms fundamentalTree_height_lt_psiN
#print axioms Bheight_le_iSup_psiN
#print axioms iSup_psiN_lt_omega1
#print axioms Bheight_lt_omega1
#print axioms Bheight_le_O_of_psiN_le_level
#print axioms hasRankRaw_bo_O_of_psiN_bounds
#print axioms r1_endpoint_one
#print axioms r1_intervalCheck_one_one

end LogicUnity.CrossRepo.ConeUpUnaryPsiN
