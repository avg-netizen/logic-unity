import LogicUnity.CrossRepo.PointerCoverTypeSegment
import LogicUnity.CrossRepo.PointerCoverTypeExact
import LogicUnity.CrossRepo.BOPathSeriesBands
import LogicUnity.CrossRepo.BOPathReversal

/-!
# Carlson's ranked β-calculus, executable cut elimination, and consistency on canonical moving Qi tapes

Component 10 proof-theoretic application at the moving recursive level of Candidate A:
wires the executable canonical moving raw-tape well-order (`QiCode` and `Code (T 5)`
of exact order type `deriv (V (ω^·) [1,0,0]) 0`, A-R2298 / A-R2302 / A-R2306) directly
into Carlson's infinitary ranked β-calculus (`CarlsonRankedBetaCalculus`).

Main results proved here (standard axioms only):
1. `gate_veblen_fix`, `gate_veblen_le`, `gate_tri_fix`, `gate_tri_lt`: every depth fence
   `depthType n = idx (fence n) = G^[n+1] 0` (`G ξ = φ(1,0,0,ξ)`) is closed under all
   binary (`veblen`) and ternary (`tri` / `Γ`) Veblen functions below it.
2. `qiReserve u v := fence (max (unpack u).depth (unpack v).depth)` (executable!) and
   `movingReserve g u v` (for any supported base `g : Jumps T F`): strictly dominate both
   `u` and `v`, stay one depth step above `max (depth u) (depth v)`, and supply full
   `veblen` and ternary `tri` room.
3. `moving_derivable_iff`, `moving_pseudo_iff`, `moving_derivable_changeBase`: exact
   equivalence between moving-tape-ranked derivability / pseudoderivability and ordinal
   derivability at `idxOf g u`, plus literal transport under executable `changeBase`.
4. `qi_cut_transfinite`, `qi_cut_free`, `qi_cut_bands` (and base-generalized
   `moving_cut_transfinite`, `moving_cut_free`, `moving_cut_bands`): executable
   moving-tape cut-elimination bounds for single transfinite cuts, full cut elimination,
   and arbitrary finite lists of transfinite cut bands uniformly in list length.
5. `moving_consistent`, `qi_consistent`, `qi_wf_iff_consistent`: consistency of the
   moving-tape-ranked calculus for every cut set and exact well-foundedness converse.
6. Concrete `by decide` witnesses on depth-0 and depth-1 moving `QiCode` tapes.
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open BOPath.Notation
open BOPath.Series (bands)
open CarlsonRankedBetaCalculus
open TransfiniteVeblenCodeSem (Diag FixAll Sec sec_fix sec_zero_coef sec_normal sec_pos diag_normal)
open TransfiniteVeblenCodeFinite (sec_zero_eq)

/-! ## Part 1: Computable ranked calculus and executable height bound on moving tapes -/

/-- Carlson's ranked β-calculus indexed directly by canonical moving raw tapes `Code B`
ordered by executable `before`. -/
def movingRanked (B : Pat) {S : Type*} (C : RuleSystem S) : RuleSystem (S × Code B) :=
  RankedProd C (before (B := B))

/-- Specialization to the concrete epsilon-base moving raw tapes `QiCode`. -/
def qiRanked {S : Type*} (C : RuleSystem S) : RuleSystem (S × QiCode) :=
  movingRanked (epsStep 5) C

/-- Executable moving-tape cut-elimination bound: one depth fence above both inputs. -/
def qiReserve (u v : QiCode) : QiCode :=
  fence (max (unpack u).depth (unpack v).depth)

/-- Base-generalized executable moving-tape cut-elimination bound for any supported base
`g : Jumps T F`: packs the canonical depth fence directly at base `T 5`. -/
def movingReserve {T : ℕ → Pat} {F : K → K} (g : Jumps T F) (u v : Code (T 5)) : Code (T 5) :=
  pack g (unpack (fence (max (unpack u).depth (unpack v).depth)))
    (unpack_data epsilon_jump (fence (max (unpack u).depth (unpack v).depth))).1

/-! ## Part 2: Binary (`veblen`) and ternary (`tri` / `Γ`) closure at every depth fence -/

noncomputable section

set_option maxHeartbeats 1200000

variable {T S' : ℕ → Pat} {F G : K → K}

/-- `veblenWith root` (where `root x = ω ^ x`) coincides with `CarlsonRankedBetaCalculus.veblen`. -/
theorem veblenWith_root_eq_veblen : ∀ b : K, veblenWith root b = veblen b := by
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · rw [veblenWith_zero, veblen_zero]
      rfl
    · have hsub1 : Set.range (veblenWith root b) ⊆ Set.range (veblen b) := by
        intro z hz
        rw [mem_range_veblen hb]
        intro i hi
        have hfix := (mem_range_veblenWith root_normal hb).mp hz i hi
        rwa [ih i hi] at hfix
      have hsub2 : Set.range (veblen b) ⊆ Set.range (veblenWith root b) := by
        intro z hz
        rw [mem_range_veblenWith root_normal hb]
        intro i hi
        have hfix := (mem_range_veblen hb).mp hz i hi
        rwa [← ih i hi] at hfix
      funext x
      exact le_antisymm
        (compare_ranges (isNormal_veblen b) (isNormal_veblenWith root_normal b) hsub1 x)
        (compare_ranges (isNormal_veblenWith root_normal b) (isNormal_veblen b) hsub2 x)

/-- Every value of `gate = Sec 2 root 1` is a fixed point of `veblen ρ` for all `ρ < z`. -/
theorem gate_veblen_fix {z ρ : K} (hz : z ∈ Set.range gate) (hρ : ρ < z) :
    veblen ρ z = z := by
  have hfix2 : FixAll 2 root z := by
    have h := sec_fix 2 root_normal root_pos zero_lt_one hz
    rwa [sec_zero_coef] at h
  have hdiag0 : Diag 0 root z = z := hfix2.2 0 (by norm_num)
  have hmem : z ∈ Set.range (Sec 0 root z) := ⟨0, hdiag0⟩
  have hsec : Sec 0 root ρ z = z := (sec_fix 0 root_normal root_pos hρ hmem).1
  rwa [sec_zero_eq root_normal root_pos ρ, veblenWith_root_eq_veblen ρ] at hsec

theorem gate_veblen_le {z ρ α : K} (hz : z ∈ Set.range gate) (hρ : ρ < z) (hα : α ≤ z) :
    veblen ρ α ≤ z :=
  ((isNormal_veblen ρ).monotone hα).trans_eq (gate_veblen_fix hz hρ)

theorem gate_veblen_lt {z ρ α : K} (hz : z ∈ Set.range gate) (hρ : ρ < z) (hα : α < z) :
    veblen ρ α < z :=
  ((isNormal_veblen ρ).strictMono hα).trans_eq (gate_veblen_fix hz hρ)

/-- Every value of `gate = Sec 2 root 1` is also closed under ternary Veblen `tri a b c`
(including `Γ`-numbers `tri 1 0 c = tier 1 c`). -/
theorem gate_tri_fix {z a b : K} (hz : z ∈ Set.range gate) (ha : a < z) (hb : b < z) :
    tri a b z = z := by
  have hfix2 : FixAll 2 root z := by
    have h := sec_fix 2 root_normal root_pos zero_lt_one hz
    rwa [sec_zero_coef] at h
  have hdiag1 : Diag 1 root z = z := hfix2.2 1 one_lt_two
  have hmem1 : z ∈ Set.range (Sec 1 root z) := ⟨0, hdiag1⟩
  have hfix1 : FixAll 1 (tier a) z := sec_fix 1 root_normal root_pos ha hmem1
  have hdiag0 : Diag 0 (tier a) z = z := hfix1.2 0 zero_lt_one
  have hmem0 : z ∈ Set.range (Sec 0 (tier a) z) := ⟨0, hdiag0⟩
  exact (sec_fix 0 (tier_normal a) (tier_pos a) hb hmem0).1

theorem gate_tri_lt {z a b c : K} (hz : z ∈ Set.range gate) (ha : a < z) (hb : b < z) (hc : c < z) :
    tri a b c < z :=
  ((tri_normal a b).strictMono hc).trans_eq (gate_tri_fix hz ha hb)

/-! ## Part 3: Properties of `qiReserve` and `movingReserve` -/

theorem qiReserve_idx (u v : QiCode) :
    idx (qiReserve u v) = depthType (max (unpack u).depth (unpack v).depth) :=
  idx_fence _

theorem qiReserve_mem_gate (u v : QiCode) :
    idx (qiReserve u v) ∈ Set.range gate := by
  rw [qiReserve_idx]
  exact depth_mem _

theorem qiReserve_lt_left (u v : QiCode) : idx u < idx (qiReserve u v) := by
  rw [qiReserve_idx, idx_depth]
  exact le_max_left _ _

theorem qiReserve_lt_right (u v : QiCode) : idx v < idx (qiReserve u v) := by
  rw [qiReserve_idx, idx_depth]
  exact le_max_right _ _

theorem qiReserve_before_left (u v : QiCode) : before u (qiReserve u v) := by
  rw [← Ordinal.typein_lt_typein before]
  exact qiReserve_lt_left u v

theorem qiReserve_before_right (u v : QiCode) : before v (qiReserve u v) := by
  rw [← Ordinal.typein_lt_typein before]
  exact qiReserve_lt_right u v

theorem qiReserve_veblen_room (u v : QiCode) {ρ α : K}
    (hρ : ρ ≤ idx v) (hα : α ≤ idx (qiReserve u v)) :
    veblen ρ α ≤ idx (qiReserve u v) :=
  gate_veblen_le (qiReserve_mem_gate u v) (hρ.trans_lt (qiReserve_lt_right u v)) hα

theorem qiReserve_tri_closed (u v : QiCode) {a b c : K}
    (ha : a < idx (qiReserve u v)) (hb : b < idx (qiReserve u v)) (hc : c < idx (qiReserve u v)) :
    tri a b c < idx (qiReserve u v) :=
  gate_tri_lt (qiReserve_mem_gate u v) ha hb hc

theorem qiReserve_depth (u v : QiCode) :
    (unpack (qiReserve u v)).depth = max (unpack u).depth (unpack v).depth + 1 :=
  fence_depth _

theorem qiReserve_within {u v : QiCode} {n : ℕ}
    (hu : low (epsStep 5) n u) (hv : low (epsStep 5) n v) :
    low (epsStep 5) (n + 1) (qiReserve u v) ∧ before (qiReserve u v) (fence (n + 1)) := by
  have hdu : (unpack u).depth ≤ n := (within_depth epsilon_jump u n).mp hu
  have hdv : (unpack v).depth ≤ n := (within_depth epsilon_jump v n).mp hv
  have hd : (unpack (qiReserve u v)).depth ≤ n + 1 := by
    rw [qiReserve_depth]
    exact Nat.succ_le_succ (max_le hdu hdv)
  have hlow : low (epsStep 5) (n + 1) (qiReserve u v) :=
    (within_depth epsilon_jump (qiReserve u v) (n + 1)).mpr hd
  exact ⟨hlow, (fence_before (qiReserve u v) (n + 1)).mpr hlow⟩

/-! ## Part 4: Exact equivalence with ordinal-ranked β-calculus & base-change invariance -/

/-- Ordinal position of a canonical moving raw tape `u : Code (T 5)`. -/
def idxOf (g : Jumps T F) (u : Code (T 5)) : K :=
  @Ordinal.typein _ (before (B := T 5)) (wellOrder g) u

theorem moving_wf (g : Jumps T F) : WellFounded (before (B := T 5)) :=
  (wellOrder g).wf

theorem toQi_eq_changeBase (g : Jumps T F) (u : Code (T 5)) :
    toQi g u = changeBase g epsilon_jump u := rfl

theorem idxOf_eq_idx_toQi (g : Jumps T F) (u : Code (T 5)) :
    idxOf g u = idx (toQi g u) := by
  letI : IsWellOrder (Code (T 5)) before := wellOrder g
  exact (Ordinal.typein_apply (changeBase g epsilon_jump).toInitialSeg u).symm

theorem idxOf_before_iff (g : Jumps T F) (u v : Code (T 5)) :
    before u v ↔ idxOf g u < idxOf g v := by
  letI : IsWellOrder (Code (T 5)) before := wellOrder g
  exact (Ordinal.typein_lt_typein before).symm

theorem idxOf_lt_size (g : Jumps T F) (u : Code (T 5)) :
    idxOf g u < size := by
  rw [idxOf_eq_idx_toQi]
  exact idx_lt _

theorem idxOf_surj (g : Jumps T F) {x : K} (hx : x < size) :
    ∃ u : Code (T 5), idxOf g u = x := by
  obtain ⟨A, rfl⟩ := exists_at hx
  refine ⟨transport epsilon_jump g A, ?_⟩
  rw [idxOf_eq_idx_toQi]
  have h : toQi g (transport epsilon_jump g A) = A :=
    (transport_comp epsilon_jump g epsilon_jump A).trans (transport_refl epsilon_jump A)
  rw [h]

theorem movingReserve_eq_transport (g : Jumps T F) (u v : Code (T 5)) :
    movingReserve g u v = transport epsilon_jump g (qiReserve (toQi g u) (toQi g v)) := by
  apply Subtype.ext
  change emitTape (T 5) (unpack (fence (max (unpack u).depth (unpack v).depth))) =
    emitTape (T 5) (unpack (fence (max (unpack (transport g epsilon_jump u)).depth
      (unpack (transport g epsilon_jump v)).depth)))
  rw [unpack_transport, unpack_transport]

theorem idxOf_movingReserve (g : Jumps T F) (u v : Code (T 5)) :
    idxOf g (movingReserve g u v) = idx (qiReserve (toQi g u) (toQi g v)) := by
  rw [movingReserve_eq_transport, idxOf_eq_idx_toQi]
  have h : toQi g (transport epsilon_jump g (qiReserve (toQi g u) (toQi g v))) =
      qiReserve (toQi g u) (toQi g v) :=
    (transport_comp epsilon_jump g epsilon_jump _).trans (transport_refl epsilon_jump _)
  rw [h]

theorem idxOf_epsilon (u : QiCode) : idxOf epsilon_jump u = idx u := by
  rw [idxOf_eq_idx_toQi]
  have h : toQi epsilon_jump u = u := transport_refl epsilon_jump u
  rw [h]

/-- Exact equivalence between moving-tape-ranked derivability and ordinal-ranked derivability
for ANY rule system `C` and ANY supported base `g : Jumps T F`. -/
theorem moving_derivable_iff (g : Jumps T F) {S : Type*} (C : RuleSystem S)
    (s : S) (u : Code (T 5)) :
    Derivable (movingRanked (T 5) C) (s, u) ↔
      Derivable (RankedProd C ((· < ·) : K → K → Prop)) (s, idxOf g u) := by
  induction u using (moving_wf g).induction generalizing s with
  | h u ih =>
    unfold movingRanked
    rw [ranked_step, ranked_step]
    constructor
    · rintro ⟨P, hP, t⟩
      refine ⟨P, hP, fun q hq => ?_⟩
      obtain ⟨v, hv, hd⟩ := t q hq
      exact ⟨idxOf g v, (idxOf_before_iff g v u).mp hv, (ih v hv q).mp hd⟩
    · rintro ⟨P, hP, t⟩
      refine ⟨P, hP, fun q hq => ?_⟩
      obtain ⟨a, ha, hd⟩ := t q hq
      obtain ⟨v, rfl⟩ := idxOf_surj g (ha.trans (idxOf_lt_size g u))
      have hv : before v u := (idxOf_before_iff g v u).mpr ha
      exact ⟨v, hv, (ih v hv q).mpr hd⟩

/-- Exact equivalence for pseudoderivability on canonical moving raw tapes. -/
theorem moving_pseudo_iff (g : Jumps T F) {S : Type*} (C : RuleSystem S)
    (s : S) (u : Code (T 5)) :
    (s, u) ∈ PseudoderivableSet (movingRanked (T 5) C) ↔
      Derivable (RankedProd C ((· < ·) : K → K → Prop)) (s, idxOf g u) := by
  unfold movingRanked
  rw [pseudoderivableSet_rankedProd_eq_derivableSet C (moving_wf g)]
  exact moving_derivable_iff g C s u

/-- Base-change invariance: `changeBase g₁ g₂` preserves and reflects derivability literally. -/
theorem moving_derivable_changeBase (g₁ : Jumps T F) (g₂ : Jumps S' G) {S : Type*}
    (C : RuleSystem S) (s : S) (u : Code (T 5)) :
    Derivable (movingRanked (T 5) C) (s, u) ↔
      Derivable (movingRanked (S' 5) C) (s, changeBase g₁ g₂ u) := by
  rw [moving_derivable_iff g₁, moving_derivable_iff g₂]
  have h : idxOf g₂ (changeBase g₁ g₂ u) = idxOf g₁ u := by
    rw [idxOf_eq_idx_toQi g₁, idxOf_eq_idx_toQi g₂]
    have ht : toQi g₂ (changeBase g₁ g₂ u) = toQi g₁ u :=
      transport_comp g₁ g₂ epsilon_jump u
    rw [ht]
  rw [h]

theorem moving_pseudo_changeBase (g₁ : Jumps T F) (g₂ : Jumps S' G) {S : Type*}
    (C : RuleSystem S) (s : S) (u : Code (T 5)) :
    (s, u) ∈ PseudoderivableSet (movingRanked (T 5) C) ↔
      (s, changeBase g₁ g₂ u) ∈ PseudoderivableSet (movingRanked (S' 5) C) := by
  rw [moving_pseudo_iff g₁, moving_pseudo_iff g₂]
  have h : idxOf g₂ (changeBase g₁ g₂ u) = idxOf g₁ u := by
    rw [idxOf_eq_idx_toQi g₁, idxOf_eq_idx_toQi g₂]
    have ht : toQi g₂ (changeBase g₁ g₂ u) = toQi g₁ u :=
      transport_comp g₁ g₂ epsilon_jump u
    rw [ht]
  rw [h]

/-! ## Part 5: Executable moving-tape cut elimination & consistency -/

theorem moving_relax (g : Jumps T F) {ξ ρ : K} {Γ : Sequent} {u : Code (T 5)} (h : ξ ≤ ρ)
    (d : (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt ξ)))) :
    (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt ρ))) := by
  have aux : ∀ t, Derivable (CInfOrd (SigmaAt ξ)) t → Derivable (CInfOrd (SigmaAt ρ)) t := by
    intro t ht
    induction ht with
    | step hR _ ih =>
      obtain ⟨P, hP, e, hle⟩ := hR
      exact .step ⟨P, CInfHierarchy.mono h hP, e, hle⟩ ih
  exact (moving_pseudo_iff g _ _ _).mpr (aux _ ((moving_pseudo_iff g _ _ _).mp d))

theorem moving_veblen_cut (g : Jumps T F) {ξ ρ : K} {Γ : Sequent} {u w : Code (T 5)}
    (hl : veblen ρ (idxOf g u) ≤ idxOf g w)
    (d : (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt (ξ + ω ^ ρ))))) :
    Derivable (movingRanked (T 5) (CInf (SigmaAt ξ))) (Γ, w) := by
  have a : Derivable (CInfOrd (SigmaAt (ξ + ω ^ ρ))) (Γ, idxOf g u) :=
    (moving_pseudo_iff g _ _ _).mp d
  obtain ⟨P, k, s⟩ := ranked_step.mp (cut_elimination_veblen ξ ρ _ _ a)
  refine (moving_derivable_iff g _ _ _).mpr (ranked_step.mpr ⟨P, k, fun x m => ?_⟩)
  obtain ⟨y, r, b⟩ := s x m
  exact ⟨y, r.trans_le hl, b⟩

/-- **Transfinite cut reduction on canonical moving tapes (`Code (T 5)`):**
eliminates a cut band `ω ^ (idxOf g v)` using the single executable bound `movingReserve g u v`. -/
theorem moving_cut_transfinite (g : Jumps T F) {ξ : K} {Γ : Sequent} (u v : Code (T 5))
    (d : (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt (ξ + ω ^ idxOf g v))))) :
    Derivable (movingRanked (T 5) (CInf (SigmaAt ξ))) (Γ, movingReserve g u v) := by
  apply moving_veblen_cut g _ d
  rw [idxOf_movingReserve, idxOf_eq_idx_toQi g u, idxOf_eq_idx_toQi g v]
  exact qiReserve_veblen_room (toQi g u) (toQi g v) le_rfl (qiReserve_lt_left _ _).le

/-- **Full cut elimination on canonical moving tapes (`Code (T 5)`):**
eliminates all cuts of rank `< idxOf g v` into a cut-free derivation at `movingReserve g u v`. -/
theorem moving_cut_free (g : Jumps T F) {Γ : Sequent} (u v : Code (T 5))
    (d : (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt (idxOf g v))))) :
    Derivable (movingRanked (T 5) (CInf ∅)) (Γ, movingReserve g u v) := by
  rw [← sigmaAt_zero_eq_empty]
  exact moving_cut_transfinite g u v
    (moving_relax g (by rw [zero_add]; exact right_le_opow _ one_lt_omega0) d)

/-- **Uniform elimination of arbitrary finite lists of transfinite cut bands** on `Code (T 5)`:
one single output moving tape `movingReserve g u v` handles any finite list `r` of
exponents `≤ idxOf g v`, independently of the list length. -/
theorem moving_cut_bands (g : Jumps T F) {ξ : K} {Γ : Sequent} (u v : Code (T 5)) {r : List K}
    (hl : ∀ y ∈ r, y ≤ idxOf g v)
    (d : (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt (bands ξ r))))) :
    Derivable (movingRanked (T 5) (CInf (SigmaAt ξ))) (Γ, movingReserve g u v) := by
  induction r generalizing ξ with
  | nil =>
    change (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt ξ))) at d
    have a : Derivable (CInfOrd (SigmaAt ξ)) (Γ, idxOf g u) := (moving_pseudo_iff g _ _ _).mp d
    obtain ⟨P, k, s⟩ := ranked_step.mp a
    have hle : idxOf g u ≤ idxOf g (movingReserve g u v) := by
      rw [idxOf_movingReserve, idxOf_eq_idx_toQi g u]
      exact (qiReserve_lt_left _ _).le
    refine (moving_derivable_iff g _ _ _).mpr (ranked_step.mpr ⟨P, k, fun x m => ?_⟩)
    obtain ⟨y, hv, b⟩ := s x m
    exact ⟨y, hv.trans_le hle, b⟩
  | cons y r ih =>
    have a := ih (ξ := ξ + ω ^ y) (fun z hz => hl z (by simp [hz])) d
    have hroom : veblen y (idxOf g (movingReserve g u v)) ≤ idxOf g (movingReserve g u v) := by
      rw [idxOf_movingReserve]
      exact qiReserve_veblen_room (toQi g u) (toQi g v)
        ((hl y (by simp)).trans_eq (idxOf_eq_idx_toQi g v)) le_rfl
    exact moving_veblen_cut g hroom
      ((moving_pseudo_iff g _ _ _).mpr ((moving_derivable_iff g _ _ _).mp a))

theorem movingReserve_epsilon (u v : QiCode) :
    movingReserve epsilon_jump u v = qiReserve u v := by
  rw [movingReserve_eq_transport, transport_refl epsilon_jump,
    show toQi epsilon_jump u = u from transport_refl epsilon_jump u,
    show toQi epsilon_jump v = v from transport_refl epsilon_jump v]

/-- Concrete epsilon-base (`QiCode`) versions of transfinite cut elimination,
full cut elimination, and arbitrary-band cut elimination. -/
theorem qi_cut_transfinite {ξ : K} {Γ : Sequent} (u v : QiCode)
    (d : (Γ, u) ∈ PseudoderivableSet (qiRanked (CInf (SigmaAt (ξ + ω ^ idx v))))) :
    Derivable (qiRanked (CInf (SigmaAt ξ))) (Γ, qiReserve u v) := by
  have h := moving_cut_transfinite epsilon_jump u v (by rwa [idxOf_epsilon])
  rwa [movingReserve_epsilon] at h

theorem qi_cut_free {Γ : Sequent} (u v : QiCode)
    (d : (Γ, u) ∈ PseudoderivableSet (qiRanked (CInf (SigmaAt (idx v))))) :
    Derivable (qiRanked (CInf ∅)) (Γ, qiReserve u v) := by
  have h := moving_cut_free epsilon_jump u v (by rwa [idxOf_epsilon])
  rwa [movingReserve_epsilon] at h

theorem qi_cut_bands {ξ : K} {Γ : Sequent} (u v : QiCode) {r : List K}
    (hl : ∀ y ∈ r, y ≤ idx v)
    (d : (Γ, u) ∈ PseudoderivableSet (qiRanked (CInf (SigmaAt (bands ξ r))))) :
    Derivable (qiRanked (CInf (SigmaAt ξ))) (Γ, qiReserve u v) := by
  have h := moving_cut_bands epsilon_jump u v (fun y hy => (hl y hy).trans_eq (idxOf_epsilon v).symm) d
  rwa [movingReserve_epsilon] at h

/-- **Consistency on every canonical moving raw tape** and every cut set,
for every supported base `g : Jumps T F`. -/
theorem moving_consistent (g : Jumps T F) (u : Code (T 5)) (cuts : Set IFormula) :
    (∅, u) ∉ PseudoderivableSet (movingRanked (T 5) (CInf cuts)) :=
  (Semantics.wf_iff (before (B := T 5)) cuts).mp (moving_wf g) u

theorem qi_consistent (u : QiCode) (cuts : Set IFormula) :
    (∅, u) ∉ PseudoderivableSet (qiRanked (CInf cuts)) :=
  moving_consistent epsilon_jump u cuts

/-- Exact soundness/accessibility converse for any candidate order `r` on `QiCode`:
absence of empty-sequent pseudoderivations is equivalent to well-foundedness of `r`. -/
theorem qi_wf_iff_consistent (r : QiCode → QiCode → Prop) (cuts : Set IFormula) :
    WellFounded r ↔ ∀ u : QiCode, (∅, u) ∉ PseudoderivableSet (RankedProd (CInf cuts) r) :=
  Semantics.wf_iff r cuts

end

/-! ## Part 6: Concrete kernel-decided moving-tape examples -/

theorem example_qiReserve_first_second_eq :
    qiReserve firstCode second = fence 0 := by decide

theorem example_qiReserve_first_second_dominates :
    before firstCode (qiReserve firstCode second) ∧
    before second (qiReserve firstCode second) := by decide

theorem example_qiReserve_fence0_second_eq :
    qiReserve (fence 0) second = fence 1 := by decide

theorem example_qiReserve_fence0_second_dominates :
    before (fence 0) (qiReserve (fence 0) second) ∧
    before second (qiReserve (fence 0) second) := by decide

#print axioms veblenWith_root_eq_veblen
#print axioms gate_veblen_fix
#print axioms gate_tri_lt
#print axioms qiReserve_veblen_room
#print axioms qiReserve_tri_closed
#print axioms qiReserve_within
#print axioms moving_derivable_iff
#print axioms moving_pseudo_iff
#print axioms moving_derivable_changeBase
#print axioms moving_cut_transfinite
#print axioms moving_cut_free
#print axioms moving_cut_bands
#print axioms qi_cut_transfinite
#print axioms qi_cut_free
#print axioms qi_cut_bands
#print axioms moving_consistent
#print axioms qi_consistent
#print axioms qi_wf_iff_consistent
#print axioms example_qiReserve_first_second_eq
#print axioms example_qiReserve_first_second_dominates
#print axioms example_qiReserve_fence0_second_eq
#print axioms example_qiReserve_fence0_second_dominates

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
