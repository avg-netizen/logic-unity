import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
import LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls
import LogicUnity.CrossRepo.RnVeblenOmega
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional Nested-Fork Gap `μ`-Bound Below `φ(n+1, ω)` for All `n ≥ 1`
and Full Agreement at Every `φ(n+1, k)` and `φ(n+1, ω)`

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **Nested `(n + 1)`-fork `Σ₁` term engine (`Section 1`):**
   - `Ex.and`: conjunction closure for existential bounded-witness predicates `Ex`.
   - `InForkIter rows n k c b`: `k`-fold nested `(n + 1)`-forks inside `(c, b)` (`k = 0` is
     `ForkPos rows n c b`; `k + 1` requires `ForkPos rows n c b` plus a strictly interior
     `InForkIter rows n k c' b'` with `c < c' < b' < b`).
   - `ETm`, `valE`, `CovE`, `PatPosE`: extended Veblen terms with generator `.inFork n k r`
     of value `φ(n + 1, k) + valE r`, with domination (`domE`), rank (`rankE`), and source
     lower bound (`veblen_dvd_source_E`, `veblen_le_source_E`).

2. **Shift invariance & existence of nested forks at every `φ(n + 1, k)` (`Section 2`):**
   - `forkPos_at_exact_power_block_explicit`: explicit `ForkPos R n c (c + a * (n + 1))`
     at `c = a * ω^(n + 1)` with `c + a * (n + 1) ≤ lhVal a` and `R 1 a c`.
   - `inForkIter_shift`: `smallInterval_recurrence` preserves `InForkIter R n k` inside `(0, a)`.
   - `exists_inForkIter_at_veblen_nat`: for every `n, k : ℕ`, at `p = φ(n + 1, k)`, there exist
     `0 < c₀ < b₀ ≤ lhVal p` with `InForkIter R n k c₀ b₀`.

3. **Unconditional gap `μ`-bound below `φ(n + 1, ω)` for every `n ≥ 1` (`Section 3`):**
   - `native_mu_lt_power_between_nat_succ`: for every `n ≥ 1`, `k : ℕ`, and epsilon `a` with
     `φ(n + 1, k) < a < φ(n + 1, k + 1)`, `muVal R a < ω^(n + 1)`.
   - `gapMuBound_at_veblen_omega`: `GapMuBound R n (φ(n + 1, ω))` holds unconditionally in
     pure `R₂` for every `n ≥ 1`.

4. **Unconditional full 5-way agreement at every `φ(n + 1, k)` and `φ(n + 1, ω)` (`Section 4`):**
   - `finite_band_nat_full_agreement`: full 5-way agreement (`κ`, `μ`, full `ν`, `ExactWall`,
     `lhVal = a * ω^(n+1) + a * (n+1)`, `lh2`, `Agreement`) at every `φ(n + 1, k)` (`n ≥ 1, k : ℕ`).
   - `finite_band_omega_full_agreement`: full 5-way agreement and exact native wall
     `lhVal (φ(n+1, ω)) = φ(n+1, ω) * ω^(n+1) + φ(n+1, ω) * (n+1) + 1` at every `φ(n + 1, ω)`
     (`n ≥ 1`), closing the `+ 1` native wall upper bound across all finite Veblen levels.

5. **Exact `κ`/`μ`/`ν` agreement across all non-`φ(2, ·)` epsilons below `φ(2, ω)` (`Section 5`):**
   - `below_phi_two_omega_nonfixed_mu_eq_omega`: for every epsilon `a < φ(2, ω)` outside
     `Set.range (veblen 2)`, `muVal R a = ω = muBase 1 a`, `kappaVal R a = fixedOps.kappa [] a = a`,
     and `∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ`.

6. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 6`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeNestedForkGapMu

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)
open DotWilkenHeight
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  ren ren_eval ren_scope eval_congr rowOne_of_rowTwo opow_succ_dvd_of_cofinal
  opow_dvd_of_forall_lt lt_add_cases)
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex rowOne_refl
  opow_veblen_of_pos isSuccLimit_veblen_of_pos succ_lt_veblen_of_pos
  iterate_veblen_lt veblen_succ_split veblen_add_one_zero_eq_iSup)
open RnSharpWilkenLandmarks (forkPos_of_vec)
open DotWilkenBridgeFiniteVeblenUpper (forkBase fork_at_power_block
  native_mu_lt_power_below_forkBase)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (terminal_cap_floor)
open DotWilkenBridgeBlockFold DotWilkenBridgeCellFold
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge
  all_eps_below_gamma0_repaired_global_wall)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound veblen_lt_forkBase_succ
  finite_band_native_wall_exact_of_gapMu finite_band_full_agreement_of_gapMu
  finite_band_succ_full_agreement_of_gapMu)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: `Ex.and` and the Nested-Fork `Σ₁` Term Engine -/

section NestedForkEngine

variable {rows : Rows}

/-- Conjunction closure for existential bounded-witness predicates `Ex`. -/
theorem Ex.and {P Q : Ord → Ord → Prop} (hP : Ex rows P) (hQ : Ex rows Q) :
    Ex rows (fun u y => P u y ∧ Q u y) := by
  obtain ⟨m, p, hps, hp⟩ := hP
  obtain ⟨n, q, hqs, hq⟩ := hQ
  let f : ℕ → ℕ := fun i => if i < m then i else if i = m then m + n else m + n + 1
  let g : ℕ → ℕ := fun i => if i < n then m + i else if i = n then m + n else m + n + 1
  refine ⟨m + n, .conj (ren f p) (ren g q),
    ⟨ren_scope (fun i hi => by simp only [f]; split_ifs <;> omega) p hps,
     ren_scope (fun i hi => by simp only [g]; split_ifs <;> omega) q hqs⟩,
    fun u y => ?_⟩
  constructor
  · rintro ⟨hPu, hQu⟩
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := (hp u y).1 hPu
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := (hq u y).1 hQu
    let v : ℕ → Ord := fun i =>
      if i < m then a i else if i < m + n then b (i - m) else if i = m + n then y else u
    have vy : v (m + n) = y := by
      simp only [v, Nat.lt_irrefl, ↓reduceIte]
      rw [if_neg (by omega)]
    have vu : v (m + n + 1) = u := by
      simp only [v]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have va : ∀ i < m, v i = a i := fun i hi => by simp only [v, if_pos hi]
    have vb : ∀ i < n, v (m + i) = b i := fun i hi => by
      simp only [v]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    refine ⟨v, fun i hi => ?_, vy, vu, ?_, ?_⟩
    · rcases lt_or_ge i m with h | h
      · rw [va i h]; exact ha1 i h
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [vb j (by omega)]; exact hb1 j (by omega)
    · rw [ren_eval]
      refine (eval_congr (m := m + 2) (fun i hi => ?_) p hps).1 ha4
      simp only [f]
      split_ifs with h h'
      · exact (va i h).symm
      · rw [h', vy, ha2]
      · obtain rfl : i = m + 1 := by omega
        rw [ha3, vu]
    · rw [ren_eval]
      refine (eval_congr (m := n + 2) (fun i hi => ?_) q hqs).1 hb4
      simp only [g]
      split_ifs with h h'
      · exact (vb i h).symm
      · rw [h', vy, hb2]
      · obtain rfl : i = n + 1 := by omega
        rw [hb3, vu]
  · rintro ⟨v, h1, h2, h3, h4, h5⟩
    rw [ren_eval] at h4 h5
    refine ⟨(hp u y).2 ⟨fun i => v (f i), fun i hi => ?_, ?_, ?_, h4⟩,
            (hq u y).2 ⟨fun i => v (g i), fun i hi => ?_, ?_, ?_, h5⟩⟩
    · simp only [f, if_pos hi]; exact h1 i (by omega)
    · dsimp only; have : f m = m + n := by simp [f]
      rw [this, h2]
    · dsimp only; have : f (m + 1) = m + n + 1 := by
        simp only [f]; rw [if_neg (by omega), if_neg (by omega)]
      rw [this, h3]
    · simp only [g, if_pos hi]; exact h1 (m + i) (by omega)
    · dsimp only; have : g n = m + n := by simp [g]
      rw [this, h2]
    · dsimp only; have : g (n + 1) = m + n + 1 := by
        simp only [g]; rw [if_neg (by omega), if_neg (by omega)]
      rw [this, h3]

/-- `k`-fold nested `(n + 1)`-forks: `InForkIter rows n 0 c b` is `ForkPos rows n c b`,
and `InForkIter rows n (k + 1) c b` additionally embeds an `InForkIter rows n k` strictly
inside `(c, b)`. -/
def InForkIter (rows : Rows) (n : ℕ) : ℕ → Ord → Ord → Prop
  | 0 => ForkPos rows n
  | k + 1 => fun c b =>
      ForkPos rows n c b ∧ ∃ c' b', c < c' ∧ InForkIter rows n k c' b' ∧ b' < b

theorem InForkIter.forkPos {n : ℕ} :
    ∀ {k : ℕ} {c b : Ord}, InForkIter rows n k c b → ForkPos rows n c b
  | 0, _, _, h => h
  | _ + 1, _, _, h => h.1

theorem InForkIter.lt {n k : ℕ} {c b : Ord} (h : InForkIter rows n k c b) : c < b :=
  ForkPos.lt h.forkPos

theorem InForkIter.rowTwo {n k : ℕ} {c b : Ord} (h : InForkIter rows n k c b) : rows 2 c b :=
  ForkPos.rowTwo h.forkPos

theorem InForkIter.ex (n : ℕ) : ∀ k : ℕ, Ex rows (InForkIter rows n k)
  | 0 => ForkPos.ex n
  | k + 1 => by
    have hinner : Ex rows (fun c b => ∃ b', (∃ c', c < c' ∧ InForkIter rows n k c' b') ∧ b' < b) :=
      (Ex.lt.comp (InForkIter.ex n k) (fun _ _ h => h.lt.le)).comp Ex.lt (fun _ _ h => h.le)
    have hcomb := Ex.and (ForkPos.ex n) hinner
    obtain ⟨m, p, hps, hp⟩ := hcomb
    refine ⟨m, p, hps, fun c b => ?_⟩
    rw [← hp c b]
    constructor
    · rintro ⟨hf, c', b', hcc', hI, hb'b⟩
      exact ⟨hf, b', ⟨c', hcc', hI⟩, hb'b⟩
    · rintro ⟨hf, b', ⟨c', hcc', hI⟩, hb'b⟩
      exact ⟨hf, c', b', hcc', hI, hb'b⟩

/-- Extended Veblen terms with `0`, `φ(n, a) + r`, and nested `(n + 1)`-fork generators
`φ(n + 1, k) + r`. -/
inductive ETm where
  | nil
  | veb (n : ℕ) (a r : ETm)
  | inFork (n : ℕ) (k : ℕ) (r : ETm)

/-- Cover predicate for `ETm` in `(u, y]`. -/
def CovE (rows : Rows) : ETm → Ord → Ord → Prop
  | .nil => fun u y => u ≤ y
  | .veb 0 a r => fun u y =>
      ∃ z, (∃ x, u < x ∧ (CovE rows a x z ∧ rows 1 x z)) ∧ CovE rows r z y
  | .veb (k + 1) a r => fun u y =>
      ∃ e, (∃ c, u < c ∧ ((∃ b, ForkPos rows k c b ∧ CovE rows a b e) ∧ rows 1 c e)) ∧
        CovE rows r e y
  | .inFork n k r => fun u y =>
      ∃ b, (∃ c, u < c ∧ InForkIter rows n k c b) ∧ CovE rows r b y

/-- A `(k + 1)`-fork pattern `(c, e)` carrying `CovE rows a` above its top `b`. -/
def PatPosE (rows : Rows) (k : ℕ) (a : ETm) (c e : Ord) : Prop :=
  (∃ b, ForkPos rows k c b ∧ CovE rows a b e) ∧ rows 1 c e

theorem CovE.le : ∀ {t : ETm} {u y : Ord}, CovE rows t u y → u ≤ y
  | .nil, _, _, h => h
  | .veb 0 _ _, _, _, ⟨_, ⟨_, h1, h2, _⟩, h3⟩ => (h1.le.trans (CovE.le h2)).trans (CovE.le h3)
  | .veb (_ + 1) _ _, _, _, ⟨_, ⟨_, h1, ⟨⟨_, hf, h3⟩, _⟩⟩, h4⟩ =>
      ((h1.le.trans (ForkPos.lt hf).le).trans (CovE.le h3)).trans (CovE.le h4)
  | .inFork _ _ _, _, _, ⟨_, ⟨_, h1, hI⟩, h3⟩ =>
      (h1.le.trans hI.lt.le).trans (CovE.le h3)

theorem PatPosE.lt {k : ℕ} {a : ETm} {c e : Ord} : PatPosE rows k a c e → c < e
  | ⟨⟨_, hf, hC⟩, _⟩ => (ForkPos.lt hf).trans_le hC.le

theorem CovE.ex : ∀ t : ETm, Ex rows (CovE rows t)
  | .nil => Ex.le
  | .veb 0 a r =>
      (Ex.lt.comp ((CovE.ex a).guard (by decide)) (fun _ _ h => h.1.le)).comp
        (CovE.ex r) (fun _ _ h => h.le)
  | .veb (k + 1) a r =>
      (Ex.lt.comp (((ForkPos.ex k).comp (CovE.ex a) (fun _ _ h => h.le)).guard (by decide))
        (fun _ _ h => (PatPosE.lt h).le)).comp
        (CovE.ex r) (fun _ _ h => h.le)
  | .inFork n k r =>
      (Ex.lt.comp (InForkIter.ex n k) (fun _ _ h => h.lt.le)).comp
        (CovE.ex r) (fun _ _ h => h.le)

theorem PatPosE.ex (k : ℕ) (a : ETm) : Ex rows (PatPosE rows k a) :=
  ((ForkPos.ex k).comp (CovE.ex a) (fun _ _ h => h.le)).guard (by decide)

/-- Ordinal value of an `ETm` term. -/
noncomputable def valE : ETm → Ord
  | .nil => 0
  | .veb n a r => veblen (n : Ord) (valE a) + valE r
  | .inFork n k r => veblen ((n + 1 : ℕ) : Ord) (k : Ord) + valE r

/-- `m` consecutive copies of `.veb 0 c .nil` (`ω^(valE c) * m`). -/
def repE (c : ETm) : ℕ → ETm
  | 0 => .nil
  | m + 1 => .veb 0 c (repE c m)

theorem valE_repE (c : ETm) : ∀ m : ℕ, valE (repE c m) = ω ^ valE c * (m : Ord)
  | 0 => by simp [repE, valE]
  | m + 1 => by
    rw [repE, valE, Nat.cast_zero, veblen_zero_apply, valE_repE c m,
      RnSigmaOmegaOmega.natCast_succ_eq, mul_add, mul_one]

/-- `m`-fold iteration of `φ(k, ·)` starting at `s`. -/
def iterVebE (k : ℕ) (s : ETm) : ℕ → ETm
  | 0 => s
  | m + 1 => .veb k (iterVebE k s m) .nil

theorem valE_iterVebE (k : ℕ) (s : ETm) :
    ∀ m : ℕ, valE (iterVebE k s m) = (veblen (k : Ord))^[m] (valE s)
  | 0 => rfl
  | m + 1 => by
    rw [iterVebE, valE, valE_iterVebE k s m, Function.iterate_succ_apply']
    simp [valE]

theorem wrap_reflect_E (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : ETm}
    (hxy : rows 1 x y) (hz : z < y) (hC : CovE rows c x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (CovE rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (CovE rows c x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((CovE.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu
    ⟨z, hz, x, hu, hC, rowOne_between hR (by decide) hC.le hz.le hxy⟩

theorem repE_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : ETm}
    (hxy : rows 1 x y) (hz : z < y) (hC : CovE rows c x z) :
    ∀ m : ℕ, ∀ u < x, ∃ y' < x, CovE rows (repE c m) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | m + 1, u, hu => by
    obtain ⟨z', hz', hx'⟩ := wrap_reflect_E hR hxy hz hC hu
    obtain ⟨y', hy', h⟩ := repE_cofinal hR hxy hz hC m z' hz'
    exact ⟨y', hy', z', hx', h⟩

theorem covE_add_one_of_isSuccLimit (hR : presents (· ≤ 2) false rows) {c : Ord}
    (hlim : Order.IsSuccLimit c) {z : Ord} (hz : z < c) :
    ∃ y < c, CovE rows (.veb 0 .nil .nil) z y :=
  ⟨Order.succ z, hlim.succ_lt hz, Order.succ z,
    ⟨Order.succ z, Order.lt_succ z, le_rfl, rowOne_refl hR _⟩, le_rfl⟩

/-- Uniform fork iteration lemma for `ETm`. -/
theorem fork_iter_cofinal_E (hR : presents (· ≤ 2) false rows) {k : ℕ} {c b : Ord}
    (hf : ForkPos rows k c b) {s : ETm}
    (hs : (∀ u < c, ∃ y < c, CovE rows s u y) ∧ (∀ u < b, ∃ y < b, CovE rows s u y)) :
    ∀ m : ℕ, (∀ u < c, ∃ y < c, CovE rows (iterVebE k s m) u y) ∧
      (∀ u < b, ∃ y < b, CovE rows (iterVebE k s m) u y)
  | 0 => hs
  | m + 1 => by
    have ih := fork_iter_cofinal_E hR hf hs m
    have h2 : rows 2 c b := ForkPos.rowTwo hf
    have h1 : rows 1 c b := rowOne_of_rowTwo hR h2
    have hcb : c < b := ForkPos.lt hf
    cases k with
    | zero =>
      have hc : ∀ u < c, ∃ y < c, CovE rows (iterVebE 0 s (m + 1)) u y := by
        intro u hu
        obtain ⟨z, hz, hCz⟩ := ih.2 c hcb
        have hcz : rows 1 c z := rowOne_between hR (by decide) hCz.le hz.le h1
        have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (CovE rows (iterVebE 0 s m) x z ∧ rows 1 x z)) :=
          Ex.lt.comp ((CovE.ex (iterVebE 0 s m)).guard (by decide)) (fun _ _ h => h.1.le)
        obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hCz, hcz⟩
        exact ⟨z', hz', z', hx', le_rfl⟩
      exact ⟨hc, (CovE.ex _).lift hR h2 hc⟩
    | succ j =>
      obtain ⟨⟨b', hfj, hb'b⟩, _⟩ := hf
      have hc : ∀ u < c, ∃ y < c, CovE rows (iterVebE (j + 1) s (m + 1)) u y := by
        intro u hu
        obtain ⟨z, hz, hCz⟩ := ih.2 b' hb'b
        have hcz : rows 1 c z :=
          rowOne_between hR (by decide) ((ForkPos.lt hfj).le.trans hCz.le) hz.le h1
        have hP : PatPosE rows j (iterVebE (j + 1) s m) c z := ⟨⟨b', hfj, hCz⟩, hcz⟩
        have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ PatPosE rows j (iterVebE (j + 1) s m) x z) :=
          Ex.lt.comp (PatPosE.ex j (iterVebE (j + 1) s m)) (fun _ _ h => h.lt.le)
        obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hP⟩
        exact ⟨z', hz', z', hx', le_rfl⟩
      exact ⟨hc, (CovE.ex _).lift hR h2 hc⟩

/-- **Domination for `ETm` (by structural induction on `ETm`).**
If `t` is covered in `(u, y]` and `β < valE t`, some `s : ETm` with `β ≤ valE s < valE t`
is covered in `(u, z]` for some `z < y`. -/
theorem domE (hR : presents (· ≤ 2) false rows) : ∀ (t : ETm) (u y : Ord), CovE rows t u y →
    ∀ β < valE t, ∃ s z, β ≤ valE s ∧ valE s < valE t ∧ z < y ∧ CovE rows s u z := by
  intro t
  induction t with
  | nil => intro u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
  | veb n a r iha ihr =>
    cases n with
    | zero =>
      rintro u y ⟨z₁, ⟨x, hux, hCa, hx⟩, hCr⟩ β hβ
      rw [valE, Nat.cast_zero, veblen_zero_apply] at hβ ⊢
      have hwa : ω ^ valE a ≤ ω ^ valE a + valE r := le_self_add
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · rcases eq_or_ne (valE a) 0 with h0 | h0
        · rw [h0, opow_zero] at h
          obtain rfl : β = 0 := Order.lt_one_iff.1 h
          refine ⟨.nil, u, le_rfl, ?_, hux.trans_le (hCa.le.trans hCr.le), le_rfl⟩
          exact (opow_pos _ omega0_pos).trans_le hwa
        · obtain ⟨γ, hγ, m, hm⟩ := (lt_omega0_opow h0).1 h
          obtain ⟨c, z, hγc, hca, hz, hCc⟩ := iha x z₁ hCa γ hγ
          obtain ⟨y', hy', hrep⟩ := repE_cofinal hR hx hz hCc m u hux
          refine ⟨repE c m, y', ?_, ?_, hy'.trans_le (hCa.le.trans hCr.le), hrep⟩
          · rw [valE_repE]
            exact hm.le.trans (mul_le_mul' (opow_le_opow_right omega0_pos hγc) le_rfl)
          · rw [valE_repE]
            exact (opow_mul_lt_opow (natCast_lt_omega0 m) hca).trans_le hwa
      · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr z₁ y hCr β' hβ'
        refine ⟨.veb 0 a s, z, ?_, ?_, hz, z₁, ⟨x, hux, hCa, hx⟩, hCs⟩
        · rw [valE, Nat.cast_zero, veblen_zero_apply]; exact add_le_add le_rfl hs1
        · rw [valE, Nat.cast_zero, veblen_zero_apply]; exact (add_lt_add_iff_left _).2 hs2
    | succ k =>
      rintro u y ⟨e, ⟨c, huc, hP⟩, hCr⟩ β hβ
      rw [valE, Nat.cast_succ] at hβ ⊢
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · obtain ⟨⟨b, hf, hCa⟩, h1⟩ := hP
        have hcb : c < b := ForkPos.lt hf
        have h2 : rows 2 c b := ForkPos.rowTwo hf
        have hlimc : Order.IsSuccLimit c :=
          Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
        rcases veblen_succ_split (k : Ord) (valE a) β h with h0 | ⟨ν, hν, hb⟩
        · rw [veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
          obtain ⟨m, hm⟩ := h0
          have hnil : (∀ w < c, ∃ z < c, CovE rows .nil w z) ∧
              (∀ w < b, ∃ z < b, CovE rows .nil w z) :=
            ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E hR hf hnil m).1 u huc
          refine ⟨iterVebE k .nil m, z, by rw [valE_iterVebE, valE]; exact hm.le, ?_,
            hzc.trans ((hcb.trans_le hCa.le).trans_le hCr.le), hCz⟩
          rw [valE_iterVebE, valE]
          exact (iterate_veblen_lt (veblen_pos (o := (k : Ord) + 1) (a := valE a)) m).trans_le
            le_self_add
        · obtain ⟨s₀, z₀, hνs, hsa, hz₀, hCs₀⟩ := iha b e hCa ν hν
          have h1z₀ : rows 1 c z₀ :=
            rowOne_between hR (by decide) (hcb.le.trans hCs₀.le) hz₀.le h1
          have hPs₀ : PatPosE rows k s₀ c z₀ := ⟨⟨b, hf, hCs₀⟩, h1z₀⟩
          have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPosE rows k s₀ x z) :=
            Ex.lt.comp (PatPosE.ex k s₀) (fun _ _ h => h.lt.le)
          let sb : ETm := .veb (k + 1) s₀ (.veb 0 .nil .nil)
          have hsb_val : valE sb = Order.succ (veblen ((k : Ord) + 1) (valE s₀)) := by
            simp [sb, valE, Nat.cast_succ, Order.succ_eq_add_one]
          have hsb_c : ∀ w < c, ∃ z < c, CovE rows sb w z := by
            intro w hw
            obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨z₀, hz₀, c, hw, hPs₀⟩
            obtain ⟨z₂, hz₂, hC1⟩ := covE_add_one_of_isSuccLimit hR hlimc hz₁
            exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
          have hsb_cof : (∀ w < c, ∃ z < c, CovE rows sb w z) ∧
              (∀ w < b, ∃ z < b, CovE rows sb w z) :=
            ⟨hsb_c, (CovE.ex sb).lift hR h2 hsb_c⟩
          have hb' : β < veblen ((k : Ord) + 1) (Order.succ (valE s₀)) :=
            hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
          rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
          obtain ⟨m, hm⟩ := hb'
          rw [← veblen_add_one] at hm
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E hR hf hsb_cof m).1 u huc
          refine ⟨iterVebE k sb m, z, by rw [valE_iterVebE, hsb_val]; exact hm.le, ?_,
            hzc.trans ((hcb.trans_le hCa.le).trans_le hCr.le), hCz⟩
          rw [valE_iterVebE, hsb_val]
          have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
          have hlt0 : Order.succ (veblen ((k : Ord) + 1) (valE s₀)) <
              veblen ((k : Ord) + 1) (valE a) :=
            succ_lt_veblen_of_pos hpos (veblen_lt_veblen_iff_right.2 hsa)
          exact (iterate_veblen_lt hlt0 m).trans_le le_self_add
      · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
        refine ⟨.veb (k + 1) a s, z, ?_, ?_, hz, e, ⟨c, huc, hP⟩, hCs⟩
        · rw [valE, Nat.cast_succ]; exact add_le_add le_rfl hs1
        · rw [valE, Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hs2
  | inFork n k r ihr =>
    rintro u y ⟨b, ⟨c, huc, hI⟩, hCr⟩ β hβ
    rw [valE] at hβ ⊢
    rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
    · have hf : ForkPos rows n c b := hI.forkPos
      have hcb : c < b := ForkPos.lt hf
      have h2 : rows 2 c b := ForkPos.rowTwo hf
      have h1 : rows 1 c b := rowOne_of_rowTwo hR h2
      have hlimc : Order.IsSuccLimit c :=
        Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
      cases k with
      | zero =>
        rw [Nat.cast_zero, Nat.cast_succ, veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h
        obtain ⟨m, hm⟩ := h
        have hnil : (∀ w < c, ∃ z < c, CovE rows .nil w z) ∧
            (∀ w < b, ∃ z < b, CovE rows .nil w z) :=
          ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
        obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E hR hf hnil m).1 u huc
        refine ⟨iterVebE n .nil m, z, by rw [valE_iterVebE, valE]; exact hm.le, ?_,
          hzc.trans (hcb.trans_le hCr.le), hCz⟩
        rw [valE_iterVebE, valE, Nat.cast_succ]
        exact (iterate_veblen_lt (veblen_pos (o := (n : Ord) + 1) (a := (0 : Ord))) m).trans_le
          le_self_add
      | succ k' =>
        obtain ⟨_, c', b', hcc', hI', hb'b⟩ := hI
        let sb : ETm := .inFork n k' (.veb 0 .nil .nil)
        have hsb_val : valE sb = Order.succ (veblen ((n + 1 : ℕ) : Ord) (k' : Ord)) := by
          simp [sb, valE, Order.succ_eq_add_one]
        have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ InForkIter rows n k' x z) :=
          Ex.lt.comp (InForkIter.ex n k') (fun _ _ h => h.lt.le)
        have hsb_c : ∀ w < c, ∃ z < c, CovE rows sb w z := by
          intro w hw
          obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨b', hb'b, c', hw.trans hcc', hI'⟩
          obtain ⟨z₂, hz₂, hC1⟩ := covE_add_one_of_isSuccLimit hR hlimc hz₁
          exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
        have hsb_cof : (∀ w < c, ∃ z < c, CovE rows sb w z) ∧
            (∀ w < b, ∃ z < b, CovE rows sb w z) :=
          ⟨hsb_c, (CovE.ex sb).lift hR h2 hsb_c⟩
        have hb' : β < veblen ((n : Ord) + 1) (Order.succ (k' : Ord)) := by
          rw [Order.succ_eq_add_one]
          simpa only [Nat.cast_succ] using h
        rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
        obtain ⟨m, hm⟩ := hb'
        rw [← veblen_add_one] at hm
        obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E hR hf hsb_cof m).1 u huc
        refine ⟨iterVebE n sb m, z, ?_, ?_, hzc.trans (hcb.trans_le hCr.le), hCz⟩
        · rw [valE_iterVebE, hsb_val]
          simpa only [Nat.cast_succ] using hm.le
        · rw [valE_iterVebE, hsb_val, Nat.cast_succ]
          have hpos : (0 : Ord) < (n : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
          have hlt0 : Order.succ (veblen ((n : Ord) + 1) (k' : Ord)) <
              veblen ((n : Ord) + 1) ((k' + 1 : ℕ) : Ord) :=
            succ_lt_veblen_of_pos hpos (veblen_lt_veblen_iff_right.2
              (by rw [Nat.cast_succ]; exact lt_add_one _))
          simpa only [Nat.cast_succ] using (iterate_veblen_lt hlt0 m).trans_le le_self_add
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr b y hCr β' hβ'
      refine ⟨.inFork n k s, z, ?_, ?_, hz, b, ⟨c, huc, hI⟩, hCs⟩
      · rw [valE]; exact add_le_add le_rfl hs1
      · rw [valE]; exact (add_lt_add_iff_left _).2 hs2

/-- **General rank lemma for `ETm`**: `rows 1 x y → CovE rows t x y → ω ^ valE t ∣ x`. -/
theorem rankE (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : ETm, valE t = v →
    ∀ x y, rows 1 x y → CovE rows t x y → ω ^ v ∣ x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := domE hR t x y hC β (by rw [ht]; exact hβ)
    obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect_E hR hxy hz hCs hu
    exact ⟨x', hux, hCx.le.trans_lt hz', (opow_dvd_opow ω hs1).trans
      (IH (valE s) (ht ▸ hs2) s rfl x' z' hx hCx)⟩

theorem patPosE_dominate_at_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : ETm}
    {c e : Ord} (hP : PatPosE rows k a c e) {β : Ord}
    (hβ : β < veblen ((k : Ord) + 1) (valE a)) :
    ∃ b, ForkPos rows k c b ∧ ∃ s : ETm, β ≤ valE s ∧ ∃ z₂ < b, CovE rows s c z₂ := by
  obtain ⟨⟨b, hf, hCa⟩, h1⟩ := hP
  have hcb : c < b := ForkPos.lt hf
  have h2 : rows 2 c b := ForkPos.rowTwo hf
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
  refine ⟨b, hf, ?_⟩
  rcases veblen_succ_split (k : Ord) (valE a) β hβ with h0 | ⟨ν, hν, hb⟩
  · rw [veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hnil : (∀ w < c, ∃ z < c, CovE rows .nil w z) ∧
        (∀ w < b, ∃ z < b, CovE rows .nil w z) :=
      ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
    obtain ⟨z₂, hz₂, hCz₂⟩ := (fork_iter_cofinal_E hR hf hnil m).2 c hcb
    exact ⟨iterVebE k .nil m, by rw [valE_iterVebE, valE]; exact hm.le, z₂, hz₂, hCz₂⟩
  · obtain ⟨s₀, z₀, hνs, -, hz₀, hCs₀⟩ := domE hR a b e hCa ν hν
    have h1z₀ : rows 1 c z₀ :=
      rowOne_between hR (by decide) (hcb.le.trans hCs₀.le) hz₀.le h1
    have hPs₀ : PatPosE rows k s₀ c z₀ := ⟨⟨b, hf, hCs₀⟩, h1z₀⟩
    have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPosE rows k s₀ x z) :=
      Ex.lt.comp (PatPosE.ex k s₀) (fun _ _ h => h.lt.le)
    let sb : ETm := .veb (k + 1) s₀ (.veb 0 .nil .nil)
    have hsb_val : valE sb = Order.succ (veblen ((k : Ord) + 1) (valE s₀)) := by
      simp [sb, valE, Nat.cast_succ, Order.succ_eq_add_one]
    have hsb_c : ∀ w < c, ∃ z < c, CovE rows sb w z := by
      intro w hw
      obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨z₀, hz₀, c, hw, hPs₀⟩
      obtain ⟨z₂, hz₂, hC1⟩ := covE_add_one_of_isSuccLimit hR hlimc hz₁
      exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
    have hsb_cof : (∀ w < c, ∃ z < c, CovE rows sb w z) ∧
        (∀ w < b, ∃ z < b, CovE rows sb w z) :=
      ⟨hsb_c, (CovE.ex sb).lift hR h2 hsb_c⟩
    have hb' : β < veblen ((k : Ord) + 1) (Order.succ (valE s₀)) :=
      hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
    rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
    obtain ⟨m, hm⟩ := hb'
    rw [← veblen_add_one] at hm
    obtain ⟨z₂, hz₂, hCz₂⟩ := (fork_iter_cofinal_E hR hf hsb_cof m).2 c hcb
    exact ⟨iterVebE k sb m, by rw [valE_iterVebE, hsb_val]; exact hm.le, z₂, hz₂, hCz₂⟩

/-- `PatPosE rows k a c e → veblen (k + 1) (valE a) ∣ c`. -/
theorem veblen_dvd_source_E (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : ETm} {c e : Ord}
    (hP : PatPosE rows k a c e) : veblen ((k : Ord) + 1) (valE a) ∣ c := by
  have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
  rw [← opow_veblen_of_pos hpos (valE a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨b, hf, s, hβs, z₂, hz₂, hCz₂⟩ := patPosE_dominate_at_source hR hP hβ
  have h1' := rowOne_of_rowTwo hR (ForkPos.rowTwo hf)
  obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect_E hR h1' hz₂ hCz₂ hu
  exact ⟨x', hux, hCx.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rankE hR (valE s) s rfl x' z' hx hCx)⟩

/-- `PatPosE rows k a c e → veblen (k + 1) (valE a) ≤ c`. -/
theorem veblen_le_source_E (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : ETm} {c e : Ord}
    (hP : PatPosE rows k a c e) : veblen ((k : Ord) + 1) (valE a) ≤ c := by
  have ⟨⟨b, hf, _⟩, _⟩ := hP
  have hne : c ≠ 0 :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
      (ForkPos.lt hf) (ForkPos.rowTwo hf)).bot_lt.ne'
  exact Ordinal.le_of_dvd hne (veblen_dvd_source_E hR hP)

end NestedForkEngine

/-! ### Section 2: Shift Invariance & Existence of `InForkIter` at Every `φ(n + 1, k)` -/

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_isEps_nat (n : ℕ) (t : O) :
    IsEps (veblen ((n + 1 : ℕ) : O) t) :=
  (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) t)

private theorem omega_lt_forkBase_succ (n : ℕ) : (ω : O) < forkBase (n + 1) := by
  have h1 : (1 : O) < forkBase (n + 1) := one_lt_of_eps (veblen_isEps_nat (n + 1) 0)
  have heps : IsEps (forkBase (n + 1)) := veblen_isEps_nat (n + 1) 0
  calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
    _ < (ω : O) ^ forkBase (n + 1) := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
    _ = forkBase (n + 1) := heps

private theorem nat_lt_forkBase_succ (n k : ℕ) : (k : O) < forkBase (n + 1) :=
  (natCast_lt_omega0 k).trans (omega_lt_forkBase_succ n)

/-- Explicit `ForkPos R n c (c + a * (n + 1))` at `c = a * ω^(n + 1)` whenever `a < Γ₀`
is an epsilon with `ω^(n + 1) ≤ muVal R a`. -/
theorem forkPos_at_exact_power_block_explicit {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aΓ : a < Γ₀) (ep : IsEps a) (n : ℕ)
    (hge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R a) :
    let m : O := ((n + 1 : ℕ) : O)
    let c : O := a * (ω : O) ^ m
    ForkPos R n c (c + a * m) ∧ c + a * m ≤ lhVal a ∧ R 1 a c := by
  intro m c
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hbridge := all_eps_below_gamma0_bridge hR aΓ ep
  have ka : kappaVal R a = a := hbridge.1.trans hbridge.2.1
  have hsmall : muVal R a < a := hbridge.2.2.2.1
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have ma : m < a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self ep)
  let ξ : O := (ω : O) ^ m
  have hnu : nuVal R a ξ = c := by
    have h := nuVal_power_exact_of_small hR aA ep hsmall mp hge
    rwa [ka] at h
  have hN := nuVal_mem_nuSet hR a1 aA ai hge
  let y (i : Fin (n + 1)) : O := c + a * ((i.val + 1 : ℕ) : O)
  have ap : 0 < a := a1.pos
  have ym (i : Fin (n + 1)) : y i ≤ c + a * m := by
    apply add_le_add_right
    apply mul_le_mul_right
    change ((i.val + 1 : ℕ) : O) ≤ ((n + 1 : ℕ) : O)
    exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
  have hBL : ∀ i, y i ∈ blockJBar R a ξ := by
    intro i
    rcases hge.lt_or_eq with nt | e
    · have W := powerCap_below_base hR aA ep ma nt
      have I : powerWidthIdx R a m = m + 1 := mul_left_cancel₀ ap.ne' W
      have endp := nuWidth_endpoint hR aA ep nt
      rw [← powerWidthIdx_mul hR aA ep nt, I, hnu, ka] at endp
      unfold blockJBar
      rw [if_pos nt, hnu, ← endp]
      exact ⟨le_self_add, (ym i).trans_lt ((add_lt_add_iff_left _).2
        ((Ordinal.isNormal_mul_right ap).strictMono (lt_add_one m)))⟩
    · have H := terminal_cap_floor hR aA ep ma e
      unfold terminalCap at H
      have e' : muVal R a = ξ := e.symm
      rw [e, e'] at H
      have L := (chart_adjunction hR aA ep hN.1.2).2 H
      have V : c + a * m ≤ lhVal a := by
        change liftChart R a (nuVal R a ξ) (a * m) ≤ lhVal a at L
        rw [← add_zero (a * m), lift_mul_add ap, kappaVal_zero hR, add_zero, hnu, ka] at L
        exact L
      unfold blockJBar
      rw [if_neg (not_lt_of_ge e.ge), hnu]
      exact ⟨le_self_add, (ym i).trans V⟩
  have h0 : c < y ⟨0, Nat.succ_pos _⟩ := by
    simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using lt_add_of_pos_right c ap
  have hinc : ∀ i : Fin n, y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩ := fun i =>
    (add_lt_add_iff_left c).2 ((Ordinal.isNormal_mul_right ap).strictMono
      (by exact_mod_cast (show i.val + 1 < (i.val + 1) + 1 by omega)))
  have hrows : ∀ i, R 2 c (y i) := fun i => by
    rw [← hnu]
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hge).2
      ⟨hBL i, by rw [ka]; exact dvd_add (dvd_mul_right a ξ) (dvd_mul_right a _)⟩
  have hup : ∀ i, y i ≤ lhVal a := fun i =>
    ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ, hge, hBL i⟩).2
  have hF : ForkPos R n c (y ⟨n, Nat.lt_succ_self n⟩) := forkPos_of_vec y h0 hinc hrows
  have hy_top : y ⟨n, Nat.lt_succ_self n⟩ = c + a * m := rfl
  have h1ac : R 1 a c := by
    have hbase := (kappaVal_spec hR aA).2.1.1
    rw [ka] at hbase
    exact (laws hR).between hbase (Ordinal.le_mul_left a (opow_pos _ omega0_pos)) (hnu ▸ hN.1.2)
  exact ⟨hy_top ▸ hF, hy_top ▸ hup ⟨n, Nat.lt_succ_self n⟩, h1ac⟩

/-- `smallInterval_recurrence` preserves `ForkPos R n` strictly inside `(0, a)`. -/
theorem forkPos_shift {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (a1 : 1 < a) (aA : a < A) (ai : AddIndecomp a) (ka : kappaVal R a = a) (q : O) :
    ∀ {n : ℕ} {u y : O}, 0 < u → y < a → ForkPos R n u y →
      ForkPos R n (a * q + u) (a * q + y)
  | 0, u, y, hu, hy, ⟨huy, h2⟩ =>
    ⟨(add_lt_add_iff_left _).2 huy, by
      have h := (smallInterval_recurrence hR a1 aA ai q u y hu huy.le
        (hy.le.trans_eq ka.symm)).2.2 h2
      simpa only [ka] using h⟩
  | n + 1, u, y, hu, hy, ⟨⟨b', hf', hb'y⟩, h2⟩ =>
    ⟨⟨a * q + b', forkPos_shift hR a1 aA ai ka q hu (hb'y.trans hy) hf',
        (add_lt_add_iff_left _).2 hb'y⟩, by
      have h := (smallInterval_recurrence hR a1 aA ai q u y hu (ForkPos.lt hf' |>.trans hb'y).le
        (hy.le.trans_eq ka.symm)).2.2 h2
      simpa only [ka] using h⟩

/-- `smallInterval_recurrence` preserves `InForkIter R n k` strictly inside `(0, a)`. -/
theorem inForkIter_shift {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (a1 : 1 < a) (aA : a < A) (ai : AddIndecomp a) (ka : kappaVal R a = a) (q : O)
    {n : ℕ} :
    ∀ {k : ℕ} {u y : O}, 0 < u → y < a → InForkIter R n k u y →
      InForkIter R n k (a * q + u) (a * q + y)
  | 0, _, _, hu, hy, hf => forkPos_shift hR a1 aA ai ka q hu hy hf
  | _ + 1, _, _, hu, hy, ⟨hf, c', b', huc', hI', hb'y⟩ =>
    ⟨forkPos_shift hR a1 aA ai ka q hu hy hf,
      a * q + c', a * q + b',
      (add_lt_add_iff_left _).2 huc',
      inForkIter_shift hR a1 aA ai ka q (hu.trans huc') (hb'y.trans hy) hI',
      (add_lt_add_iff_left _).2 hb'y⟩

/-- **Existence of `InForkIter R n k` at every `φ(n + 1, k)` (`n, k : ℕ`)**:
at `p = φ(n + 1, k)`, there exist `0 < c₀ < b₀ ≤ lhVal p` satisfying `InForkIter R n k c₀ b₀`. -/
theorem exists_inForkIter_at_veblen_nat {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∀ k : ℕ, ∃ c₀ b₀ : O, 0 < c₀ ∧ InForkIter R n k c₀ b₀ ∧
      b₀ ≤ lhVal (veblen ((n + 1 : ℕ) : O) (k : O))
  | 0 => by
    let m : O := ((n + 1 : ℕ) : O)
    let p : O := veblen m 0
    have pΓ : p < Γ₀ := (veblen_lt_forkBase_succ n (nat_lt_forkBase_succ n 0)).trans
      (forkBase_lt_gamma0 (n + 1))
    have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have pE : IsEps p := veblen_isEps_nat n 0
    have hμp : (ω : O) ^ m ≤ muVal R p :=
      native_mu_ge_veblen_below_A hR m (by dsimp only [m]; exact_mod_cast Nat.succ_pos n) 0 pA
    obtain ⟨hf, hle, _⟩ := forkPos_at_exact_power_block_explicit hR pΓ pE n hμp
    have hc_pos : 0 < p * (ω : O) ^ m :=
      mul_pos (one_lt_of_eps pE).pos (opow_pos _ omega0_pos)
    exact ⟨p * (ω : O) ^ m, p * (ω : O) ^ m + p * m, hc_pos, hf, hle⟩
  | k + 1 => by
    let m : O := ((n + 1 : ℕ) : O)
    let pPrev : O := veblen m (k : O)
    let p : O := veblen m ((k + 1 : ℕ) : O)
    have hp_lt : pPrev < p :=
      veblen_right_strictMono m (by rw [Nat.cast_succ]; exact lt_add_one _)
    have pΓ : p < Γ₀ := (veblen_lt_forkBase_succ n (nat_lt_forkBase_succ n (k + 1))).trans
      (forkBase_lt_gamma0 (n + 1))
    have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have pE : IsEps p := veblen_isEps_nat n ((k + 1 : ℕ) : O)
    obtain ⟨p1, pi⟩ := admissible_epsilon pE
    have kp : kappaVal R p = p :=
      (all_eps_below_gamma0_bridge hR pΓ pE).1.trans (all_eps_below_gamma0_bridge hR pΓ pE).2.1
    have hμp : (ω : O) ^ m ≤ muVal R p :=
      native_mu_ge_veblen_below_A hR m (by dsimp only [m]; exact_mod_cast Nat.succ_pos n)
        ((k + 1 : ℕ) : O) pA
    obtain ⟨hf, hle, _⟩ := forkPos_at_exact_power_block_explicit hR pΓ pE n hμp
    obtain ⟨c₁, b₁, hc₁_pos, hI₁, hb₁_le⟩ := exists_inForkIter_at_veblen_nat hR n k
    have hb₁_lt_p : b₁ < p :=
      hb₁_le.trans_lt ((lhVal_lt_kappaVal_of_lt hR hp_lt pA).trans_eq kp)
    let c₀ : O := p * (ω : O) ^ m
    let b₀ : O := c₀ + p * m
    have hc₀_pos : 0 < c₀ := mul_pos p1.pos (opow_pos _ omega0_pos)
    have hI_shift : InForkIter R n k (c₀ + c₁) (c₀ + b₁) :=
      inForkIter_shift hR p1 pA pi kp ((ω : O) ^ m) hc₁_pos hb₁_lt_p hI₁
    have hc₀_lt : c₀ < c₀ + c₁ := lt_add_of_pos_right c₀ hc₁_pos
    have hb₁_lt_b₀ : c₀ + b₁ < b₀ := by
      have hp_le : p ≤ p * m := Ordinal.le_mul_left p (by dsimp only [m]; exact_mod_cast Nat.succ_pos n)
      exact (add_lt_add_iff_left c₀).2 (hb₁_lt_p.trans_le hp_le)
    exact ⟨c₀, b₀, hc₀_pos, ⟨hf, c₀ + c₁, c₀ + b₁, hc₀_lt, hI_shift, hb₁_lt_b₀⟩, hle⟩

/-! ### Section 3: Unconditional Gap `μ`-Bound Below `φ(n + 1, ω)` for Every `n ≥ 1` -/

/-- **Unconditional gap `μ`-bound across every finite successor interval `(φ(n + 1, k), φ(n + 1, k + 1))`**:
for every `n ≥ 1`, every `k : ℕ`, and every epsilon ordinal `a` with
`φ(n + 1, k) < a < φ(n + 1, k + 1)`, `muVal R a < ω ^ (n + 1)`. -/
theorem native_mu_lt_power_between_nat_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {a : O}
    (ha_lo : veblen ((n + 1 : ℕ) : O) (k : O) < a)
    (ha_hi : a < veblen ((n + 1 : ℕ) : O) ((k + 1 : ℕ) : O)) (ep : IsEps a) :
    muVal R a < (ω : O) ^ ((n + 1 : ℕ) : O) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Now `n = j + 1`, so `n + 1 = j + 2`.
  let m : O := ((j + 1 + 1 : ℕ) : O)
  have aΓ : a < Γ₀ :=
    (ha_hi.trans (veblen_lt_forkBase_succ (j + 1) (nat_lt_forkBase_succ (j + 1) (k + 1)))).trans
      (forkBase_lt_gamma0 (j + 2))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have ap : 0 < a := a1.pos
  have ka : kappaVal R a = a :=
    (all_eps_below_gamma0_bridge hR aΓ ep).1.trans (all_eps_below_gamma0_bridge hR aΓ ep).2.1
  by_contra! hge
  -- Step 1: exact fork `ForkPos R (j + 1) c b` at `c = a * ω ^ (j + 2)` with `R 1 a c`
  obtain ⟨hf, _, h1ac⟩ := forkPos_at_exact_power_block_explicit hR aΓ ep (j + 1) hge
  let c : O := a * (ω : O) ^ m
  let b : O := c + a * m
  -- Step 2: nested fork `InForkIter R (j + 1) k c₀ b₀` strictly inside `(0, a)`
  obtain ⟨c₀, b₀, hc₀_pos, hI₀, hb₀_le⟩ := exists_inForkIter_at_veblen_nat hR (j + 1) k
  have hb₀_lt_a : b₀ < a :=
    hb₀_le.trans_lt ((lhVal_lt_kappaVal_of_lt hR ha_lo aA).trans_eq ka)
  -- Step 3: `sb := .inFork (j + 1) k (.veb 0 .nil .nil)` has `valE sb = φ(j + 2, k) + 1`
  -- and is cofinally covered below `c` (by `inForkIter_shift`) and hence below `b`
  let sb : ETm := .inFork (j + 1) k (.veb 0 .nil .nil)
  have hsb_val : valE sb = veblen ((j + 1 + 1 : ℕ) : O) (k : O) + 1 := by
    simp [sb, valE, veblen_zero_apply]
  have hωm_lim : IsSuccLimit ((ω : O) ^ m) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (by dsimp only [m]; exact_mod_cast (Nat.succ_pos (j + 1)).ne')
  have hsb_c : ∀ w < c, ∃ z < c, CovE R sb w z := by
    intro w hw
    let q : O := w / a + 1
    have hw_lt_aq : w < a * q :=
      (Ordinal.lt_mul_iff_div_lt ap.ne').2 (lt_add_one (w / a))
    have hdiv_lt : w / a < (ω : O) ^ m :=
      (Ordinal.lt_mul_iff_div_lt ap.ne').1 hw
    have hq_lt : q < (ω : O) ^ m := hωm_lim.add_one_lt hdiv_lt
    have hq1_lt : q + 1 < (ω : O) ^ m := hωm_lim.add_one_lt hq_lt
    have hI' : InForkIter R (j + 1) k (a * q + c₀) (a * q + b₀) :=
      inForkIter_shift hR a1 aA ai ka q hc₀_pos hb₀_lt_a hI₀
    have ha_lim : IsSuccLimit a := NativeMuFirstLevel.eps_limit ep ap
    have hb'_lt_next : (a * q + b₀) + 1 < a * (q + 1) := by
      rw [add_assoc, mul_add_one a q]
      exact (add_lt_add_iff_left (a * q)).2 (ha_lim.add_one_lt hb₀_lt_a)
    have hz_lt_c : (a * q + b₀) + 1 < c :=
      hb'_lt_next.trans ((Ordinal.isNormal_mul_right ap).strictMono hq1_lt)
    have hwc' : w < a * q + c₀ := hw_lt_aq.trans (lt_add_of_pos_right _ hc₀_pos)
    have hC1 : CovE R (.veb 0 .nil .nil) (a * q + b₀) ((a * q + b₀) + 1) :=
      ⟨(a * q + b₀) + 1, ⟨(a * q + b₀) + 1, lt_add_one _, le_rfl, rowOne_refl hR _⟩, le_rfl⟩
    exact ⟨(a * q + b₀) + 1, hz_lt_c, a * q + b₀, ⟨a * q + c₀, hwc', hI'⟩, hC1⟩
  have hsb_b : ∀ w < b, ∃ z < b, CovE R sb w z :=
    (CovE.ex sb).lift hR (ForkPos.rowTwo hf) hsb_c
  -- Step 4: iterate via `fork_iter_cofinal_E`, reflect from `c` down to `a`, and read off `veblen_le_source_E`
  have hiter := fork_iter_cofinal_E hR hf ⟨hsb_c, hsb_b⟩
  have hbound : ∀ r : ℕ, (veblen ((j + 1 : ℕ) : O))^[r] (veblen ((j + 1 + 1 : ℕ) : O) (k : O) + 1) ≤ a := by
    intro r
    cases r with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact (NativeMuFirstLevel.eps_limit ep ap).add_one_lt ha_lo |>.le
    | succ r =>
      have h0c : (0 : O) < c := ap.trans_le (Ordinal.le_mul_left a (opow_pos _ omega0_pos))
      obtain ⟨z, hza, hCz⟩ :=
        (CovE.ex (iterVebE (j + 1) sb (r + 1))).reflect hR h1ac ap ((hiter (r + 1)).1 0 h0c)
      rcases hCz with ⟨e, ⟨x, _, hPat⟩, hez⟩
      have hle : veblen ((j : O) + 1) (valE (iterVebE (j + 1) sb r)) ≤ x :=
        veblen_le_source_E hR hPat
      have hx_lt_a : x < a := ((PatPosE.lt hPat).trans_le hez).trans hza
      rw [valE_iterVebE, hsb_val] at hle
      have hcast : ((j : O) + 1) = ((j + 1 : ℕ) : O) := by simp [Nat.cast_succ]
      rw [hcast, ← Function.iterate_succ_apply' (veblen ((j + 1 : ℕ) : O))] at hle
      exact hle.trans hx_lt_a.le
  -- Step 5: take supremum over `r : ℕ` to get `φ(j + 2, k + 1) ≤ a`, contradicting `ha_hi`
  have hvk1_le : veblen ((j + 1 + 1 : ℕ) : O) ((k + 1 : ℕ) : O) ≤ a := by
    have hcast : ((j + 1 + 1 : ℕ) : O) = ((j + 1 : ℕ) : O) + 1 := by simp [Nat.cast_succ]
    have hcast_k : ((k + 1 : ℕ) : O) = Order.succ (k : O) := by
      rw [Nat.cast_succ, Order.succ_eq_add_one]
    rw [hcast, hcast_k, veblen_add_one, deriv_succ]
    refine Ordinal.nfp_le_iff.2 fun r => ?_
    have h0 : deriv (veblen ((j + 1 : ℕ) : O)) (k : O) = veblen ((j + 1 + 1 : ℕ) : O) (k : O) := by
      rw [← veblen_add_one, ← hcast]
    rw [h0, Order.succ_eq_add_one]
    exact hbound r
  exact ha_hi.not_ge hvk1_le

private theorem exists_nat_bracket_of_lt_veblen_omega (n : ℕ) {β : O}
    (hge : forkBase n ≤ β) (hhi : β < veblen ((n + 1 : ℕ) : O) ω) :
    ∃ k : ℕ, veblen ((n + 1 : ℕ) : O) (k : O) ≤ β ∧
      β < veblen ((n + 1 : ℕ) : O) ((k + 1 : ℕ) : O) := by
  have hex : ∃ k : ℕ, β < veblen ((n + 1 : ℕ) : O) (k : O) := by
    rw [(isNormal_veblen ((n + 1 : ℕ) : O)).apply_of_isSuccLimit isSuccLimit_omega0,
      Ordinal.lt_iSup_iff] at hhi
    obtain ⟨⟨x, hx⟩, hbx⟩ := hhi
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hx
    exact ⟨k, hbx⟩
  let m := Nat.find hex
  have hm : β < veblen ((n + 1 : ℕ) : O) (m : O) := Nat.find_spec hex
  cases hm0 : m with
  | zero =>
    rw [hm0, Nat.cast_zero] at hm
    exact absurd hge hm.not_ge
  | succ k =>
    have hmin : ¬ (β < veblen ((n + 1 : ℕ) : O) (k : O)) :=
      Nat.find_min hex (by omega)
    exact ⟨k, not_lt.1 hmin, hm0 ▸ hm⟩

/-- **Unconditional `GapMuBound R n (φ(n + 1, ω))` for EVERY `n ≥ 1`**:
no epsilon ordinal `< φ(n + 1, ω)` outside `Set.range (veblen (n + 1))` attains
`muVal R β = ω ^ (n + 1)`. -/
theorem gapMuBound_at_veblen_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    GapMuBound R n (veblen ((n + 1 : ℕ) : O) ω) := by
  intro β hβ ep hμ
  rcases lt_or_ge β (forkBase n) with hlt | hge
  · exact absurd hμ (native_mu_lt_power_below_forkBase hR ep n hlt).ne
  · obtain ⟨k, hlo, hhi⟩ := exists_nat_bracket_of_lt_veblen_omega n hge hβ
    rcases hlo.eq_or_lt with rfl | hstrict
    · exact ⟨(k : O), rfl⟩
    · exact absurd hμ (native_mu_lt_power_between_nat_succ hR n hn k hstrict hhi ep).ne

/-- Unconditional `GapMuBound R n (φ(n + 1, k))` for every `n ≥ 1` and `k : ℕ`. -/
theorem gapMuBound_at_veblen_nat {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    GapMuBound R n (veblen ((n + 1 : ℕ) : O) (k : O)) :=
  fun β hβ => gapMuBound_at_veblen_omega hR n hn β
    (hβ.trans (veblen_right_strictMono _ (natCast_lt_omega0 k)))

/-! ### Section 4: Unconditional Full 5-Way Agreement at Every `φ(n + 1, k)` and `φ(n + 1, ω)` -/

/-- **Unconditional full 5-way agreement at every `φ(n + 1, k)` (`n ≥ 1`, `k : ℕ`)**:
exact `κ`, `μ`, full `ν`, `ExactWall`, exact native wall `lhVal a = a * ω^(n+1) + a * (n+1)`,
exact terminal `lh2`, and `WilkenLocation.Agreement R a`. -/
theorem finite_band_nat_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m (k : O)
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω : O) ^ m + a * m ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    Agreement R a := by
  dsimp only
  cases k with
  | zero =>
    have hlog0 : logend (0 : O) = 0 := Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl)
    have hLog : ExactWall (logend (0 : O)) := by
      rw [hlog0]; exact WilkenLocation.zero_wall
    have hGap := gapMuBound_at_veblen_nat hR n hn 0
    have h0lt : (0 : O) < forkBase (n + 1) := nat_lt_forkBase_succ n 0
    have hF := finite_band_full_agreement_of_gapMu hR n h0lt hGap hLog
    have hlh := finite_band_native_wall_exact_of_gapMu hR n 0 h0lt hGap
    dsimp only at hlh
    rw [hlog0, lhVal_zero, add_zero] at hlh
    simpa only [Nat.cast_zero] using ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hlh, hF.2.2.2.2.1, hF.2.2.2.2.2⟩
  | succ s =>
    have hs1 : (s : O) + 1 < forkBase (n + 1) := by
      rw [← Nat.cast_succ]; exact nat_lt_forkBase_succ n (s + 1)
    have hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) ((s : O) + 1)) := by
      rw [← Nat.cast_succ]; exact gapMuBound_at_veblen_nat hR n hn (s + 1)
    have hF := finite_band_succ_full_agreement_of_gapMu hR n hs1 hGap
    simpa only [Nat.cast_succ] using hF

/-- **Unconditional full 5-way agreement and exact `+ 1` native wall at every `φ(n + 1, ω)` (`n ≥ 1`)**:
closes the `+ 1` native wall upper bound at every `φ(n + 1, ω)` across all finite Veblen levels:
`lhVal (φ(n + 1, ω)) = φ(n + 1, ω) * ω^(n + 1) + φ(n + 1, ω) * (n + 1) + 1`,
together with exact `κ`, `μ`, full `ν`, `ExactWall`, exact `lh2`, and `WilkenLocation.Agreement`. -/
theorem finite_band_omega_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m ω
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω : O) ^ m + a * m + 1 ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    Agreement R a := by
  dsimp only
  have hωlt : (ω : O) < forkBase (n + 1) := omega_lt_forkBase_succ n
  have hGap := gapMuBound_at_veblen_omega hR n hn
  have hlogω : logend (ω : O) = 1 := by
    have hsp : IsLastSplit 0 (ω : O) (ω : O) :=
      ⟨(zero_add ω).symm, by simpa only [opow_one] using isPrincipal_add_omega0_opow 1,
        omega0_ne_zero, dvd_zero _⟩
    have hop : (ω : O) ^ logend (ω : O) = (ω : O) ^ (1 : O) := by
      rw [opow_logend omega0_ne_zero, lastSplit_eq hsp, opow_one]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective hop
  have h1lt : (1 : O) < veblen 2 0 := one_lt_of_eps (veblen_isEps_nat 1 0)
  have hLog : ExactWall (logend (ω : O)) := by
    rw [hlogω]
    exact (WilkenBridgeFirstBandNativeWalls.below_phi_two_unconditional hR 1 h1lt).2
  have hF := finite_band_full_agreement_of_gapMu hR n hωlt hGap hLog
  have hlh := finite_band_native_wall_exact_of_gapMu hR n ω hωlt hGap
  dsimp only at hlh
  have hlh1 : lhVal (1 : O) = 1 := by
    have h1A : (1 : O) < A :=
      (one_lt_of_eps (veblen_isEps_nat 1 0)).trans
        ((forkBase_lt_gamma0 1).trans RnGammaZero.gamma0_lt_canonicalAnswer)
    have h := WilkenBridgeFirstBandNativeWalls.lhVal_succ_eq hR (j := 0) (by simpa using h1A)
    simpa [lhVal_zero] using h
  rw [hlogω, hlh1] at hlh
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hlh, hF.2.2.2.2.1, hF.2.2.2.2.2⟩

/-! ### Section 5: Exact `κ`/`μ`/`ν` Agreement Across All Non-`φ(2, ·)` Epsilons Below `φ(2, ω)` -/

/-- **Unconditional exact `κ`/`μ`/`ν` agreement across every non-`φ(2, ·)` epsilon `< φ(2, ω)`**:
for every epsilon ordinal `a < φ(2, ω)` outside `Set.range (veblen 2)`,
`kappaVal R a = fixedOps.kappa [] a = a`, `muVal R a = ω = muBase 1 a`, and
`∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ`. -/
theorem below_phi_two_omega_nonfixed_mu_eq_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ha : a < veblen 2 ω) (ep : IsEps a) (hnf : a ∉ Set.range (veblen 2)) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = ω ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ) := by
  have ha_lt_fb : a < forkBase 2 :=
    ha.trans (veblen_lt_forkBase_succ 1 (omega_lt_forkBase_succ 1))
  have aΓ : a < Γ₀ := ha_lt_fb.trans (forkBase_lt_gamma0 2)
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have hbridge := all_eps_below_gamma0_bridge hR aΓ ep
  have hμ_ge : (ω : O) ≤ muVal R a := omega0_le_muVal hR aA ep
  have hμ_lt : muVal R a < (ω : O) ^ (2 : O) := by
    have hμ_lt3 : muVal R a < (ω : O) ^ ((2 + 1 : ℕ) : O) :=
      native_mu_lt_power_below_forkBase hR ep 2 ha_lt_fb
    -- First show `muVal R a ≠ ω ^ 2` by `gapMuBound_at_veblen_omega`, and `muVal R a ≤ ω ^ 2`
    rcases lt_or_ge a (forkBase 1) with hlt | hge
    · simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using
        native_mu_lt_power_below_forkBase hR ep 1 hlt
    · obtain ⟨k, hlo, hhi⟩ := exists_nat_bracket_of_lt_veblen_omega 1 hge
        (by simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using ha)
      rcases hlo.eq_or_lt with rfl | hstrict
      · exact absurd ⟨(k : O), by simp⟩ hnf
      · simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using
          native_mu_lt_power_between_nat_succ hR 1 le_rfl k hstrict hhi ep
  obtain ⟨η, ηp, hη⟩ := muVal_exists_opow hR aA ep
  have hη_ge : (1 : O) ≤ η := Order.one_le_iff_pos.2 ηp
  have hη_lt : η < 2 := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_lt)
  have hη_eq : η = 1 := le_antisymm
    (Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using hη_lt)) hη_ge
  have hμ_eq : muVal R a = ω := by rw [hη, hη_eq, opow_one]
  have hμW_le : muBase 1 a ≤ ω := hμ_eq ▸ hbridge.2.2.1
  have hμW_ge : (ω : O) ≤ muBase 1 a := by
    obtain ⟨γ, _, gp, _, _, hμW, _, _⟩ := all_eps_below_gamma0_repaired_global_wall aΓ ep
    rw [hμW]
    simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 gp)
  have hμW_eq : muBase 1 a = ω := le_antisymm hμW_le hμW_ge
  refine ⟨hbridge.1, hbridge.2.1, hμ_eq, hμ_eq.trans hμW_eq.symm, ?_⟩
  intro ξ hξ
  exact hbridge.2.2.2.2.1 ξ (hμW_eq.symm ▸ hξ)

/-! ### Section 6: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaCube : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 .zero, by decide⟩
private def nOmegaCubeEnd : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero), by decide⟩

theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide
theorem r1calc_omegaCube_endpoint : endpoint nOmegaCube.val = nOmegaCubeEnd.val := by decide
theorem r1calc_omegaCube_interval : intervalCheck nOmegaCube nOmegaCubeEnd = true := by decide

end R1CalculatorChecks

#print axioms Ex.and
#print axioms domE
#print axioms rankE
#print axioms veblen_le_source_E
#print axioms exists_inForkIter_at_veblen_nat
#print axioms native_mu_lt_power_between_nat_succ
#print axioms gapMuBound_at_veblen_omega
#print axioms finite_band_nat_full_agreement
#print axioms finite_band_omega_full_agreement
#print axioms below_phi_two_omega_nonfixed_mu_eq_omega
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omegaSq_endpoint
#print axioms r1calc_omegaCube_endpoint

end
end LogicUnity.CrossRepo.WilkenBridgeNestedForkGapMu
