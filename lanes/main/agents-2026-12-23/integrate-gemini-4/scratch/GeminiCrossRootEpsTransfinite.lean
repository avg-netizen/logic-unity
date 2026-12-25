import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
import LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen

/-!
# CROSS-ROOT: transfinite Veblen epsilon table up to `φ(ω, φ(ω, 0))`

Advances `RoadCrossRootEpsZetaNames` (which stopped at `ζ_ω = φ(1, ω)`) and the
finite-level Veblen barrier `φ(ω, 0)` into the transfinite Veblen hierarchy up to
`phiOmTop = φ(ω, φ(ω, 0)) < coreBound`, self-contained against the repository as-is:

* **Part 1 (`fVebOm`, `phiOmTop`)**: `fVebOm := derivFamily fVeb` (`φ(ω, ·)`), its normality,
  `fVebOm 0 = phiOmega`, fixed-point identities, cofinality of `step1 (2^(m+1)) (fVebOm a)`
  and `fVeb k (fVebOm a + fVebOm a)` in `fVebOm (a + 1)`, and interval extraction.
* **Part 2 (`stepOmPure`, `segOmPure`, `lift_rankOm`)**: The 3-row segment
  `stepOmPure p = [stub p, back p (p + 1), nodeRow (p + 1) (p + 2)]` advances `fVebOm a` to
  `fVebOm (a + 1)`, and its placed lift `segOmPure V` advances `fVebOm a` to `fVebOm (a + b)`
  for every `Block V b` (including `V = []`, `b = 1`).
* **Part 3 (`omegaBase`, `omegaTop`)**: Using the level-3 back-link
  `back3 p j = ([3, 4, p, p + 1, j, j + 1], 3)`, the 4-row witness
  `omegaBase = [nodeRow 3 4, stub 5, back 5 6, back3 5 7]` has `Block omegaBase (fVebOm 0)`.
  The 17-step literal walk `omegaTop_walk` from `stem ++ factorRows` reaches
  `omegaTop = (omegaBase ++ stepOmPure 8) ++ [back 8 11]`, proving
  `InPlace factorRows (omegaBase ++ segOmPure omegaBase 8)` and `phiOmTop < coreBound`.
* **Part 4 (`phiOmTab`, `hiOmTab`, `phiOmTopTab`)**: Computable tables covering all
  `ε_ a < φ(ω, 0)` and `φ(ω, 0) ≤ ε_ a < φ(ω, φ(ω, 0))`, with `AtomsOk epsStep`.
* **Part 5 (`tabTrans_spec`, `names_tabTrans`, `namesC_of_phiOmTop_gap`)**: Joins with `tabW`
  to cover all `ε_ a < height εF` outside `[φ(ω, φ(ω, 0)), coreBound)`, narrowing the
  remaining `NamesC` gap to `[φ(ω, φ(ω, 0)), coreBound)`.
-/

set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite

open Ordinal
open LogicUnity.TrackA hiding phiOmega
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack
open BOPath.Above.Product hiding feed
open LogicUnity.CrossRepo.RoadCrossRoot
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Comp RoadCrossRoot.Open
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab RoadCrossRoot.Compose.EpsLow
open RoadCrossRoot.Compose.EpsZeta
open RoadCrossRoot.Calc.Gen
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open GeminiCrossRootFreeBaseVeblen
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Part 1: Transfinite Veblen function `fVebOm = φ(ω, ·)` and `phiOmTop = φ(ω, φ(ω, 0))` -/

/-- `φ(ω, a)`: the `a`-th common fixed point of all finite Veblen functions `fVeb k`. -/
noncomputable def fVebOm : O → O := derivFamily fVeb

/-- `φ(ω, φ(ω, 0))`. -/
noncomputable def phiOmTop : O := fVebOm phiOmega

theorem fVebOm_normal : IsNormal fVebOm := isNormal_derivFamily fVeb

theorem fVeb_fix_fVebOm (k : ℕ) (a : O) : fVeb k (fVebOm a) = fVebOm a :=
  derivFamily_fp (fVeb_normal k) a

theorem fVebOm_eps_fix (a : O) : ε_ (fVebOm a) = fVebOm a :=
  fVeb_fix_fVebOm 0 a

theorem fVebOm_is_eps (a : O) : ∃ b : O, fVebOm a = ε_ b :=
  ⟨fVebOm a, (fVebOm_eps_fix a).symm⟩

theorem fVebOm_pos (a : O) : 0 < fVebOm a := by
  rw [← fVebOm_eps_fix a]; exact epsilon_pos _

theorem fVebOm_isSuccLimit (a : O) : IsSuccLimit (fVebOm a) := by
  rw [← fVeb_fix_fVebOm 0 a]
  exact fVeb_isSuccLimit 0 (fVebOm a)

theorem fVeb_fix_phiOmega (k : ℕ) : fVeb k phiOmega = phiOmega := by
  apply le_antisymm
  · rw [phiOmega, (fVeb_normal k).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun m => ?_
    have h1 : fVeb k (fVeb m 0) ≤ fVeb k (fVeb (max k m + 1) 0) :=
      (fVeb_normal k).monotone (fVeb_mono_level (by omega) 0)
    have h2 : fVeb k (fVeb (max k m + 1) 0) = fVeb (max k m + 1) 0 := by
      have hk : k ≤ max k m := le_max_left k m
      have hfix : fVeb (max k m) (fVeb (max k m + 1) 0) = fVeb (max k m + 1) 0 :=
        fVeb_fix (max k m) 0
      apply le_antisymm
      · exact (fVeb_mono_level hk _).trans_eq hfix
      · exact (fVeb_normal k).strictMono.le_apply
    exact (h1.trans_eq h2).trans (Ordinal.le_iSup (fun n => fVeb n 0) (max k m + 1))
  · exact (fVeb_normal k).strictMono.le_apply

theorem fVebOm_zero : fVebOm 0 = phiOmega := by
  rw [fVebOm, derivFamily_zero]
  apply le_antisymm
  · exact nfpFamily_le_fp (fun k => (fVeb_normal k).monotone) zero_le
      (fun k => (fVeb_fix_phiOmega k).le)
  · refine Ordinal.iSup_le fun k => ?_
    calc fVeb k 0 ≤ fVeb k (nfpFamily fVeb 0) := (fVeb_normal k).monotone zero_le
      _ = nfpFamily fVeb 0 := by
        rw [← derivFamily_zero]; exact derivFamily_fp (fVeb_normal k) 0

theorem phiOmega_isSuccLimit : IsSuccLimit phiOmega := by
  rw [← fVebOm_zero]; exact fVebOm_isSuccLimit 0

theorem fVebOm_add_lt {a x y : O} (hx : x < fVebOm a) (hy : y < fVebOm a) :
    x + y < fVebOm a := by
  have hx' : x < fVeb 0 (fVebOm a) := by rwa [fVeb_fix_fVebOm 0 a]
  have hy' : y < fVeb 0 (fVebOm a) := by rwa [fVeb_fix_fVebOm 0 a]
  have h := fVeb_add_lt hx' hy'
  rwa [fVeb_fix_fVebOm 0 a] at h

theorem fVebOm_lt_succ (a : O) : fVebOm a < fVebOm (a + 1) :=
  fVebOm_normal.strictMono (lt_add_one a)

theorem iSup_fVeb_double_fVebOm (a : O) :
    (⨆ k : ℕ, fVeb k (fVebOm a + fVebOm a)) = fVebOm (a + 1) := by
  set x := fVebOm a
  set s := ⨆ k : ℕ, fVeb k (x + x)
  apply le_antisymm
  · refine Ordinal.iSup_le fun k => ?_
    have hxx : x + x < fVebOm (a + 1) := fVebOm_add_lt (fVebOm_lt_succ a) (fVebOm_lt_succ a)
    exact ((fVeb_normal k).monotone hxx.le).trans_eq (fVeb_fix_fVebOm k (a + 1))
  · have hfix : ∀ m : ℕ, fVeb m s = s := by
      intro m
      apply le_antisymm
      · rw [(fVeb_normal m).map_iSup bddAbove_of_small]
        refine Ordinal.iSup_le fun k => ?_
        set n := max m k + 1
        have h1 : fVeb m (fVeb k (x + x)) ≤ fVeb m (fVeb n (x + x)) :=
          (fVeb_normal m).monotone (fVeb_mono_level (by omega) (x + x))
        have h2 : fVeb m (fVeb n (x + x)) = fVeb n (x + x) := by
          apply le_antisymm
          · exact (fVeb_mono_level (by omega : m ≤ max m k) _).trans_eq (fVeb_fix (max m k) (x + x))
          · exact (fVeb_normal m).strictMono.le_apply
        exact (h1.trans_eq h2).trans (Ordinal.le_iSup (fun j => fVeb j (x + x)) n)
      · exact (fVeb_normal m).strictMono.le_apply
    have hxlt : x < s := by
      have h1 : x < x + x := lt_add_of_pos_right x (fVebOm_pos a)
      have h2 : x + x ≤ fVeb 0 (x + x) := (fVeb_normal 0).strictMono.le_apply
      exact (h1.trans_le h2).trans_le (Ordinal.le_iSup (fun j => fVeb j (x + x)) 0)
    rw [fVebOm, derivFamily_add_one]
    exact nfpFamily_le_fp (fun m => (fVeb_normal m).monotone)
      (Order.add_one_le_of_lt hxlt) (fun m => (hfix m).le)

theorem iSup_step1_fVebOm (a : O) :
    (⨆ m : ℕ, step1 (2 ^ (m + 1)) (fVebOm a)) = fVebOm (a + 1) := by
  rw [← iSup_fVeb_double_fVebOm a]
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hk]
    change fVeb k (fVeb (k + 1) (fVebOm a) + fVeb (k + 1) (fVebOm a)) ≤ _
    rw [fVeb_fix_fVebOm (k + 1) a]
    exact Ordinal.le_iSup (fun j => fVeb j (fVebOm a + fVebOm a)) k
  · refine Ordinal.iSup_le fun k => ?_
    have hpos : 0 < 2 ^ (k + 1) := Nat.one_le_two_pow
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hkj : k ≤ j := by
      have h := Nat.lt_two_pow_self (n := k + 1)
      omega
    have hstep : step1 (2 ^ (k + 1)) (fVebOm a) = fVeb j (fVebOm a + fVebOm a) := by
      rw [hj]
      change fVeb j (fVeb (j + 1) (fVebOm a) + fVeb (j + 1) (fVebOm a)) = _
      rw [fVeb_fix_fVebOm (j + 1) a]
    exact (fVeb_mono_level hkj _).trans (hstep ▸ Ordinal.le_iSup (fun m => step1 (2 ^ (m + 1)) (fVebOm a)) k)

theorem vebOm_interval {c b z : O} (hlo : fVebOm c ≤ z) (hhi : z < fVebOm (c + b))
    (_hb : IsSuccLimit b) :
    ∃ y : O, y + 1 ≤ b ∧ fVebOm (c + y) ≤ z ∧ z < fVebOm (c + (y + 1)) := by
  have hn : IsNormal (fun i => fVebOm (c + i)) := fVebOm_normal.comp (isNormal_add_right c)
  have hne : {i | z < fVebOm (c + i)}.Nonempty := ⟨b, hhi⟩
  set s := sInf {i | z < fVebOm (c + i)} with hs
  have hs_mem : z < fVebOm (c + s) := csInf_mem hne
  have hs_le : s ≤ b := csInf_le' hhi
  have hbelow : ∀ i < s, fVebOm (c + i) ≤ z := fun i hi =>
    not_lt.mp fun hlt => absurd (csInf_le' (s := {i | z < fVebOm (c + i)}) hlt) (not_le.mpr (hs ▸ hi))
  rcases Ordinal.zero_or_succ_or_isSuccLimit s with h0 | ⟨y, hy⟩ | hlim
  · rw [h0, add_zero] at hs_mem; exact absurd hlo (not_le.mpr hs_mem)
  · have hys : y < s := by rw [← hy]; exact Order.lt_succ y
    have hy1 : y + 1 = s := by rw [← Order.succ_eq_add_one, hy]
    exact ⟨y, hy1 ▸ hs_le, hbelow y hys, hy1 ▸ hs_mem⟩
  · exact absurd ((hn.le_iff_forall_le hlim).mpr hbelow) (not_le.mpr hs_mem)

/-! ## Part 2: The `φ(ω, ·)` segment `stepOmPure`, its lift `segOmPure`, and `emitOm` -/

/-- The 3-row segment advancing `φ(ω, a)` to `φ(ω, a + 1)`:
`U ++ stepOmPure (slot U) = closeAt (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)]`. -/
def stepOmPure (p : ℕ) : Pat := [stub p, back p (p + 1), nodeRow (p + 1) (p + 2)]

theorem stepOmPure_len (p : ℕ) : (stepOmPure p).length = 3 := rfl

theorem stepOmPure_pos (p : ℕ) : 0 < (stepOmPure p).length := by simp [stepOmPure]

theorem stepOmPure_segment : Segment stepOmPure := by
  refine ⟨fun j _ => ⟨[back j (j + 1), nodeRow (j + 1) (j + 2)], rfl⟩,
    fun j g c e l d => ?_⟩
  simp only [stepOmPure, liftAt, List.map_cons, List.map_nil]
  congr 1
  · simp [stub, mapRow, sh, show 3 < c by omega, show 4 < c by omega,
      show ¬ j < c by omega, show ¬ j + 1 < c by omega]
    omega
  congr 1
  · simp [back, mapRow, sh, show 3 < c by omega, show 4 < c by omega,
      show ¬ j < c by omega, show ¬ j + 1 < c by omega, show ¬ j + 1 + 1 < c by omega]
    omega
  congr 1
  · simp [nodeRow, mapRow, sh, show 0 < c by omega, show 1 < c by omega, show 2 < c by omega,
      show ¬ j + 1 < c by omega, show ¬ j + 2 < c by omega, show ¬ j + 2 + 1 < c by omega]
    omega

theorem stepOmPure_eq_close (U : Pat) :
    U ++ stepOmPure (slot U) = closeAt (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)] := by
  simp only [stepOmPure, closeAt, slot_add, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append]

theorem seq_stepOm_eq (U : Pat) (lU : 0 < U.length) : ∀ k : ℕ,
    Product.sequence (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)] (k + 1) =
      U ++ feed (k + 1) (slot U)
  | 0 => by
    simp [Product.sequence, RawTransientClosure.copies_one, feed, List.append_assoc]
  | k + 1 => by
    have ih := seq_stepOm_eq U lU k
    have hgt : 4 < slot U := slot_gt lU
    have hstep : Product.sequence (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)] (k + 2) =
        Product.sequence (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)] (k + 1) ++
          [back (slot U) (slot U + 1)].map (mapRow (sh (slot (U ++ [stub (slot U)])) (k + 1))) := by
      simp [Product.sequence, RawTransientClosure.copies, List.append_assoc]
    rw [hstep, ih]
    simp only [feed, List.append_assoc, List.map_singleton, slot_add, List.length_singleton]
    congr 1
    simp only [back, mapRow, sh, List.map_cons, List.map_nil,
      show 3 < slot U + 1 by omega, show 4 < slot U + 1 by omega,
      show slot U < slot U + 1 by omega, show ¬ slot U + 1 < slot U + 1 by omega,
      show ¬ slot U + 1 + 1 < slot U + 1 by omega, ite_true, ite_false]
    congr 1; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem stepOmPure_rank {U : Pat} {a : O} (hU : Block U (fVebOm a)) (lU : 0 < U.length) :
    Block (U ++ stepOmPure (slot U)) (fVebOm (a + 1)) := by
  rw [stepOmPure_eq_close, ← iSup_step1_fVebOm a]
  have h1 : Block (U ++ feed 1 (slot U)) (step1 1 (fVebOm a)) := by
    have hU1 : Block U (fVeb 1 (fVebOm a)) := by rwa [fVeb_fix_fVebOm 1 a]
    exact feed_rank 1 hU1 lU
  have hbase : Block ((U ++ [stub (slot U)]) ++ [back (slot U) (slot U + 1)]) (step1 1 (fVebOm a)) := by
    simpa [feed, List.append_assoc] using h1
  refine Block.close hbase (by simp) fun m => ?_
  have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hk, seq_stepOm_eq U lU k]
  have hUk : Block U (fVeb (k + 1) (fVebOm a)) := by rwa [fVeb_fix_fVebOm (k + 1) a]
  exact feed_rank (k + 1) hUk lU

/-- Placed `φ(ω, ·)` segment: `segOmPure V = placed stepOmPure V`. -/
def segOmPure (V : Pat) : ℕ → Pat := Product.placed stepOmPure V

theorem segOmPure_segment (V : Pat) : Segment (segOmPure V) :=
  stepOmPure_segment.placed V

theorem shift_eqOm (U V : Pat) :
    U ++ segOmPure V (slot U) = layer (slot U - 3) (U ++ stepOmPure (slot U)) V := by
  rw [segOmPure, place_at]

theorem segOmPure_mono {B X : Pat} (j : ℕ) (h : X <+: B) :
    segOmPure X j <+: segOmPure B j := by
  obtain ⟨Y, rfl⟩ := h
  exact ⟨relabel (j - 3) (j - 4 + (stepOmPure j).length) Y, by
    simp [segOmPure, Product.placed, relabel, List.append_assoc]⟩

theorem segOmPure_nil (p : ℕ) : segOmPure [] p = stepOmPure p := by
  simp [segOmPure, Product.placed, relabel]

private def LiftSmallerOm (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem ++ W) →
    ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOm a) → 0 < U.length →
      Block (U ++ segOmPure W (slot U)) (fVebOm (a + c))

private theorem LiftSmallerOm.short {P W : Pat} {c : O} (ih : LiftSmallerOm P)
    (hW : Block W c) (e : Reaches P (stem ++ W)) (ne : P ≠ stem ++ W)
    {U : Pat} {a : O} (h : Block U (fVebOm a)) (l : 0 < U.length) :
    Block (U ++ segOmPure W (slot U)) (fVebOm (a + c)) := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih hW r w h l

private theorem LiftSmallerOm.prev {P U : Pat} {a : O} (ih : LiftSmallerOm P)
    (h : Block U (fVebOm a)) (l : 0 < U.length) :
    Prev (slot U - 3) (U ++ stepOmPure (slot U)) (fun c => fVebOm (a + c)) P := by
  intro W c hW X e z
  rw [← shift_eqOm]
  exact ih hW e z h l

private theorem buildOm {V : Pat} {b : O} (hV : Block V b) (ih : LiftSmallerOm (stem ++ V))
    {U : Pat} {a : O} (h : Block U (fVebOm a)) (l : 0 < U.length) :
    Block (U ++ segOmPure V (slot U)) (fVebOm (a + b)) := by
  rcases nil_or_last V with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique hV.rank unit.rank, segOmPure_nil]
    exact stepOmPure_rank h l
  have v := hV.root.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (hV.linked t (by simp)) with z | ⟨p, lo, fit, rfl⟩
  · rw [shift_eqOm]
    exact transfer_m (φ := fun x => fVebOm (a + x)) (stepOmPure_rank h l) hV z (ih.prev h l)
  rcases lo.eq_or_lt with rfl | e
  · -- First node: `p = 3`
    have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih ⊢
    obtain ⟨c, j, re⟩ := hV.prefix
    have ne : stem ++ (D ++ [nodeRow 3 (slot D)]) ≠ stem ++ D := by
      intro eq; have := congrArg List.length eq; simp at this
    have small : ∀ {X : Pat} {z : O}, Block X (fVebOm z) → 0 < X.length →
        Block (X ++ segOmPure D (slot X)) (fVebOm (z + c)) := fun f n => ih.short j re ne f n
    have bE := hasRankRaw_unique hV.rank j.first.rank
    have F : Acts (segOmPure D) fVebOm c := fun X z f n => small f n
    rw [bE, segOmPure, Product.place_first stepOmPure_segment l]
    exact (segOmPure_segment D).close_rank F fVebOm_normal h l
  · -- Later node: `4 ≤ p`
    have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih fit ⊢
    have h4D : 4 ≤ slot D := by rw [slot_eq]; omega
    have base : Block (U ++ stepOmPure (slot U)) (fVebOm (a + 1)) := stepOmPure_rank h l
    have hist := ih.prev h l
    obtain ⟨_, j, _⟩ := hV.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := slot U - 3) (U := U ++ stepOmPure (slot U)) (D := D)
      (by omega : 3 ≤ p) h4D
    obtain ⟨f, q, rfl, eq, r⟩ := rank_lim z hV.rank
    have match' := fun m => later_calls (pivot := slot U - 3) base j.root.valid j.linked
      (by omega : 4 ≤ p) fit h4D (m + 1)
    choose w step safe ranked using fun m => hist.matched (m := m) hV.root (r m)
      (by simpa [rawStep, z] using eq m) (eq m) (match' m)
    rw [shift_eqOm]
    apply assemble base hV (limit_free g fun m => ⟨_, step m, safe m⟩)
    have hnorm : IsNormal (fun x => fVebOm (a + x)) := fVebOm_normal.comp (isNormal_add_right a)
    rw [hnorm.map_iSup bddAbove_of_small]
    exact .lim _ w g step ranked

private theorem accessibleOm {P : Pat} (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem ++ V) →
      ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOm a) → 0 < U.length →
        Block (U ++ segOmPure V (slot U)) (fVebOm (a + b)) := by
  induction w with
  | intro P _ ih =>
    intro V b hV r
    cases r with
    | refl =>
      intro U a h l
      exact buildOm hV (fun W c q X e z => ih X e q z) h l
    | tail w e => exact ih _ e hV w

/-- **The `φ(ω, ·)` lifting theorem**: for every `Block V b` and `Block U (fVebOm a)`,
`U ++ segOmPure V (slot U)` has exact rank `fVebOm (a + b)`. -/
theorem lift_rankOm {V : Pat} {b : O} (hV : Block V b)
    {U : Pat} {a : O} (hU : Block U (fVebOm a)) (lU : 0 < U.length) :
    Block (U ++ segOmPure V (slot U)) (fVebOm (a + b)) :=
  accessibleOm (raw_calls_accessible hV.rank) hV (.refl _) hU lU

theorem segOmPure_inplace {U B X : Pat} {a b : O}
    (h : Block U (fVebOm a)) (l : 0 < U.length) (r : Block B b) (d : InPlace B X) :
    InPlace (U ++ segOmPure B (slot U)) (U ++ segOmPure X (slot U)) := by
  rw [shift_eqOm, shift_eqOm]
  exact InPlace.layered (stepOmPure_rank h l) d r

theorem digitOm {U B X : Pat} {a b x : O}
    (h : Block U (fVebOm a)) (l : 0 < U.length) (r : Block B b)
    (v : Block X x) (d : InPlace B (RoadCrossRoot.Calc.initial X)) (m : ℕ) :
    let W := Product.sequence U (segOmPure X (slot U)) m
    Block W (fVebOm (a + x * (m : O))) ∧ 0 < W.length ∧
      InPlace (U ++ segOmPure B (slot U)) (W ++ segOmPure X (slot W)) := by
  have s := segOmPure_segment X
  have act : Acts (segOmPure X) fVebOm x := fun W z hW lW => lift_rankOm v hW lW
  refine ⟨s.repeat_rank act h l m, by simp only [Product.sequence, List.length_append]; omega, ?_⟩
  have down := segOmPure_inplace h l r d
  change InPlace _ (U ++ Product.placed stepOmPure (RoadCrossRoot.Calc.initial X) (slot U)) at down
  rw [RoadCrossRoot.Calc.initial, Product.place_first stepOmPure_segment l] at down
  refine down.trans (inplace_close (act h l) (s.pos (slot_gt l)) l m ?_)
  refine .pre ?_ (.refl _)
  have u : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
  have w := sequence_mono (U := U) (V := segOmPure X (slot U)) u
  rw [s.repeat_step l m] at w
  exact w

/-- Transfinite `φ(ω, ·)` digit emission: iterates `segOmPure` over unweighted digits `ds`. -/
def emitOm : Pat → Digits → Pat
  | U, [] => U
  | U, (X, m) :: ds => emitOm (Product.sequence U (segOmPure X (slot U)) m) ds

theorem Fits.closeOm {B : Pat} {ds : Digits} {x : O} (f : Fits B ds x)
    {U : Pat} {a b : O} (h : Block U (fVebOm a)) (l : 0 < U.length) (r : Block B b) :
    Block (emitOm U ds) (fVebOm (a + x)) ∧ 0 < (emitOm U ds).length ∧
      InPlace (U ++ segOmPure B (slot U)) (emitOm U ds ++ stepOmPure (slot (emitOm U ds))) := by
  induction f generalizing U a b with
  | nil B =>
    rw [emitOm, add_zero]
    refine ⟨h, l, .pre ?_ (.refl _)⟩
    rw [← segOmPure_nil (slot U)]
    exact (List.prefix_append_right_inj _).mpr (segOmPure_mono (slot U) (List.nil_prefix))
  | @cons B X x y m ds v d f ih =>
    obtain ⟨p, ml, z⟩ := digitOm h l r v d m
    obtain ⟨u, lu, w⟩ := ih p ml v
    rw [emitOm, ← add_assoc]
    exact ⟨u, lu, z.trans w⟩

theorem fits_transfer {R S B : Pat} {r b x : O} (hR : Block R r) {ds : Digits}
    (d : Fits S ds x) (sr : InPlace R S) (pos : NonemptyDigits ds)
    (hB : Block B b) (br : InPlace R B) (l : x < b) :
    Fits B ds x := by
  induction d generalizing B b with
  | nil => exact .nil _
  | @cons S X x y k ds h p d ih =>
    have pR := sr.trans p
    have kp := pos (X, k) List.mem_cons_self
    have xy : x ≤ x * (k : O) + y :=
      (Ordinal.le_mul_left _ (by exact_mod_cast kp)).trans le_self_add
    have xlt : x < b := xy.trans_lt l
    have loc := initial_below hR hB h br pR xlt
    have q := ih pR.forget (fun z m => pos z (List.mem_cons_of_mem _ m)) h pR.forget (d.lt h)
    exact .cons h loc q

/-- **The `φ(ω, ·)` index rule.** -/
theorem emitOm_spec {R U : Pat} {r a : O}
    (hR : Block R r) (fr : InPlace R factorRows)
    (hU : Block U (fVebOm a)) (lU : 0 < U.length)
    (hUp : InPlace factorRows (U ++ segOmPure U (slot U)))
    {ds : Digits} {y : O} (d : Fits R ds y) (pos : NonemptyDigits ds)
    (yl : y < fVebOm a) :
    Block (emitOm U ds) (fVebOm (a + y)) ∧ 0 < (emitOm U ds).length ∧
      InPlace factorRows (emitOm U ds ++ stepOmPure (slot (emitOm U ds))) := by
  have hU_place : InPlace factorRows U := hUp.trans (.pre (List.prefix_append ..) (.refl _))
  have fB := fits_transfer hR d (.refl _) pos hU (fr.trans hU_place) yl
  obtain ⟨hb, hl, hp⟩ := Fits.closeOm fB hU lU hU
  exact ⟨hb, hl, hUp.trans hp⟩

/-! ## Part 3: Concrete witnesses `omegaBase` (`φ(ω, 0)`) and `omegaTop` (`φ(ω, φ(ω, 0))`) -/

/-- Level-3 back-link row `([3, 4, p, p + 1, j, j + 1], 3)`. -/
def back3 (p j : ℕ) : Row × ℕ := ([3, 4, p, p + 1, j, j + 1], 3)

/-- 4-row witness of rank `φ(ω, 0)` whose `M`-child is `phiOmegaTape`. -/
def omegaBase : Pat := [nodeRow 3 4, stub 5, back 5 6, back3 5 7]

/-- 8-row witness `(omegaBase ++ stepOmPure 8) ++ [back 8 11]` of rank `φ(ω, φ(ω, 0))`,
reached in 17 literal steps from `stem ++ factorRows`. -/
def omegaTop : Pat := (omegaBase ++ stepOmPure 8) ++ [back 8 11]

theorem omegaBase_rank : Block omegaBase (fVebOm 0) := by
  rw [fVebOm_zero]
  have hcp : copied (stem ++ rootZero ++ [back3 5 7]) = some (stem ++ phiOmegaTape) := by decide
  have hst : Stable (stem ++ rootZero ++ [back3 5 7]) := stable_of_local (by decide)
  have hU : Upper (back3 5 7) := ⟨by simp [back3, RawFrozenSuffixCopy.High], le_rfl⟩
  have hAt : RowAt (slot rootZero) (back3 5 7) := by
    refine ⟨by simp [back3, RawOrderedCopy.Increasing], by decide, rfl, rfl,
      by simp [back3, StepAllowed]⟩
  exact transient_rank rootZero_block hU hAt hst hcp phiOmegaTape_rank.root phiOmegaTape_rank.rank

theorem omegaTop_rank : Block omegaTop phiOmTop := by
  have h1 : Block (omegaBase ++ stepOmPure 8) (fVebOm 1) := by
    simpa [omegaBase, slot_eq] using stepOmPure_rank omegaBase_rank (by decide)
  have h2 : Block (omegaBase ++ segOmPure omegaBase (slot omegaBase)) phiOmTop := by
    have hr := lift_rankOm omegaBase_rank omegaBase_rank (by decide)
    simpa [zero_add, fVebOm_zero, phiOmTop] using hr
  rw [shift_eqOm] at h2
  change Block ((omegaBase ++ stepOmPure 8) ++ [back (slot omegaBase) (slot (omegaBase ++ stepOmPure 8))]) _
  exact back_block omegaBase_rank h1 (by decide) (by decide) (by exact ⟨_, rfl⟩) h2

set_option maxRecDepth 16000 in
theorem omegaTop_walk :
    cwalk (stem ++ factorRows)
      [.cut 7, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .cut 8, .call 0,
       .call 0, .call 0, .cut 11, .call 0, .call 0, .call 0, .cut 11] =
      some (stem ++ omegaTop) := by decide +kernel

theorem omegaTop_place : InPlace factorRows omegaTop :=
  inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    omegaTop_rank.linked (cwalk_reach factor_block.root omegaTop_walk)

theorem omegaBase_seg_place : InPlace factorRows (omegaBase ++ segOmPure omegaBase (slot omegaBase)) := by
  have h1 : Block (omegaBase ++ stepOmPure (slot omegaBase)) (fVebOm 1) := by
    simpa using stepOmPure_rank omegaBase_rank (by decide)
  have hb : InPlace omegaTop (omegaBase ++ segOmPure omegaBase (slot omegaBase)) := by
    rw [shift_eqOm]
    exact inplace_back omegaBase_rank h1 (by decide) (by decide) (.refl _)
  exact omegaTop_place.trans hb

set_option maxRecDepth 16000 in
theorem omegaTop_from_fs0 :
    (rawStep (stem ++ factorRows) 0).bind (fun Q => cwalk Q
      [.cut 7, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .cut 8, .call 0,
       .call 0, .call 0, .cut 11, .call 0, .call 0, .call 0, .cut 11]) =
      some (stem ++ omegaTop) := by decide +kernel

theorem core_entries_phiOmTop {u : CNam} (eu : u.ord = coreBound) (n : ℕ) :
    phiOmTop ≤ (CNam.fs u n).ord ∧ (CNam.fs u n).ord < coreBound := by
  obtain ⟨Q, q⟩ : ∃ Q, rawStep (stem ++ factorRows) 0 = some Q :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have r : HasRankRaw (stem ++ factorRows) u.ord := eu ▸ factor_block.rank
  have rQ := CNam.fs_any factor_cone (by decide +kernel) r q
  have w : cwalk Q
      [.cut 7, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .cut 8, .call 0,
       .call 0, .call 0, .cut 11, .call 0, .call 0, .call 0, .cut 11] =
      some (stem ++ omegaTop) := by
    have k := omegaTop_from_fs0
    rwa [q] at k
  obtain ⟨y, l, s⟩ := reach_rank (cwalk_reach (factor_block.root.reached (.call ⟨0, q⟩)) w) rQ
  obtain rfl := hasRankRaw_unique s omegaTop_rank.rank
  have hlim : u.kindC = .limit := (u.kindC_spec _).mpr (by
    rw [eu, ← core_epsilon]
    exact fVeb_isSuccLimit 0 _)
  exact ⟨l.trans (CNam.le_ord.mp (CNam.fs_mono u (Nat.zero_le n))),
    eu ▸ CNam.lt_ord.mp (CNam.fs_lt (CNam.limit_iff.mp hlim).1 n)⟩

theorem phiOmTop_lt_core : phiOmTop < coreBound := by
  obtain ⟨u, eu⟩ := CNam.ord_onto (x := coreBound) (Wide.rankW_height Wide.rankW_clo.seed)
  obtain ⟨a, b⟩ := core_entries_phiOmTop eu 0
  exact a.trans_lt b

/-! ## Part 4: Computable tables for `< φ(ω, 0)` and `[φ(ω, 0), φ(ω, φ(ω, 0)))` -/

theorem phiOmegaTape_walk_cwalk :
    cwalk (stem ++ factorRows) [.cut 7, .call 0, .cut 7, .call 0] = some (stem ++ phiOmegaTape) := by
  decide

theorem phiOmegaTape_place : InPlace factorRows phiOmegaTape :=
  inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    phiOmegaTape_rank.linked (cwalk_reach factor_block.root phiOmegaTape_walk_cwalk)

theorem zeroBase_place (k : ℕ) : InPlace factorRows (zeroBase k) := by
  have hk : k ≤ 2 ^ (k + 1) - 1 := by
    have h := Nat.lt_two_pow_self (n := k + 1)
    omega
  have heq : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
    have h := Nat.one_le_two_pow (n := k + 1); omega
  have hpre : zeroBase k <+: Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (2 ^ (k + 1)) := by
    rw [heq, seq_phiOmega_eq]
    exact zeroBase_mono hk
  have hp : InPlace factorRows (closeAt [nodeRow 3 4, stub 5] [back 5 6]) :=
    phiOmegaTape_eq_close ▸ phiOmegaTape_place
  exact hp.trans (inplace_close (zeroBase_rank 0) (by decide) (by decide) k (.pre hpre (.refl _)))

theorem close_atom_place (k : ℕ) : InPlace factorRows (closeAt atomRows (feed (k + 1) 5)) := by
  have hslot : slot (atomRows ++ feed (k + 1) 5) = 5 + (k + 1) + 1 := by
    rw [slot_add, feed_len]; simp [atomRows, slot_eq]; omega
  have hlayer : layer (slot atomRows - 3) (atomRows ++ feed (k + 1) 5) atomRows =
      closeAt atomRows (feed (k + 1) 5) := by
    change layer (slot atomRows - 3) (atomRows ++ feed (k + 1) (slot atomRows)) atomRows =
      closeAt atomRows (feed (k + 1) (slot atomRows))
    rw [← shift_eqK (k + 1) atomRows atomRows]
    exact segK_atom (k + 1) atomRows (by decide)
  have hd : InPlace (zeroBase (k + 1)) (closeAt atomRows (feed (k + 1) 5)) := by
    rw [zeroBase_succ]
    change InPlace ((atomRows ++ feed (k + 1) 5) ++ [back (slot atomRows) (5 + (k + 1) + 1)]) _
    rw [← hslot, ← hlayer]
    exact inplace_back atomRows_block (zeroBase_rank k) (by decide) (feed_pos (k + 1) 5) (.refl _)
  exact (zeroBase_place (k + 1)).trans hd

theorem seq_atom_seg_place (k j : ℕ) :
    let W := Product.sequence atomRows (feed (k + 1) 5) (j + 1)
    InPlace factorRows (W ++ segK k W (slot W)) := by
  dsimp only
  set W := Product.sequence atomRows (feed (k + 1) 5) (j + 1)
  have hW : Block W (fVeb k (stairK k 0 j)) := seq_atom_rank k j
  have lW : 0 < W.length := by
    simp only [W, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
  have hstep : W ++ feed (k + 1) (slot W) = Product.sequence atomRows (feed (k + 1) 5) (j + 2) :=
    ((feed_segment (k + 1)).repeat_step (U := atomRows) (by decide) (j + 1)).symm
  have hW1 : InPlace factorRows (W ++ feed (k + 1) (slot W)) := by
    rw [hstep]
    have hle : j + 2 ≤ 2 ^ (j + 2) := (Nat.lt_two_pow_self (n := j + 2)).le
    exact (close_atom_place k).trans
      (inplace_close (zeroBase_rank k) (feed_pos (k + 1) 5) (by decide) (j + 1)
        (.pre (sequence_mono hle) (.refl _)))
  exact hW1.trans (inplace_feed_succ k hW lW)

theorem seq_feed_seg_place (k : ℕ) {U : Pat} {a : O}
    (hU : Block U (fVeb (k + 1) a)) (lU : 0 < U.length)
    (hp : InPlace factorRows (closeAt U (feed (k + 1) (slot U)))) (j : ℕ) :
    let W := Product.sequence U (feed (k + 1) (slot U)) j
    InPlace factorRows (W ++ segK k W (slot W)) := by
  dsimp only
  set W := Product.sequence U (feed (k + 1) (slot U)) j
  have hW : Block W (fVeb k (stairK k (fVeb (k + 1) a) j)) := seq_feed_rank k hU lU j
  have lW : 0 < W.length := by
    simp only [W, Product.sequence, List.length_append]; omega
  have hstep : W ++ feed (k + 1) (slot W) = Product.sequence U (feed (k + 1) (slot U)) (j + 1) :=
    ((feed_segment (k + 1)).repeat_step lU j).symm
  have hW1 : InPlace factorRows (W ++ feed (k + 1) (slot W)) := by
    rw [hstep]
    have h1 := feed_rank (k + 1) hU lU
    refine hp.trans (inplace_close h1 (feed_pos (k + 1) (slot U)) lU j ?_)
    exact .pre (sequence_mono (Nat.lt_two_pow_self (n := j + 1)).le) (.refl _)
  exact hW1.trans (inplace_feed_succ k hW lW)

/-- From `InPlace factorRows (U ++ stepOmPure (slot U))`, every `U ++ segK k U (slot U)`
is in place below `factorRows`. -/
theorem stepOmPure_segK_place (k : ℕ) {U : Pat} {a : O}
    (hU : Block U (fVebOm a)) (lU : 0 < U.length)
    (hp : InPlace factorRows (U ++ stepOmPure (slot U))) :
    InPlace factorRows (U ++ segK k U (slot U)) := by
  rw [stepOmPure_eq_close] at hp
  have h1 : Block ((U ++ [stub (slot U)]) ++ [back (slot U) (slot U + 1)]) (step1 1 (fVebOm a)) := by
    have hU1 : Block U (fVeb 1 (fVebOm a)) := by rwa [fVeb_fix_fVebOm 1 a]
    simpa [feed, List.append_assoc] using feed_rank 1 hU1 lU
  have hpos : 0 < 2 ^ (k + 1) := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hkm : k ≤ m := by
    have h := Nat.lt_two_pow_self (n := k + 1)
    omega
  have hpre_feed : ∀ p : ℕ, feed (k + 1) p <+: feed (m + 1) p := by
    intro p
    clear hm
    induction hkm with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (by simp [feed, List.prefix_append])
  have hpre : U ++ feed (k + 1) (slot U) <+:
      Product.sequence (U ++ [stub (slot U)]) [back (slot U) (slot U + 1)] (2 ^ (k + 1)) := by
    rw [hm, seq_stepOm_eq U lU m]
    exact (List.prefix_append_right_inj _).mpr (hpre_feed (slot U))
  have hfeed : InPlace factorRows (U ++ feed (k + 1) (slot U)) :=
    hp.trans (inplace_close h1 (by simp) (by simp) k (.pre hpre (.refl _)))
  have hUk : Block U (fVeb k (fVebOm a)) := by rwa [fVeb_fix_fVebOm k a]
  exact hfeed.trans (inplace_feed_succ k hUk lU)

theorem stepOmPure_advance_place {U : Pat} {a : O}
    (hU : Block U (fVebOm a)) (lU : 0 < U.length)
    (hp : InPlace factorRows (U ++ stepOmPure (slot U))) :
    InPlace factorRows (Product.advance U) := by
  have h0 := stepOmPure_segK_place 0 hU lU hp
  have hpre : Product.advance U <+: U ++ segK 0 U (slot U) := by
    rw [RoadCrossRoot.Compose.advance_step]
    have heq : U ++ epsStep (slot U) = closeAt U (feed 0 (slot U)) := by
      simp [closeAt, feed, epsStep, slot_add, List.append_assoc]
    rw [heq, ← segK_atom 0 U lU]
    exact (List.prefix_append_right_inj _).mpr (segK_mono 0 (slot U) (block_fronted hU lU))
  exact h0.trans (.pre hpre (.refl _))

/-- Level-`k` digit emission: iterates `segK k` over weighted digits. -/
def emitK (k : ℕ) : Pat → Digits → Pat
  | U, [] => U
  | U, (X, m) :: ds => emitK k (Product.sequence U (segK k X (slot U)) m) ds

theorem closeAt_feed_zero (U : Pat) :
    closeAt U (feed 0 (slot U)) = Product.advance U := by
  rw [RoadCrossRoot.Compose.advance_step]
  simp [closeAt, feed, epsStep, slot_add, List.append_assoc]

theorem QFits.closeK (k : ℕ) {B : Pat} {ds : Digits} {x : O} (f : QFits B ds x)
    {U : Pat} {a b : O} (h : Block U (fVeb k a)) (l : 0 < U.length)
    (r : Block B b) (lb : 0 < B.length) :
    Block (emitK k U ds) (fVeb k (a + x)) ∧ 0 < (emitK k U ds).length ∧
      InPlace (U ++ segK k B (slot U)) (closeAt (emitK k U ds) (feed k (slot (emitK k U ds)))) := by
  induction f generalizing U a b with
  | nil B =>
    rw [emitK, add_zero]
    refine ⟨h, l, .pre ?_ (.refl _)⟩
    rw [← segK_atom k U l]
    exact (List.prefix_append_right_inj _).mpr (segK_mono k (slot U) (block_fronted r lb))
  | @cons B X x y m ds xp v d f ih =>
    obtain ⟨p, ml, z⟩ := digitK k h l r xp v d m
    have lx : 0 < X.length := by
      by_contra! h0
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
      have hr := hasRankRaw_unique v.rank unit.rank
      have hge : (ω : O) ≤ ω * x := Ordinal.le_mul_left ω xp
      exact one_lt_omega0.not_ge (hr ▸ hge)
    obtain ⟨u, lu, w⟩ := ih p ml v lx
    rw [emitK, ← add_assoc]
    exact ⟨u, lu, z.trans w⟩

theorem emitK_spec (k : ℕ) {R U : Pat} {r a : O}
    (hR : Block R r) (fr : InPlace R factorRows)
    (hU : Block U (fVeb k a)) (lU : 0 < U.length)
    (hUp : InPlace factorRows (U ++ segK k U (slot U)))
    {ds : Digits} {y : O} (d : Fits R ds y) (pos : NonemptyDigits ds)
    (yl : y < fVeb k a) :
    Block (emitK k U (weightDigits ds)) (fVeb k (a + y)) ∧
      0 < (emitK k U (weightDigits ds)).length ∧
      InPlace factorRows (closeAt (emitK k U (weightDigits ds))
        (feed k (slot (emitK k U (weightDigits ds))))) := by
  have hU_place : InPlace factorRows U := hUp.trans (.pre (List.prefix_append ..) (.refl _))
  have yl' : (ω : O) * y < fVeb k a := by
    obtain ⟨b, hb⟩ := fVeb_is_eps k a
    rw [hb] at yl ⊢
    have m := isPrincipal_mul_omega0_opow_opow (ε_ b)
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon _) yl
  have qf := weightFits hR fr d (.refl _) pos hU (fr.trans hU_place) yl'
  obtain ⟨hb, hl, hp⟩ := QFits.closeK k qf hU lU hU lU
  exact ⟨hb, hl, hUp.trans hp⟩

/-- One checked level-`k` index step. -/
def stepEmit (k : ℕ) (W : Pat) (f : ℕ) (i : CutAddr) : Option Pat :=
  if (cwalk (RoadCrossRoot.family epsStep i.1) i.2).isSome = true then
    match endpointE epsStep f (stem ++ W), digitsOf epsStep (i.1 + 1) f i with
    | some m, some r => if ltE epsStep i m = true then some (emitK k W (weightDigits r.1)) else none
    | _, _ => none
  else none

/-- One checked `φ(ω, ·)` index step. -/
def stepEmitOm (W : Pat) (f : ℕ) (i : CutAddr) : Option Pat :=
  if (cwalk (RoadCrossRoot.family epsStep i.1) i.2).isSome = true then
    match endpointE epsStep f (stem ++ W), digitsOf epsStep (i.1 + 1) f i with
    | some m, some r => if ltE epsStep i m = true then some (emitOm W r.1) else none
    | _, _ => none
  else none

/-- Uniform descent from level `rest.length` down to level `0`. -/
def descend : List ℕ → Pat → Pat
  | [], U => U
  | x :: rest, U =>
    let k := rest.length
    let j := x.unpair.1
    let f := x.unpair.2.unpair.1
    let i := EpsLow.nameN x.unpair.2.unpair.2
    let W := Product.sequence U (feed (k + 1) (slot U)) j
    match stepEmit k W f i with
    | some U' => descend rest U'
    | none => rootZero

/-- Computable table for all epsilon numbers below `φ(ω, 0)`. -/
def phiOmTab (n : ℕ) : Pat :=
  match lstN n with
  | [] => rootZero
  | x₀ :: rest =>
    let k := rest.length
    let j₀ := x₀.unpair.1
    let f₀ := x₀.unpair.2.unpair.1
    let i₀ := EpsLow.nameN x₀.unpair.2.unpair.2
    let W₀ := Product.sequence atomRows (feed (k + 1) 5) (j₀ + 1)
    match stepEmit k W₀ f₀ i₀ with
    | some U₀ => descend rest U₀
    | none => rootZero

/-- Computable table for all epsilon numbers in `[φ(ω, 0), φ(ω, φ(ω, 0)))`. -/
def hiOmTab (n : ℕ) : Pat :=
  let a := n.unpair.1
  let fOm := a.unpair.1
  let iOm := EpsLow.nameN a.unpair.2
  let rest := lstN n.unpair.2
  match stepEmitOm omegaBase fOm iOm with
  | none => rootZero
  | some U' =>
    match rest with
    | [] => U'
    | x₀ :: tail =>
      let k := tail.length
      let f₀ := x₀.unpair.1
      let i₀ := EpsLow.nameN x₀.unpair.2
      match stepEmit k U' f₀ i₀ with
      | some U₀ => descend tail U₀
      | none => rootZero

/-- Combined computable table for all epsilon numbers below `φ(ω, φ(ω, 0))`. -/
def phiOmTopTab : ℕ → Pat := zipTab phiOmTab hiOmTab


/-! ## Part 4b: Soundness and completeness of `phiOmTab`, `hiOmTab`, and `phiOmTopTab` -/

private theorem ceil_factor (n : ℕ) : InPlace (ceilingRows epsStep n) factorRows :=
  .pre (List.prefix_append ..) (.refl _)

theorem stepEmit_sound {k : ℕ} {W U' : Pat} {c : O} {f : ℕ} {i : CutAddr}
    (hW : Block W (fVeb k c)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ segK k W (slot W)))
    (hs : stepEmit k W f i = some U') :
    ∃ y < fVeb k c,
      Block U' (fVeb k (c + y)) ∧ 0 < U'.length ∧
      InPlace factorRows (closeAt U' (feed k (slot U'))) := by
  unfold stepEmit at hs
  split_ifs at hs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨y, hy⟩ := rQ.ranked
    have hd : denotesE epsStep i y := ⟨Q, hQ, hy⟩
    cases hm : endpointE epsStep f (stem ++ W) with
    | none => simp [hm] at hs
    | some m =>
      rw [hm] at hs
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => simp [hdig] at hs
      | some r =>
        rw [hdig] at hs
        dsimp only at hs
        split_ifs at hs with hlt
        obtain rfl := Option.some.inj hs
        have yl : y < fVeb k c :=
          (comparisonE epsilon_jump hd (endpointE_rank epsilon_jump hm hW.rank)).mp hlt
        have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
        obtain ⟨hb, hl, hp⟩ := emitK_spec k (ceiling_block (support epsilon_jump (i.1 + 1)))
          (ceil_factor _) hW lW hWp hf.fits hf.pos yl
        exact ⟨y, yl, hb, hl, hp⟩

theorem stepEmitOm_sound {W U' : Pat} {a : O} {f : ℕ} {i : CutAddr}
    (hW : Block W (fVebOm a)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ segOmPure W (slot W)))
    (hs : stepEmitOm W f i = some U') :
    ∃ y < fVebOm a,
      Block U' (fVebOm (a + y)) ∧ 0 < U'.length ∧
      InPlace factorRows (U' ++ stepOmPure (slot U')) := by
  unfold stepEmitOm at hs
  split_ifs at hs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨y, hy⟩ := rQ.ranked
    have hd : denotesE epsStep i y := ⟨Q, hQ, hy⟩
    cases hm : endpointE epsStep f (stem ++ W) with
    | none => simp [hm] at hs
    | some m =>
      rw [hm] at hs
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => simp [hdig] at hs
      | some r =>
        rw [hdig] at hs
        dsimp only at hs
        split_ifs at hs with hlt
        obtain rfl := Option.some.inj hs
        have yl : y < fVebOm a :=
          (comparisonE epsilon_jump hd (endpointE_rank epsilon_jump hm hW.rank)).mp hlt
        have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
        obtain ⟨hb, hl, hp⟩ := emitOm_spec (ceiling_block (support epsilon_jump (i.1 + 1)))
          (ceil_factor _) hW lW hWp hf.fits hf.pos yl
        exact ⟨y, yl, hb, hl, hp⟩

theorem descend_ok : ∀ (rest : List ℕ) {U : Pat} {c : O},
    Block U (fVeb rest.length c) → 0 < U.length →
    InPlace factorRows (closeAt U (feed rest.length (slot U))) →
    ∃ a : O, Block (descend rest U) (ε_ a) ∧ InPlace factorRows (Product.advance (descend rest U))
  | [], U, c, hU, _, hp => by
    rw [descend]
    rw [List.length_nil, closeAt_feed_zero] at hp
    exact ⟨c, hU, hp⟩
  | x :: rest, U, c, hU, lU, hp => by
    rw [descend]
    set k := rest.length
    set j := x.unpair.1
    set f := x.unpair.2.unpair.1
    set i := EpsLow.nameN x.unpair.2.unpair.2
    set W := Product.sequence U (feed (k + 1) (slot U)) j
    have hW : Block W (fVeb k (stairK k (fVeb (k + 1) c) j)) := seq_feed_rank k hU lU j
    have lW : 0 < W.length := by simp only [W, Product.sequence, List.length_append]; omega
    have hWp : InPlace factorRows (W ++ segK k W (slot W)) := seq_feed_seg_place k hU lU hp j
    cases hs : stepEmit k W f i with
    | none =>
      refine ⟨0, rootZero_block, ?_⟩
      have h0 : InPlace factorRows (Product.advance (zeroBase 0)) := by
        have hp0 : InPlace factorRows (zeroBase 0 ++ segK 0 (zeroBase 0) (slot (zeroBase 0))) := by
          have := seq_atom_seg_place 0 0
          simpa [Product.sequence, RawTransientClosure.copies_one, zeroBase] using this
        have hpre := QFits.closeK 0 (QFits.nil (zeroBase 0))
          (zeroBase_rank 0) (by decide) (zeroBase_rank 0) (by decide)
        rw [emitK, closeAt_feed_zero] at hpre
        exact hp0.trans hpre.2.2
      rwa [zeroBase_zero] at h0
    | some U' =>
      obtain ⟨_, _, hb, hl, hup⟩ := stepEmit_sound hW lW hWp hs
      exact descend_ok rest hb hl hup

theorem phiOmTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T phiOmTab := by
  intro n
  unfold phiOmTab
  cases hl : lstN n with
  | nil => exact zero_atom g
  | cons x₀ rest =>
    dsimp only
    set k := rest.length
    set j₀ := x₀.unpair.1
    set f₀ := x₀.unpair.2.unpair.1
    set i₀ := EpsLow.nameN x₀.unpair.2.unpair.2
    set W₀ := Product.sequence atomRows (feed (k + 1) 5) (j₀ + 1)
    have hW₀ : Block W₀ (fVeb k (stairK k 0 j₀)) := seq_atom_rank k j₀
    have lW₀ : 0 < W₀.length := by
      simp only [W₀, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
    have hW₀p : InPlace factorRows (W₀ ++ segK k W₀ (slot W₀)) := seq_atom_seg_place k j₀
    cases hs : stepEmit k W₀ f₀ i₀ with
    | none => exact zero_atom g
    | some U₀ =>
      obtain ⟨_, _, hb, hl0, hup⟩ := stepEmit_sound hW₀ lW₀ hW₀p hs
      obtain ⟨a, hba, hadv⟩ := descend_ok rest hb hl0 hup
      exact ⟨a, 0, hba, reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩

theorem hiOmTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T hiOmTab := by
  intro n
  unfold hiOmTab
  dsimp only
  set a := n.unpair.1
  set fOm := a.unpair.1
  set iOm := EpsLow.nameN a.unpair.2
  cases hsom : stepEmitOm omegaBase fOm iOm with
  | none => exact zero_atom g
  | some U' =>
    dsimp only
    obtain ⟨y, _, hU', lU', hU'p⟩ := stepEmitOm_sound omegaBase_rank (by decide) omegaBase_seg_place hsom
    rw [zero_add] at hU'
    cases hrest : lstN n.unpair.2 with
    | nil =>
      have hU'eps : Block U' (ε_ (fVebOm y)) := by
        have hfix := fVeb_fix_fVebOm 0 y
        rwa [← hfix] at hU'
      have hadv := stepOmPure_advance_place hU' lU' hU'p
      exact ⟨fVebOm y, 0, hU'eps,
        reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩
    | cons x₀ tail =>
      dsimp only
      set k := tail.length
      set f₀ := x₀.unpair.1
      set i₀ := EpsLow.nameN x₀.unpair.2
      have hU'k : Block U' (fVeb k (fVebOm y)) := by
        have hfix := fVeb_fix_fVebOm k y
        rwa [← hfix] at hU'
      have hU'kp : InPlace factorRows (U' ++ segK k U' (slot U')) :=
        stepOmPure_segK_place k hU' lU' hU'p
      cases hs : stepEmit k U' f₀ i₀ with
      | none => exact zero_atom g
      | some U₀ =>
        obtain ⟨_, _, hb, hl0, hup⟩ := stepEmit_sound hU'k lU' hU'kp hs
        obtain ⟨b, hbb, hadv⟩ := descend_ok tail hb hl0 hup
        exact ⟨b, 0, hbb,
          reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩

theorem phiOmTopTab_ok : AtomsOk epsStep phiOmTopTab :=
  zipTab_ok (phiOmTab_ok epsilon_jump) (hiOmTab_ok epsilon_jump)

theorem block_le_core {W : Pat} {x : O} (hW : Block W x) (hp : InPlace factorRows W) :
    x ≤ coreBound := by
  obtain ⟨y, l, r⟩ := reach_rank (hp.reaches factor_block) factor_block.rank
  exact (hasRankRaw_unique hW.rank r).trans_le l

theorem stepEmit_complete {k : ℕ} {W : Pat} {c y : O}
    (hW : Block W (fVeb k c)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ segK k W (slot W)))
    (yl : y < fVeb k c) :
    ∃ (f : ℕ) (i : CutAddr) (U' : Pat),
      stepEmit k W f i = some U' ∧
      Block U' (fVeb k (c + y)) ∧ 0 < U'.length ∧
      InPlace factorRows (closeAt U' (feed k (slot U'))) := by
  have hW_place : InPlace factorRows W := hWp.trans (.pre (List.prefix_append ..) (.refl _))
  have hW_core : fVeb k c ≤ coreBound := block_le_core hW hW_place
  obtain ⟨i, di⟩ := (named_iff epsilon_jump).mpr ((yl.trans_le hW_core).trans core_height)
  obtain ⟨N, hN⟩ := endpointE_halts epsilon_jump (n := 0) (P := stem ++ W)
    (InPlace.reaches (.pre (List.prefix_append ..) hW_place) (ceiling_block (support epsilon_jump 0)))
  obtain ⟨M, r, hr⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  have hf := digitsOf_sound epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _)) (hr M le_rfl)
  obtain ⟨Q, hQ, _⟩ := id di
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hN _ (le_max_left N M))
  have hr' : digitsOf epsStep (i.1 + 1) (max N M) i = some r := hr _ (le_max_right N M)
  have lt := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm hW.rank)).mpr yl
  obtain ⟨hb, hl, hp⟩ := emitK_spec k (ceiling_block (support epsilon_jump (i.1 + 1)))
    (ceil_factor _) hW lW hWp hf.fits hf.pos yl
  refine ⟨max N M, i, emitK k W (weightDigits r.1), ?_, hb, hl, hp⟩
  unfold stepEmit
  rw [if_pos (by rw [hQ]; rfl), hm, hr']
  dsimp only
  rw [if_pos lt]

theorem stepEmitOm_complete {W : Pat} {a y : O}
    (hW : Block W (fVebOm a)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ segOmPure W (slot W)))
    (yl : y < fVebOm a) :
    ∃ (f : ℕ) (i : CutAddr) (U' : Pat),
      stepEmitOm W f i = some U' ∧
      Block U' (fVebOm (a + y)) ∧ 0 < U'.length ∧
      InPlace factorRows (U' ++ stepOmPure (slot U')) := by
  have hW_place : InPlace factorRows W := hWp.trans (.pre (List.prefix_append ..) (.refl _))
  have hW_core : fVebOm a ≤ coreBound := block_le_core hW hW_place
  obtain ⟨i, di⟩ := (named_iff epsilon_jump).mpr ((yl.trans_le hW_core).trans core_height)
  obtain ⟨N, hN⟩ := endpointE_halts epsilon_jump (n := 0) (P := stem ++ W)
    (InPlace.reaches (.pre (List.prefix_append ..) hW_place) (ceiling_block (support epsilon_jump 0)))
  obtain ⟨M, r, hr⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  have hf := digitsOf_sound epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _)) (hr M le_rfl)
  obtain ⟨Q, hQ, _⟩ := id di
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hN _ (le_max_left N M))
  have hr' : digitsOf epsStep (i.1 + 1) (max N M) i = some r := hr _ (le_max_right N M)
  have lt := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm hW.rank)).mpr yl
  obtain ⟨hb, hl, hp⟩ := emitOm_spec (ceiling_block (support epsilon_jump (i.1 + 1)))
    (ceil_factor _) hW lW hWp hf.fits hf.pos yl
  refine ⟨max N M, i, emitOm W r.1, ?_, hb, hl, hp⟩
  unfold stepEmitOm
  rw [if_pos (by rw [hQ]; rfl), hm, hr']
  dsimp only
  rw [if_pos lt]

private theorem split_stair_step (k : ℕ) {c z : O}
    (hlo : fVeb k c ≤ z)
    (hhi : z < fVeb k (c + fVeb k c)) :
    (k = 0 → ∀ a, z = ε_ a → ∃ y < fVeb 0 c, fVeb 0 (c + y) = ε_ a) ∧
    (0 < k → ∃ y < fVeb k c, fVeb k (c + y) ≤ z ∧ z < fVeb k (c + y + 1)) := by
  constructor
  · rintro rfl a rfl
    have hca : c ≤ a := (fVeb_normal 0).strictMono.le_iff_le.mp hlo
    have hac : a < c + ε_ c := (fVeb_normal 0).strictMono.lt_iff_lt.mp hhi
    refine ⟨a - c, (Ordinal.sub_lt_of_le hca).mpr hac, ?_⟩
    rw [Ordinal.add_sub_cancel_of_le hca]; rfl
  · intro _
    obtain ⟨y, hy1, hy_lo, hy_hi⟩ := veb_interval k hlo hhi (fVeb_isSuccLimit k c)
    have hylt : y < fVeb k c := (lt_add_one y).trans_le hy1
    rw [← add_assoc] at hy_hi
    exact ⟨y, hylt, hy_lo, hy_hi⟩

theorem descend_complete : ∀ (k : ℕ) {U : Pat} {d a : O},
    Block U (fVeb k d) → 0 < U.length →
    InPlace factorRows (closeAt U (feed k (slot U))) →
    (k = 0 → fVeb 0 d = ε_ a) →
    (0 < k → fVeb k d ≤ ε_ a ∧ ε_ a < fVeb k (d + 1)) →
    ∃ rest : List ℕ, rest.length = k ∧ Block (descend rest U) (ε_ a)
  | 0, U, d, a, hU, _, _, h0, _ => by
    refine ⟨[], rfl, ?_⟩
    rw [descend, ← h0 rfl]
    exact hU
  | k + 1, U, d, a, hU, lU, hp, _, hpos => by
    classical
    obtain ⟨hlo, hhi⟩ := hpos (Nat.succ_pos k)
    have hsup := iSup_fVeb_stairK_succ k d
    have hlt_sup : ε_ a < ⨆ j : ℕ, fVeb k (stairK k (fVeb (k + 1) d) j) := by
      rw [← hsup] at hhi
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hhi
      exact hm.trans_le (Ordinal.le_iSup _ (2 ^ (m + 1)))
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
    have hex : ∃ j : ℕ, ε_ a < fVeb k (stairK k (fVeb (k + 1) d) j) := ⟨m, hm⟩
    set j0 := Nat.find hex
    have hj0_lt : ε_ a < fVeb k (stairK k (fVeb (k + 1) d) j0) := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      by_contra h0
      have heq0 : j0 = 0 := by omega
      rw [heq0, stairK_zero, fVeb_fix] at hj0_lt
      exact absurd hlo (not_le.mpr hj0_lt)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0_pos)
    have hj_lo : fVeb k (stairK k (fVeb (k + 1) d) j) ≤ ε_ a :=
      not_lt.mp (Nat.find_min hex (m := j) (by omega))
    have hj_hi : ε_ a < fVeb k (stairK k (fVeb (k + 1) d) j +
        fVeb k (stairK k (fVeb (k + 1) d) j)) := by
      rwa [hj, stairK_succ] at hj0_lt
    set c : O := stairK k (fVeb (k + 1) d) j
    set W : Pat := Product.sequence U (feed (k + 1) (slot U)) j
    have hW : Block W (fVeb k c) := seq_feed_rank k hU lU j
    have lW : 0 < W.length := by simp only [W, Product.sequence, List.length_append]; omega
    have hWp : InPlace factorRows (W ++ segK k W (slot W)) := seq_feed_seg_place k hU lU hp j
    have hsplit := split_stair_step k hj_lo hj_hi
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨y, yl, hy_eq⟩ := hsplit.1 rfl a rfl
      obtain ⟨f, i, U', hs, hU', _, _⟩ := stepEmit_complete hW lW hWp yl
      refine ⟨[Nat.pair j (Nat.pair f (Encodable.encode i))], rfl, ?_⟩
      have e' : EpsLow.nameN (Encodable.encode i) = i := by rw [EpsLow.nameN, Encodable.encodek]; rfl
      rw [descend]
      dsimp only [W] at hs
      simp only [List.length_nil, Nat.unpair_pair, e', hs, descend]
      rwa [hy_eq] at hU'
    · obtain ⟨y, yl, hy_lo, hy_hi⟩ := hsplit.2 hkpos
      obtain ⟨f, i, U', hs, hU', lU', hU'p⟩ := stepEmit_complete hW lW hWp yl
      obtain ⟨rest, hlen, hdesc⟩ := descend_complete k hU' lU' hU'p
        (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy_lo, hy_hi⟩)
      refine ⟨Nat.pair j (Nat.pair f (Encodable.encode i)) :: rest, by simp [hlen], ?_⟩
      have e' : EpsLow.nameN (Encodable.encode i) = i := by rw [EpsLow.nameN, Encodable.encodek]; rfl
      rw [descend]
      dsimp only [W] at hs
      simp only [hlen, Nat.unpair_pair, e', hs]
      exact hdesc

theorem phiOmTab_all {a : O} (hi : ε_ a < phiOmega) :
    ∃ n : ℕ, Block (phiOmTab n) (ε_ a) := by
  classical
  have hge0 : fVeb 0 0 ≤ ε_ a := (fVeb_normal 0).monotone zero_le
  obtain ⟨m0, hm0⟩ := Ordinal.lt_iSup_iff.mp hi
  have hexm : ∃ m : ℕ, ε_ a < fVeb m 0 := ⟨m0, hm0⟩
  set m := Nat.find hexm
  have hm_lt : ε_ a < fVeb m 0 := Nat.find_spec hexm
  have hm_pos : 0 < m := by
    by_contra h0
    have heq0 : m = 0 := by omega
    rw [heq0] at hm_lt
    exact absurd hge0 (not_le.mpr hm_lt)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hk_lo : fVeb k 0 ≤ ε_ a := not_lt.mp (Nat.find_min hexm (m := k) (by omega))
  have hk_hi : ε_ a < fVeb (k + 1) 0 := by rwa [hk] at hm_lt
  have hsup := iSup_fVeb_stairK_zero k
  have hlt_s : ε_ a < ⨆ j : ℕ, fVeb k (stairK k 0 j) := by
    rw [← hsup] at hk_hi
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hk_hi
    exact hn.trans_le (Ordinal.le_iSup _ (2 ^ (n + 1) - 1))
  obtain ⟨j1, hj1⟩ := Ordinal.lt_iSup_iff.mp hlt_s
  have hexj : ∃ j : ℕ, ε_ a < fVeb k (stairK k 0 j) := ⟨j1, hj1⟩
  set r0 := Nat.find hexj
  have hr0_lt : ε_ a < fVeb k (stairK k 0 r0) := Nat.find_spec hexj
  have hr0_pos : 0 < r0 := by
    by_contra h0
    have heq0 : r0 = 0 := by omega
    rw [heq0, stairK_zero] at hr0_lt
    exact absurd hk_lo (not_le.mpr hr0_lt)
  obtain ⟨j₀, hj₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0_pos)
  have hj₀_lo : fVeb k (stairK k 0 j₀) ≤ ε_ a := not_lt.mp (Nat.find_min hexj (m := j₀) (by omega))
  have hj₀_hi : ε_ a < fVeb k (stairK k 0 j₀ + fVeb k (stairK k 0 j₀)) := by
    rwa [hj₀, stairK_succ] at hr0_lt
  set c₀ : O := stairK k 0 j₀
  set W₀ : Pat := Product.sequence atomRows (feed (k + 1) 5) (j₀ + 1)
  have hW₀ : Block W₀ (fVeb k c₀) := seq_atom_rank k j₀
  have lW₀ : 0 < W₀.length := by
    simp only [W₀, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
  have hW₀p : InPlace factorRows (W₀ ++ segK k W₀ (slot W₀)) := seq_atom_seg_place k j₀
  have hsplit := split_stair_step k hj₀_lo hj₀_hi
  have hbuild : ∃ (f₀ : ℕ) (i₀ : CutAddr) (rest : List ℕ), rest.length = k ∧
      match stepEmit k W₀ f₀ i₀ with
      | some U₀ => Block (descend rest U₀) (ε_ a)
      | none => False := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨y₀, yl₀, hy₀_eq⟩ := hsplit.1 rfl a rfl
      obtain ⟨f₀, i₀, U₀, hs, hU₀, _, _⟩ := stepEmit_complete hW₀ lW₀ hW₀p yl₀
      refine ⟨f₀, i₀, [], rfl, ?_⟩
      simp only [hs, descend]
      rwa [hy₀_eq] at hU₀
    · obtain ⟨y₀, yl₀, hy₀_lo, hy₀_hi⟩ := hsplit.2 hkpos
      obtain ⟨f₀, i₀, U₀, hs, hU₀, lU₀, hU₀p⟩ := stepEmit_complete hW₀ lW₀ hW₀p yl₀
      obtain ⟨rest, hlen, hdesc⟩ := descend_complete k hU₀ lU₀ hU₀p
        (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy₀_lo, hy₀_hi⟩)
      refine ⟨f₀, i₀, rest, hlen, ?_⟩
      simp only [hs]
      exact hdesc
  obtain ⟨f₀, i₀, rest, hlen, hres⟩ := hbuild
  let x₀ : ℕ := Nat.pair j₀ (Nat.pair f₀ (Encodable.encode i₀))
  refine ⟨Encodable.encode (x₀ :: rest), ?_⟩
  have hlst : lstN (Encodable.encode (x₀ :: rest)) = x₀ :: rest := by
    rw [lstN, Encodable.encodek]; rfl
  have e' : EpsLow.nameN (Encodable.encode i₀) = i₀ := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  unfold phiOmTab
  rw [hlst]
  simp only [hlen, x₀, Nat.unpair_pair, e']
  cases hs : stepEmit k W₀ f₀ i₀ with
  | none => rw [hs] at hres; exact False.elim hres
  | some U₀ => rw [hs] at hres; exact hres

theorem hiOmTab_all {a : O} (hlo : phiOmega ≤ ε_ a) (hhi : ε_ a < phiOmTop) :
    ∃ n : ℕ, Block (hiOmTab n) (ε_ a) := by
  classical
  have hlo' : fVebOm 0 ≤ ε_ a := by rwa [fVebOm_zero]
  have hhi' : ε_ a < fVebOm (0 + phiOmega) := by simpa [phiOmTop] using hhi
  obtain ⟨y, hy1, hy_lo, hy_hi⟩ := vebOm_interval hlo' hhi' phiOmega_isSuccLimit
  rw [zero_add] at hy_lo hy_hi
  have hylt : y < fVebOm 0 := by rw [fVebOm_zero]; exact (lt_add_one y).trans_le hy1
  obtain ⟨fOm, iOm, U', hsom, hU', lU', hU'p⟩ :=
    stepEmitOm_complete omegaBase_rank (by decide) omegaBase_seg_place hylt
  rw [zero_add] at hU'
  have eOm : EpsLow.nameN (Encodable.encode iOm) = iOm := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  rcases eq_or_lt_of_le hy_lo with heq | hlt
  · refine ⟨Nat.pair (Nat.pair fOm (Encodable.encode iOm)) (Encodable.encode ([] : List ℕ)), ?_⟩
    have hlst : lstN (Encodable.encode ([] : List ℕ)) = [] := by
      rw [lstN, Encodable.encodek]; rfl
    unfold hiOmTab
    simp only [Nat.unpair_pair, eOm, hsom, hlst]
    rwa [heq] at hU'
  · rw [← iSup_fVeb_double_fVebOm y] at hy_hi
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hy_hi
    have hU'k : Block U' (fVeb k (fVebOm y)) := by
      have hfix := fVeb_fix_fVebOm k y
      rwa [← hfix] at hU'
    have hU'kp : InPlace factorRows (U' ++ segK k U' (slot U')) :=
      stepOmPure_segK_place k hU' lU' hU'p
    have hk_lo : fVeb k (fVebOm y) ≤ ε_ a := by rwa [fVeb_fix_fVebOm k y]
    have hk_hi : ε_ a < fVeb k (fVebOm y + fVeb k (fVebOm y)) := by rwa [fVeb_fix_fVebOm k y]
    have hsplit := split_stair_step k hk_lo hk_hi
    have hbuild : ∃ (f₀ : ℕ) (i₀ : CutAddr) (tail : List ℕ), tail.length = k ∧
        match stepEmit k U' f₀ i₀ with
        | some U₀ => Block (descend tail U₀) (ε_ a)
        | none => False := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · obtain ⟨y₀, yl₀, hy₀_eq⟩ := hsplit.1 rfl a rfl
        obtain ⟨f₀, i₀, U₀, hs, hU₀, _, _⟩ := stepEmit_complete hU'k lU' hU'kp yl₀
        refine ⟨f₀, i₀, [], rfl, ?_⟩
        simp only [hs, descend]
        rwa [hy₀_eq] at hU₀
      · obtain ⟨y₀, yl₀, hy₀_lo, hy₀_hi⟩ := hsplit.2 hkpos
        obtain ⟨f₀, i₀, U₀, hs, hU₀, lU₀, hU₀p⟩ := stepEmit_complete hU'k lU' hU'kp yl₀
        obtain ⟨tail, hlen, hdesc⟩ := descend_complete k hU₀ lU₀ hU₀p
          (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy₀_lo, hy₀_hi⟩)
        refine ⟨f₀, i₀, tail, hlen, ?_⟩
        simp only [hs]
        exact hdesc
    obtain ⟨f₀, i₀, tail, hlen, hres⟩ := hbuild
    let x₀ : ℕ := Nat.pair f₀ (Encodable.encode i₀)
    refine ⟨Nat.pair (Nat.pair fOm (Encodable.encode iOm)) (Encodable.encode (x₀ :: tail)), ?_⟩
    have hlst : lstN (Encodable.encode (x₀ :: tail)) = x₀ :: tail := by
      rw [lstN, Encodable.encodek]; rfl
    have e₀ : EpsLow.nameN (Encodable.encode i₀) = i₀ := by
      rw [EpsLow.nameN, Encodable.encodek]; rfl
    unfold hiOmTab
    simp only [Nat.unpair_pair, eOm, hsom, hlst, hlen, x₀, e₀]
    cases hs : stepEmit k U' f₀ i₀ with
    | none => rw [hs] at hres; exact False.elim hres
    | some U₀ => rw [hs] at hres; exact hres

theorem phiOmTopTab_all {a : O} (hi : ε_ a < phiOmTop) :
    ∃ n : ℕ, Block (phiOmTopTab n) (ε_ a) := by
  rcases lt_or_ge (ε_ a) phiOmega with h | h
  · obtain ⟨n, b⟩ := phiOmTab_all h
    exact ⟨2 * n, by rw [phiOmTopTab, zipTab_left]; exact b⟩
  · obtain ⟨n, b⟩ := hiOmTab_all h hi
    exact ⟨2 * n + 1, by rw [phiOmTopTab, zipTab_right]; exact b⟩

/-! ## Part 4c: Computability of `phiOmTopTab` -/

@[rcomp] theorem c_vebFeed : Computable fun p : ℕ × ℕ => feed p.1 p.2 := by
  comp_rec fun p => p.1

@[rcomp] theorem c_segK : Computable fun p : ℕ × Pat × ℕ => segK p.1 p.2.1 p.2.2 := by
  have h : (fun p : ℕ × Pat × ℕ => segK p.1 p.2.1 p.2.2) =
      fun p => placed (feed p.1) p.2.1 p.2.2 := rfl
  rw [h]; comp

@[rcomp] theorem c_stepOmPure : Computable fun p : ℕ => stepOmPure p := by comp

@[rcomp] theorem c_segOmPure : Computable fun p : Pat × ℕ => segOmPure p.1 p.2 := by
  have h : (fun p : Pat × ℕ => segOmPure p.1 p.2) =
      fun p => placed stepOmPure p.1 p.2 := rfl
  rw [h]; comp

@[rcomp] theorem c_emitOm : Computable fun p : Pat × Digits => emitOm p.1 p.2 := by
  comp_rec fun p => p.2.length

@[rcomp] theorem c_emitK : Computable fun p : ℕ × Pat × Digits => emitK p.1 p.2.1 p.2.2 := by
  comp_rec fun p => p.2.2.length

@[rcomp] theorem c_stepEmit : Computable fun p : ℕ × Pat × ℕ × CutAddr =>
    stepEmit p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp

@[rcomp] theorem c_stepEmitOm : Computable fun p : Pat × ℕ × CutAddr =>
    stepEmitOm p.1 p.2.1 p.2.2 := by comp

@[rcomp] theorem c_descend : Computable fun p : List ℕ × Pat => descend p.1 p.2 := by
  comp_rec fun p => p.1.length

theorem phiOmTab_computable : Computable phiOmTab := by
  have h : Computable fun p : ℕ => phiOmTab p := by comp
  exact h

theorem hiOmTab_computable : Computable hiOmTab := by
  have h : Computable fun p : ℕ => hiOmTab p := by comp
  exact h

theorem phiOmTopTab_computable : Computable phiOmTopTab :=
  zipTab_comp phiOmTab_computable hiOmTab_computable

/-- **The table for all epsilon numbers below `φ(ω, φ(ω, 0))`**: computable, entries allowed
at every supported base, and every epsilon number below `φ(ω, φ(ω, 0))` is reached. -/
theorem phiOmTopTab_spec : Computable phiOmTopTab ∧ AtomsOk epsStep phiOmTopTab ∧
    ∀ a : O, ε_ a < phiOmTop → ∃ n, Block (phiOmTopTab n) (ε_ a) :=
  ⟨phiOmTopTab_computable, phiOmTopTab_ok, fun _ => phiOmTopTab_all⟩

/-! ## Part 5: Joined table `tabTrans`, closure, operations, and `NamesC` reduction -/

/-- Joined table combining `tabW` (below `ζ_ω` and `≥ coreBound`) with `phiOmTopTab`
(below `φ(ω, φ(ω, 0))`). -/
def tabTrans : ℕ → Pat := zipTab tabW phiOmTopTab

theorem tabTrans_ok : AtomsOk epsStep tabTrans :=
  zipTab_ok tabW_ok phiOmTopTab_ok

/-- **A computable table for all epsilon numbers below `H` except those in `[φ(ω, φ(ω, 0)), coreBound)`.** -/
theorem tabTrans_spec : Computable tabTrans ∧ AtomsOk epsStep tabTrans ∧
    ∀ a : O, ε_ a < height εF →
      ε_ a < phiOmTop ∨ coreBound ≤ ε_ a →
      ∃ n, Block (tabTrans n) (ε_ a) := by
  refine ⟨zipTab_comp tabW_spec.1 phiOmTopTab_computable, tabTrans_ok, fun a hi h => ?_⟩
  rcases h with h | h
  · obtain ⟨n, b⟩ := phiOmTopTab_all h
    exact ⟨2 * n + 1, by rw [tabTrans, zipTab_right]; exact b⟩
  · obtain ⟨n, b⟩ := tabW_spec.2.2 a hi (.inr h)
    exact ⟨2 * n, by rw [tabTrans, zipTab_left]; exact b⟩

theorem cl_below_phiOmTop {x : O} (h : x < phiOmTop) : Cl tabTrans x :=
  cl_interval (fun x l e => by
    obtain ⟨a, rfl⟩ := eps_index e
    obtain ⟨n, b⟩ := tabTrans_spec.2.2 a
      (l.trans_le (phiOmTop_lt_core.le.trans core_height.le))
      (.inl l)
    exact .atom b) h

/-- **Product and power on names below `φ(ω, φ(ω, 0))`**: all large budgets settle on the right name. -/
theorem op_below_phiOmTop (o : Compose.Op) {i j : CutAddr} {x y : O}
    (dx : denotesE epsStep i x) (dy : denotesE epsStep j y)
    (hx : x < phiOmTop) (hy : y < phiOmTop) :
    ∃ k, Walk.Settles (fun f => opR epsStep tabTrans o f i j) k ∧ denotesE epsStep k (o.ord x y) :=
  opR_settles tabTrans_ok epsilon_jump o dx dy (cl_below_phiOmTop hx) (cl_below_phiOmTop hy)

theorem clTrans {x : O} (h : Cl tabW x) : Cl tabTrans x :=
  h.mono fun k _ b => .atom (k := 2 * k) (by rw [tabTrans, zipTab_left]; exact b)

theorem blkTrans {U : Pat} (h : BlkA tabW U) : BlkA tabTrans U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (clTrans hx) (clTrans hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (clTrans hx) (clTrans hy) l
  | self _ a hx l u => exact .self u a (clTrans hx) l

/-- The joined table `tabTrans` preserves every tape in `NamedC tabW`. -/
theorem named_tabTrans {P : Pat} (h : NamedC tabW P) : NamedC tabTrans P :=
  h.mono fun _ h => h.imp id fun ⟨U, e, h⟩ => ⟨U, e, blkTrans h⟩

/-- **Names on the class `NamedC tabTrans`.** -/
theorem names_tabTrans : Open.Names (NamedC tabTrans) :=
  GeminiCrossRootNamesBridge.names_namedC_of_computable tabTrans_spec.1 tabTrans_ok

/-- **What remains for `NamesC` after `tabTrans`**: a computable table with allowed entries
for the epsilon numbers in `[φ(ω, φ(ω, 0)), coreBound)`. -/
theorem namesC_of_phiOmTop_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a : O, phiOmTop ≤ ε_ a → ε_ a < coreBound →
      ∃ n, Block (B n) (ε_ a)) : NamesC := by
  obtain ⟨B, c, ok, all⟩ := h
  refine namesC_of_zetaOm_gap ⟨zipTab phiOmTopTab B, zipTab_comp phiOmTopTab_computable c,
    zipTab_ok phiOmTopTab_ok ok, fun a _ hi => ?_⟩
  rcases lt_or_ge (ε_ a) phiOmTop with l | l
  · obtain ⟨n, b⟩ := phiOmTopTab_all l
    exact ⟨2 * n, by rw [zipTab_left]; exact b⟩
  · obtain ⟨n, b⟩ := all a l hi
    exact ⟨2 * n + 1, by rw [zipTab_right]; exact b⟩

end LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite

#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.omegaBase_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.omegaTop_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTop_lt_core
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.emitOm_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_all
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_computable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.phiOmTopTab_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.tabTrans_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.op_below_phiOmTop
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.named_tabTrans
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.names_tabTrans
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite.namesC_of_phiOmTop_gap
