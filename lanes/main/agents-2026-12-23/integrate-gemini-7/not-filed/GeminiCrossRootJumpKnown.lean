import LogicUnity.CrossRepo.RoadCrossRootJump
import LogicUnity.CrossRepo.RoadCrossRootPlainRunJointProof
/-!
# CROSS-ROOT: unconditional jump on known epsilon numbers, and no next-epsilon from arithmetic alone

Resolves the open sub-items of `jump-on-names/NOTE.md` (blocked Row 1 / `HANDOVER.md` §8(a)):

1. **`am_program_uncond`**: computes a `CutAddr` name for `am k n` for every `(k, n) : ℕ × ℕ`
   without `NamesC`, using unconditional arithmetic on `OrdZ` (`PlainJoint.jointPrograms`)
   and `PlainArith.omega_program`.
2. **`run_program_table`** and **`jump_table_uncond`**: unconditional index-run and jump
   programs certified by any computable table `T : ℕ → Pat` with `AtomsOk epsStep T`,
   replacing the `NamesC` epsilon-test `ord3 (p (w, m), m) == 1` by comparison against `T k`.
3. **`jump_known_top`**: instantiates `jump_table_uncond` at `tabTrans`, giving an unconditional
   `Partrec` program for `JumpP` that is never wrong and halts on every `x` below `ε_0` or whose
   last epsilon number `ε_a ≤ x < ε_(a+1)` lies outside `[φ(ω, φ(ω, 0)), coreBound)`.
4. **`no_next_of_arith`**: formalizes Point 3 of `jump-on-names/NOTE.md`: constructs a computable
   ordinal notation system surjecting onto `{α : O | α < ε_(ω^2)}` with computable `<`, `+`, `*`,
   `^` on which no `Computable` function computes the next epsilon number.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

namespace LogicUnity.CrossRepo.GeminiCrossRootJumpKnown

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
open GeminiCrossRootEpsTransfinite
open RoadCrossRoot.NOrdE (ix ix_lt lt_iff ix_cases ix_of am JumpP NextP)
open RoadCrossRoot.CtoA (low ex_name eq_of eq_self lt_of ord_lt beq_comp om_low)
open RoadCrossRoot.Plain.PlainArith (total_search ord3 ord3_computable sum_program omega_program zero_name)
open RoadCrossRoot.Plain (PlainRank)
open RoadCrossRoot.Plain.PlainJoint (OrdZ jointPrograms jointArith z_iff z_rank z_to_k)
open RoadCrossRoot.Jump (tape Start Starts starts_known runR runR_computable runR_sound runR_halts
  seen seen_computable pre_reach add_eps am_eps)
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep

/-! ## Part 1: Unconditional `am_program_uncond` (no `NamesC`) -/

private theorem omega_opow_omega_mul_lt_eps0 (k : ℕ) : (ω : O) ^ ((ω : O) * (k : O)) < ε_ (0 : O) := by
  have hk : (ω : O) * (k : O) < ε_ (0 : O) := by
    have m := isPrincipal_mul_omega0_opow_opow (ε_ (0 : O))
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon 0) ((natCast_lt_omega0 k).trans (omega0_lt_epsilon 0))
  calc (ω : O) ^ ((ω : O) * (k : O)) < ω ^ (ε_ (0 : O)) := (isNormal_opow one_lt_omega0).strictMono hk
    _ = ε_ (0 : O) := omega0_opow_epsilon 0

private theorem eps0_lt_eps_ww : ε_ (0 : O) < ε_ ((ω : O) ^ (ω : O)) :=
  (isNormal_veblen 1).strictMono (opow_pos (ω : O) omega0_pos)

/-- Unconditional computable names for `ω ^ (ω * k)` (`k : ℕ`), without `NamesC`. -/
theorem omega_mul_pow_program_uncond :
    ∃ f : ℕ → CutAddr, Computable f ∧ ∀ k : ℕ, Nm (f k) ((ω : O) ^ ((ω : O) * (k : O))) := by
  obtain ⟨fm, cfm, hdom, hres⟩ := jointPrograms.2.1
  have h1Z : Plain.PlainJoint.RankZ 1 := by
    have h := jointArith.2.2.1 1 0
      ((one_lt_omega0.trans (omega0_lt_epsilon 0)).trans eps0_lt_eps_ww)
      ((omega0_pos.trans (omega0_lt_epsilon 0)).trans eps0_lt_eps_ww)
    simpa only [opow_zero] using h
  have hwwZ : Plain.PlainJoint.RankZ ((ω : O) ^ (ω : O)) :=
    jointArith.2.2.1 ω ω
      ((omega0_lt_epsilon 0).trans eps0_lt_eps_ww)
      ((omega0_lt_epsilon 0).trans eps0_lt_eps_ww)
  obtain ⟨P1, hP1Z, hP1r⟩ := h1Z
  obtain ⟨Pww, hPwwZ, hPwwr⟩ := hwwZ
  let stepMul : ℕ × (ℕ × Pat) →. Pat := fun q => fm (q.2.2, Pww)
  have hstepMul : Partrec stepMul :=
    cfm.comp ((Computable.snd.comp .snd).pair (Computable.const Pww))
  let powZ : ℕ →. Pat := fun k =>
    Nat.rec (motive := fun _ => Part Pat) (Part.some P1) (fun _ acc => acc.bind fun P => fm (P, Pww)) k
  have hpowZ_rec : Partrec powZ := by
    refine (Partrec.nat_rec (f := fun n : ℕ => n) (g := fun _ => Part.some P1)
      (h := fun (_ : ℕ) (q : ℕ × Pat) => fm (q.2, Pww))
      Computable.id (Computable.const P1).partrec hstepMul.to₂).of_eq fun k => ?_
    induction k with
    | zero => rfl
    | succ k ih =>
      show Part.bind (Nat.rec (motive := fun _ => Part Pat) (Part.some P1) _ k) (fun P => fm (P, Pww)) =
        (powZ k).bind (fun P => fm (P, Pww))
      rw [← ih]
  have hpowZ_spec : ∀ k : ℕ, ∃ P, P ∈ powZ k ∧ Plain.PlainJoint.OrdZ P ∧ PlainRank P ((ω : O) ^ ((ω : O) * (k : O))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨P1, Part.mem_some _, hP1Z, ?_⟩
      simpa only [Nat.cast_zero, mul_zero, opow_zero] using hP1r
    | succ k ih =>
      obtain ⟨P, hPmem, hPZ, hPr⟩ := ih
      have hlt : (ω : O) ^ ((ω : O) * (k : O)) < ε_ ((ω : O) ^ (ω : O)) :=
        (omega_opow_omega_mul_lt_eps0 k).trans eps0_lt_eps_ww
      have hrz : Plain.PlainJoint.RankZ ((ω : O) ^ ((ω : O) * (k : O)) * (ω : O) ^ (ω : O)) :=
        (jointArith.2.1 _ _ ⟨P, hPZ, hPr⟩ ⟨Pww, hPwwZ, hPwwr⟩).mpr (Or.inl hlt)
      have hdom' : (fm (P, Pww)).Dom := (hdom P Pww _ _ hPZ hPwwZ hPr hPwwr).mpr hrz
      obtain ⟨Q, hQmem⟩ := Part.dom_iff_mem.mp hdom'
      obtain ⟨_, _, hQZ, x, y, hx, hy, hQr⟩ := hres P Pww Q hQmem
      have ex : x = (ω : O) ^ ((ω : O) * (k : O)) :=
        hasRankRaw_unique ((z_rank (z_iff.mp hPZ)).mp hx) ((z_rank (z_iff.mp hPZ)).mp hPr)
      have ey : y = (ω : O) ^ (ω : O) :=
        hasRankRaw_unique ((z_rank (z_iff.mp hPwwZ)).mp hy) ((z_rank (z_iff.mp hPwwZ)).mp hPwwr)
      refine ⟨Q, Part.mem_bind hPmem hQmem, hQZ, ?_⟩
      dsimp only at hQr
      rw [ex, ey, ← opow_add, ← mul_add_one, ← Nat.cast_succ] at hQr
      exact hQr
  let toCut : Pat →. CutAddr := Open.run (nameCl tabS)
  have htoCut : Partrec toCut := run_partrec nameCl_computable
  let fPart : ℕ →. CutAddr := fun k => (powZ k).bind toCut
  have hfPart : Partrec fPart := hpowZ_rec.bind (htoCut.comp Computable.snd).to₂
  have hfDom : ∀ k : ℕ, (fPart k).Dom := fun k => by
    obtain ⟨P, hPmem, hPZ, _⟩ := hpowZ_spec k
    have hK : Gen.OrdK P := RoadCrossRoot.Plain.PlainMain.ordK_eq ▸ z_to_k hPZ
    obtain ⟨s, hs⟩ := (hK.named (A := tabS)).hasN tabS_ok
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    have hdomTo : (toCut P).Dom := Nat.rfindOpt_dom.mpr ⟨s, i, hi⟩
    obtain ⟨j, hj⟩ := Part.dom_iff_mem.mp hdomTo
    exact Part.dom_iff_mem.mpr ⟨j, Part.mem_bind hPmem hj⟩
  obtain ⟨z0, _⟩ := zero_name
  obtain ⟨f, cf, hf⟩ := RoadCrossRoot.NOrdE.total_of_partial (t := fun _ : ℕ => true) hfPart
    (Computable.const true) z0 (fun k _ => hfDom k)
  refine ⟨f, cf, fun k => ?_⟩
  have hmem : f k ∈ fPart k := hf k rfl
  obtain ⟨P, hPmem, hPcut⟩ := Part.mem_bind_iff.mp hmem
  obtain ⟨P', hP'mem, hPZ, hPr⟩ := hpowZ_spec k
  have hPe : P = P' := Part.mem_unique hPmem hP'mem
  subst hPe
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hPcut
  obtain ⟨_, x, hx, hnm⟩ := nameCl_sound tabS_ok hs
  have hrP : HasRankRaw P ((ω : O) ^ ((ω : O) * (k : O))) := (z_rank (z_iff.mp hPZ)).mp hPr
  rwa [hasRankRaw_unique hx hrP] at hnm

/-- **Unconditional `am_program`**: a `Computable` function giving a `CutAddr` name for `am k n`,
without `NamesC`. -/
theorem am_program_uncond : ∃ g : ℕ × ℕ → CutAddr, Computable g ∧ ∀ k n, Nm (g (k, n)) (am k n) := by
  obtain ⟨f, cf, hf⟩ := omega_mul_pow_program_uncond
  obtain ⟨M, cM, hM⟩ := omega_program
  obtain ⟨z0, hz0⟩ := zero_name
  have cit : Computable fun q : ℕ × ℕ => M^[q.2] (f q.1) :=
    (iterate_comp cM).comp ((cf.comp .fst).pair .snd)
  refine ⟨fun q => cond (q.1 + q.2 == 0) z0 (M^[q.2] (f q.1)),
    Computable.cond (beq_comp (Primrec.nat_add.to_comp.comp .fst .snd) 0)
      (Computable.const z0) cit, fun k n => ?_⟩
  unfold am
  dsimp only
  have hstep : ∀ n : ℕ, Nm (M^[n] (f k)) ((ω : O) ^ ((ω : O) * (k : O) + (n : O))) := fun n => by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply, Nat.cast_zero, add_zero] using hf k
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc, opow_add, opow_one]
      exact hM _ _ ih trivial
  by_cases h : k = 0 ∧ n = 0
  · rw [if_pos h, h.1, h.2]; exact hz0
  · rw [if_neg h, show (k + n == 0) = false from beq_eq_false_iff_ne.mpr (by omega), cond_false]
    exact hstep n

/-! ## Part 2: Unconditional `run_program_table`, `jump_table_uncond`, and `jump_known_top` -/

/-- Index runs certified by any computable table `T` with `AtomsOk epsStep T`, without `NamesC`. -/
theorem run_program_table {T : ℕ → Pat} (cT : Computable T) (okT : AtomsOk epsStep T) :
    ∃ R : (ℕ × ℕ) × (Bool × Pat) × CutAddr → Option CutAddr, Computable R ∧
    (∀ s r t W i u, R ((s, r), (t, W), i) = some u →
      ∃ d y, Start t W d ∧ Nm i y ∧ y < ε_ d ∧ Nm u (ε_ (d + y))) ∧
    ∀ t W d k i y, Start t W d → Block (T k) (ε_ d) → Nm i y → y < ε_ d →
      ∃ N, ∀ s, N ≤ s → ∃ u, R ((s, k), (t, W), i) = some u := by
  have cApp : Computable fun P : Pat => stem ++ P :=
    Primrec.list_append.to_comp.comp (Computable.const stem) Computable.id
  have cNC : Computable fun q : ℕ × Pat => nameCl tabS q.1 (stem ++ q.2) :=
    nameCl_computable.comp Computable.fst (cApp.comp .snd)
  have cm : Computable fun q : (ℕ × ℕ) × (Bool × Pat) × CutAddr =>
      nameCl tabS q.1.1 (stem ++ q.2.1.2) :=
    cNC.comp ((Computable.fst.comp .fst).pair (Computable.snd.comp (Computable.fst.comp .snd)))
  have cm' : Computable fun q : (ℕ × ℕ) × (Bool × Pat) × CutAddr =>
      nameCl tabS q.1.1 (stem ++ T q.1.2) :=
    cNC.comp ((Computable.fst.comp .fst).pair (cT.comp (Computable.snd.comp .fst)))
  have cseen : Computable fun q : (ℕ × ℕ) × (Bool × Pat) × CutAddr =>
      seen q.1.1 q.2.1.1 q.2.1.2 :=
    seen_computable.comp ((Computable.fst.comp .fst).pair .snd)
  have crun : Computable fun q : (ℕ × ℕ) × (Bool × Pat) × CutAddr =>
      runR q.1.1 q.2.1.1 q.2.1.2 q.2.2 :=
    runR_computable.comp ((Computable.fst.comp .fst).pair .snd)
  let R : (ℕ × ℕ) × (Bool × Pat) × CutAddr → Option CutAddr := fun q =>
    (nameCl tabS q.1.1 (stem ++ q.2.1.2)).bind fun m =>
    (nameCl tabS q.1.1 (stem ++ T q.1.2)).bind fun m' =>
    cond (seen q.1.1 q.2.1.1 q.2.1.2 && ord3 (m, m') == 1)
      (runR q.1.1 q.2.1.1 q.2.1.2 q.2.2) none
  have cR : Computable R := by
    have last : Computable fun q : (((ℕ × ℕ) × (Bool × Pat) × CutAddr) × CutAddr) × CutAddr =>
        cond (seen q.1.1.1.1 q.1.1.2.1.1 q.1.1.2.1.2 && ord3 (q.1.2, q.2) == 1)
          (runR q.1.1.1.1 q.1.1.2.1.1 q.1.1.2.1.2 q.1.1.2.2) none :=
      Computable.cond
        (Primrec.and.to_comp.comp
          (cseen.comp (Computable.fst.comp .fst))
          (beq_comp (ord3_computable.comp ((Computable.snd.comp .fst).pair .snd)) 1))
        (crun.comp (Computable.fst.comp .fst))
        (Computable.const none)
    have mid : Computable fun q : ((ℕ × ℕ) × (Bool × Pat) × CutAddr) × CutAddr =>
        (nameCl tabS q.1.1.1 (stem ++ T q.1.1.2)).bind fun m' =>
        cond (seen q.1.1.1 q.1.2.1.1 q.1.2.1.2 && ord3 (q.2, m') == 1)
          (runR q.1.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2) none :=
      Computable.option_bind (cm'.comp .fst) last.to₂
    exact Computable.option_bind cm mid.to₂
  refine ⟨R, cR, fun s r t W i u e => ?_, fun t W d k i y st bT di yl => ?_⟩
  · obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨m', hm', e⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at hm hm' e
    cases q : seen s t W && ord3 (m, m') == 1 with
    | false => rw [q] at e; cases e
    | true =>
      rw [q] at e
      simp only [Bool.and_eq_true, beq_iff_eq, seen] at q
      obtain ⟨⟨q1, q2⟩, q3⟩ := q
      obtain ⟨_, x, hx, dx⟩ := nameCl_sound tabS_ok hm
      obtain ⟨_, x', hx', dx'⟩ := nameCl_sound tabS_ok hm'
      obtain ⟨d, _, bTr, _⟩ := okT r
      have hx'd : x' = ε_ d := hasRankRaw_unique hx' bTr.rank
      subst hx'd
      have hxe : x = ε_ d := eq_of q3 dx dx'
      subst hxe
      obtain ⟨m2, hm2⟩ := Option.isSome_iff_exists.mp q2
      have rTape : Reaches (family epsStep m2.1) (stem ++ tape t W) :=
        cwalk_reach (rootAt epsilon_jump _).1 (endpointE_sound epsilon_jump hm2).1
      have rW : Reaches (family epsStep m2.1) (stem ++ W) :=
        pre_reach rTape (RoadCrossRoot.Jump.tape_pre t W)
      have rt : Root (stem ++ W) := (rootAt epsilon_jump _).1.reached rW
      have stW : Start t W d := ⟨⟨links_iff.mp q1, rt, hx⟩, m2.1, rTape⟩
      obtain ⟨y, a, b, c⟩ := runR_sound stW e
      exact ⟨d, y, stW, a, b, c⟩
  · obtain ⟨nW, rW⟩ := st.reach
    have hKW : Gen.OrdK (stem ++ W) := .path rW
    obtain ⟨N1, h1⟩ := (hKW.named (A := tabS)).hasN tabS_ok
    obtain ⟨_, rT⟩ := st.2
    obtain ⟨N2, h2⟩ := endpointE_halts epsilon_jump rT
    obtain ⟨N3, h3⟩ := runR_halts st di yl
    obtain ⟨_, nT, _, rTk⟩ := okT k
    have rTk' : Reaches (family epsStep nT) (stem ++ T k) :=
      pre_reach rTk (by rw [advance_step]; exact List.prefix_append ..)
    have hKT : Gen.OrdK (stem ++ T k) := .path rTk'
    obtain ⟨N4, h4⟩ := (hKT.named (A := tabS)).hasN tabS_ok
    have h1m : ∀ s, N1 ≤ s → (nameCl tabS s (stem ++ W)).isSome = true := fun s ls => by
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h1
      rw [nameCl_mono ls hm]; rfl
    have h4m : ∀ s, N4 ≤ s → (nameCl tabS s (stem ++ T k)).isSome = true := fun s ls => by
      obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp h4
      rw [nameCl_mono ls hm']; rfl
    refine ⟨max (max N1 N2) (max N3 N4), fun s l => ?_⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (h1m s (by omega))
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (h4m s (by omega))
    obtain ⟨u, hu⟩ := h3 s (by omega)
    obtain ⟨_, x, hx, dm⟩ := nameCl_sound tabS_ok hm
    obtain ⟨_, x', hx', dm'⟩ := nameCl_sound tabS_ok hm'
    rw [hasRankRaw_unique hx st.1.rank] at dm
    rw [hasRankRaw_unique hx' bT.rank] at dm'
    have q3 : ord3 (m, m') = 1 := eq_self dm dm'
    refine ⟨u, ?_⟩
    dsimp only [R]
    rw [hm, Option.bind_some, hm', Option.bind_some, seen, links_iff.mpr st.1.linked,
      h2 s (by omega), q3]
    exact hu

/-- **Unconditional partial jump program from any `AtomsOk` table `T`**:
no `NamesC` hypothesis; never returns a wrong answer; halts whenever `x < ε_0` (if `T` hits `ε_0`)
or the last epsilon `ε_a ≤ x < ε_(a+1)` has a starting tape `Start t W d` (`d ≤ a < d + ε_d`)
whose base `ε_d` is hit by `T`. -/
theorem jump_table_uncond {T : ℕ → Pat} (cT : Computable T) (okT : AtomsOk epsStep T)
    (h0 : ∃ t0 W0 k0, Start t0 W0 0 ∧ Block (T k0) (ε_ 0)) :
    ∃ g : CutAddr × ℕ × ℕ →. CutAddr, Partrec g ∧
    (∀ i x k n j, Nm i x → j ∈ g (i, k, n) → Nm j (ε_ (ix x + am k n))) ∧
    (∀ i x k n, Nm i x → x < ε_ 0 → (g (i, k, n)).Dom) ∧
    ∀ i x k n a t W d r, Nm i x → ε_ a ≤ x → x < ε_ (a + 1) →
      Start t W d → Block (T r) (ε_ d) → d ≤ a → a < d + ε_ d → (g (i, k, n)).Dom := by
  obtain ⟨R, cR, sR, tR⟩ := run_program_table cT okT
  obtain ⟨A, cA, hA⟩ := am_program_uncond
  obtain ⟨S, cS, hS⟩ := sum_program
  obtain ⟨o, ho⟩ := ex_name (one_lt_omega0.trans om_low)
  have e0 : ε_ (0 : O) < height εF := Wide.height_index (omega0_pos.trans om_low)
  obtain ⟨z, hz⟩ := ex_name e0
  obtain ⟨t0, W0, k0, s0, bT0⟩ := h0
  let G : (CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr → Option CutAddr := fun q =>
    (R (q.2.1, q.2.2.1, q.2.2.2)).bind fun u =>
    (R (q.2.1, q.2.2.1, S (q.2.2.2, o))).bind fun v =>
    cond (!(ord3 (q.1.1, u) == 0) && ord3 (q.1.1, v) == 0)
      (R (q.2.1, q.2.2.1, S (S (q.2.2.2, o), A q.1.2))) none
  have cG : Computable G := by
    have a1 : Computable fun q : (CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr =>
        S (q.2.2.2, o) :=
      cS.comp ((Computable.snd.comp (Computable.snd.comp .snd)).pair (Computable.const o))
    have rf (g : (CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr → CutAddr)
        (cg : Computable g) :
        Computable fun q : (CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr =>
          R (q.2.1, q.2.2.1, g q) :=
      cR.comp ((Computable.fst.comp .snd).pair ((Computable.fst.comp (Computable.snd.comp .snd)).pair cg))
    have r1 := rf _ (Computable.snd.comp (Computable.snd.comp .snd))
    have r2 := rf _ a1
    have r3 := rf _ (cS.comp (a1.pair (cA.comp (Computable.snd.comp .fst))))
    have i1 : Computable fun q :
        (((CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr) × CutAddr) × CutAddr =>
        q.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp .fst))
    have last : Computable fun q :
        (((CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr) × CutAddr) × CutAddr =>
        cond (!(ord3 (q.1.1.1.1, q.1.2) == 0) && ord3 (q.1.1.1.1, q.2) == 0)
          (R (q.1.1.2.1, q.1.1.2.2.1, S (S (q.1.1.2.2.2, o), A q.1.1.1.2))) none :=
      Computable.cond
        (Primrec.and.to_comp.comp
          (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (i1.pair (Computable.snd.comp .fst))) 0))
          (beq_comp (ord3_computable.comp (i1.pair .snd)) 0))
        (r3.comp (Computable.fst.comp .fst))
        (Computable.const none)
    have mid : Computable fun q :
        ((CutAddr × ℕ × ℕ) × (ℕ × ℕ) × (Bool × Pat) × CutAddr) × CutAddr =>
        (R (q.1.2.1, q.1.2.2.1, S (q.1.2.2.2, o))).bind fun v =>
        cond (!(ord3 (q.1.1.1, q.2) == 0) && ord3 (q.1.1.1, v) == 0)
          (R (q.1.2.1, q.1.2.2.1, S (S (q.1.2.2.2, o), A q.1.1.2))) none :=
      Computable.option_bind (r2.comp .fst) last.to₂
    exact Computable.option_bind r1 mid.to₂
  let p : ℕ → CutAddr × ℕ × ℕ → Option CutAddr := fun s q =>
    cond (ord3 (q.1, z) == 0)
      (R ((s, k0), (t0, W0), A q.2))
      ((Encodable.decode (α := (ℕ × ℕ) × (Bool × Pat) × CutAddr) s).bind fun c => G (q, c))
  have cp : Computable₂ p := by
    have h : Computable fun q : ℕ × (CutAddr × ℕ × ℕ) => p q.1 q.2 :=
      Computable.cond
        (beq_comp (ord3_computable.comp ((Computable.fst.comp .snd).pair (Computable.const z))) 0)
        (cR.comp ((Computable.fst.pair (Computable.const k0)).pair
          ((Computable.const (t0, W0)).pair (cA.comp (Computable.snd.comp .snd)))))
        (Computable.option_bind (Computable.decode.comp .fst)
          (cG.comp ((Computable.snd.comp .fst).pair .snd)).to₂)
    exact h.to₂
  refine ⟨Open.run p, run_partrec cp, fun i x k n j d m => ?_, fun i x k n d hx0 => ?_,
    fun i x k n a t W d r di hla hxa st bT lda hra => ?_⟩
  · obtain ⟨s, e⟩ := Nat.rfindOpt_spec m
    dsimp only [p] at e
    cases q : ord3 (i, z) == 0 with
    | true =>
      rw [q] at e
      have x0 := lt_iff.mp (lt_of (beq_iff_eq.mp q) d hz)
      obtain ⟨d', y, s1, ha, _, hb⟩ := sR _ _ _ _ _ _ e
      have hd' : d' = 0 := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique s1.1.rank s0.1.rank)
      rw [nonpos_iff_eq_zero.mp x0, zero_add]
      rw [hd', zero_add, denotesE_unique ha (hA k n)] at hb
      exact hb
    | false =>
      rw [q] at e
      obtain ⟨⟨⟨s1, r1⟩, ⟨t1, W1⟩, j1⟩, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨u1, h1, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨u2, h2, e⟩ := Option.bind_eq_some_iff.mp e
      dsimp only at h1 h2 e
      cases v : !(ord3 (i, u1) == 0) && ord3 (i, u2) == 0 with
      | false => rw [v] at e; cases e
      | true =>
        rw [v] at e
        obtain ⟨d1, y1, st1, a1, _, b1⟩ := sR _ _ _ _ _ _ h1
        obtain ⟨d2, y2, st2, a2, _, b2⟩ := sR _ _ _ _ _ _ h2
        obtain ⟨d3, y3, st3, a3, _, b3⟩ := sR _ _ _ _ _ _ e
        obtain rfl := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique st2.1.rank st1.1.rank)
        obtain rfl := epsilon_jump.normal.strictMono.injective (hasRankRaw_unique st3.1.rank st2.1.rank)
        have o1 := hS _ _ _ _ a1 ho
        rw [denotesE_unique a2 o1] at b2
        rw [denotesE_unique a3 (hS _ _ _ _ o1 (hA k n))] at b3
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at v
        rw [ix_of (y := d3 + y1) (not_lt.mp fun l => v.1 (ord_lt l d b1)) (by rw [add_assoc]; exact lt_of v.2 d b2)]
        simpa only [add_assoc] using b3
  · obtain ⟨N, hN⟩ := tR _ _ _ _ _ _ s0 bT0 (hA k n) (am_eps k n 0)
    obtain ⟨u, hu⟩ := hN N le_rfl
    refine Nat.rfindOpt_dom.mpr ⟨N, u, ?_⟩
    change p N (i, k, n) = some u
    dsimp only [p]
    rw [beq_iff_eq.mpr (ord_lt hx0 d hz), cond_true]
    exact hu
  · obtain ⟨y, rfl⟩ := exists_add_of_le lda
    have yl : y < ε_ d := (add_lt_add_iff_left d).mp hra
    obtain ⟨j, dj⟩ := ex_name (((le_add_self.trans (isNormal_veblen 1).strictMono.le_apply).trans hla).trans_lt (low di))
    have o1 := hS _ _ _ _ dj ho
    have l2 : y + 1 < ε_ d := add_eps yl (one_lt_omega0.trans (omega0_lt_epsilon d))
    obtain ⟨N1, h1⟩ := tR _ _ _ _ _ _ st bT dj yl
    obtain ⟨N2, h2⟩ := tR _ _ _ _ _ _ st bT o1 l2
    obtain ⟨N3, h3⟩ := tR _ _ _ _ _ _ st bT (hS _ _ _ _ o1 (hA k n)) (add_eps l2 (am_eps k n d))
    set N := max N1 (max N2 N3)
    obtain ⟨u1, e1⟩ := h1 N (by omega)
    obtain ⟨u2, e2⟩ := h2 N (by omega)
    obtain ⟨u3, e3⟩ := h3 N (by omega)
    obtain ⟨_, _, p1, q1, _, b1⟩ := sR _ _ _ _ _ _ e1
    obtain ⟨_, _, p2, q2, _, b2⟩ := sR _ _ _ _ _ _ e2
    rw [epsilon_jump.normal.strictMono.injective (hasRankRaw_unique p1.1.rank st.1.rank), denotesE_unique q1 dj] at b1
    rw [epsilon_jump.normal.strictMono.injective (hasRankRaw_unique p2.1.rank st.1.rank), denotesE_unique q2 o1] at b2
    have hge0 : ε_ (0 : O) ≤ x := ((isNormal_veblen 1).monotone zero_le).trans hla
    have hq0 : ord3 (i, z) ≠ 0 := fun h0' => absurd (lt_of h0' di hz) hge0.not_gt
    have ha : ord3 (i, u1) ≠ 0 := fun h' => absurd (lt_of h' di b1) hla.not_gt
    have hb : ord3 (i, u2) = 0 := ord_lt (by rw [← add_assoc]; exact hxa) di b2
    have hv : (!(ord3 (i, u1) == 0) && ord3 (i, u2) == 0) = true := by
      rw [beq_eq_false_iff_ne.mpr ha, beq_iff_eq.mpr hb]; rfl
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode ((N, r), (t, W), j), u3, ?_⟩
    change p (Encodable.encode ((N, r), (t, W), j)) (i, k, n) = some u3
    dsimp only [p]
    rw [beq_eq_false_iff_ne.mpr hq0, cond_false, Encodable.encodek, Option.bind_some]
    dsimp only [G]
    rw [e1, Option.bind_some, e2, Option.bind_some, hv, cond_true, e3]

/-- If `coreBound ≤ ε_a` and `a < d + ε_d`, then `coreBound ≤ ε_d`. -/
theorem coreBound_eps_of_spine {a d : O} (lo : coreBound ≤ ε_ a) (hra : a < d + ε_ d) :
    coreBound ≤ ε_ d := by
  by_contra hlt
  rw [not_le] at hlt
  have hd : d < coreBound := by
    rw [← core_epsilon] at hlt
    exact (isNormal_veblen 1).strictMono.lt_iff_lt.mp hlt
  have hsum : d + ε_ d < coreBound := by
    have p := isPrincipal_add_omega0_opow coreBound
    rw [core_power] at p
    exact p hd hlt
  have ha : a < coreBound := hra.trans hsum
  have hea : ε_ a < coreBound := by
    rw [← core_epsilon]
    exact (isNormal_veblen 1).strictMono ha
  exact lo.not_gt hea

/-- **Unconditional `jump_known_top`**: generalizes `RoadCrossRoot.Jump.next_known_top` from
`NextP` to `JumpP` without `NamesC`. Never returns a wrong answer, and halts on every `x` below
`ε_0` or whose last epsilon number up to `x` lies outside `[φ(ω, φ(ω, 0)), coreBound)`. -/
theorem jump_known_top : ∃ g : CutAddr × ℕ × ℕ →. CutAddr, Partrec g ∧
    (∀ i x k n j, Nm i x → j ∈ g (i, k, n) → Nm j (ε_ (ix x + am k n))) ∧
    ∀ i x k n, Nm i x →
      (x < ε_ 0 ∨ ∃ a, ε_ a ≤ x ∧ x < ε_ (a + 1) ∧ (ε_ a < phiOmTop ∨ coreBound ≤ ε_ a)) →
      (g (i, k, n)).Dom := by
  obtain ⟨cT, okT, allT⟩ := tabTrans_spec
  have he0_lt : ε_ (0 : O) < phiOmTop := by
    have : ε_ (0 : O) < ε_ phiOmTop :=
      (fVeb_normal 0).strictMono (omega0_pos.trans
        (by simpa [phiOmTop, fVeb_fix_fVebOm] using omega0_lt_fVeb 0 (fVebOm phiOmega)))
    rwa [show ε_ phiOmTop = phiOmTop from fVebOm_eps_fix _] at this
  have h0 : ∃ t0 W0 k0, Start t0 W0 0 ∧ Block (tabTrans k0) (ε_ 0) := by
    obtain ⟨W0, d0, b0, l0, _, p0⟩ := JumpLow.spine_below (a := 0) he0_lt
    obtain rfl := nonpos_iff_eq_zero.mp l0
    obtain ⟨k0, bk0⟩ := allT 0 (Wide.height_index (omega0_pos.trans om_low)) (Or.inl he0_lt)
    exact ⟨true, W0, k0, ⟨b0, 0, reached_of_inplace epsilon_jump 0
      (.trans (.pre (List.prefix_append ..) (.refl _)) p0)⟩, bk0⟩
  obtain ⟨g, cg, hsound, hdom0, hdomA⟩ := jump_table_uncond cT okT h0
  refine ⟨g, cg, hsound, fun i x k n di hx => ?_⟩
  rcases hx with hx0 | ⟨a, hla, hxa, ha_known⟩
  · exact hdom0 i x k n di hx0
  · rcases ha_known with hlow | hhi
    · obtain ⟨W, d, bW, lda, hra, pW⟩ := JumpLow.spine_below hlow
      have hd_lt : ε_ d < phiOmTop := ((isNormal_veblen 1).monotone lda).trans_lt hlow
      obtain ⟨r, bTr⟩ := allT d (((isNormal_veblen 1).monotone lda).trans_lt (hla.trans_lt (low di)))
        (Or.inl hd_lt)
      exact hdomA i x k n a true W d r di hla hxa
        ⟨bW, 0, reached_of_inplace epsilon_jump 0 (.trans (.pre (List.prefix_append ..) (.refl _)) pW)⟩
        bTr lda hra
    · obtain ⟨m, W, d, bW, lda, hra, pW⟩ := JumpChain.spine_above hhi (hla.trans_lt (low di))
      have hd_ge : coreBound ≤ ε_ d := coreBound_eps_of_spine hhi hra
      obtain ⟨r, bTr⟩ := allT d (((isNormal_veblen 1).monotone lda).trans_lt (hla.trans_lt (low di)))
        (Or.inr hd_ge)
      exact hdomA i x k n a false W d r di hla hxa ⟨bW, m, pW⟩ bTr lda hra

/-! ## Part 3: Obstruction to directly reducing `Start false W d` to `Start true W d` -/

theorem hasRankRaw_step {P Q : Pat} {a : O} {m : ℕ}
    (rP : HasRankRaw P a) (st : rawStep P m = some Q) : ∃ b ≤ a, HasRankRaw Q b := by
  cases rP with
  | zero c => simp [rawStep, c] at st
  | del c r =>
    simp [rawStep, c] at st
    obtain ⟨_, rfl⟩ := st
    exact ⟨_, le_rfl, r⟩
  | succ c r =>
    simp [rawStep, c] at st
    obtain ⟨_, rfl⟩ := st
    exact ⟨_, le_add_right le_rfl, r⟩
  | lim f qs c es rs =>
    simp [rawStep, c, es m] at st
    subst st
    exact ⟨_, Ordinal.le_iSup f m, rs m⟩
  | trans c hM r =>
    simp [rawStep, c] at st
    obtain ⟨_, hQ⟩ := st
    rw [hQ] at hM
    obtain rfl := Option.some.inj hM
    exact ⟨_, le_rfl, r⟩

theorem rank_le_of_reaches {P Q : Pat} {a b : O}
    (rP : HasRankRaw P a) (rQ : HasRankRaw Q b) (w : Reaches P Q) : b ≤ a := by
  induction w generalizing a with
  | refl => exact (hasRankRaw_unique rQ rP).le
  | tail _ step ih =>
    obtain ⟨m, hm⟩ := step
    obtain ⟨c, hc, rc⟩ := hasRankRaw_step rP hm
    exact (ih rc).trans hc

/-- **Direct-reduction obstruction (`Start false` vs `Start true`)**: for any block `W` of rank
`ε_d` whose post-`back` expansion `stem ++ layer (slot W - 3) (W ++ epsStep (slot W)) W` is in
rule 4 (`.limit`), `stem ++ Jump.tape false W` cannot directly reach `stem ++ Jump.tape true W`
under `rawStep`, even though both tapes have the exact same rank `ε_(d + ε_d)`. -/
theorem no_direct_false_to_true {W : Pat} {d : O} (hW : Block W (ε_ d))
    (hlim : Raw.case (stem ++ layer (slot W - 3) (W ++ epsStep (slot W)) W) = .limit) :
    ¬ Reaches (stem ++ Jump.tape false W) (stem ++ Jump.tape true W) := by
  intro w
  have lW : 0 < W.length := RoadCrossRoot.Jump.len_pos hW
  have g := slot_gt lW
  have n := epsilon_jump.pos g
  have k := epsilon_jump.step hW (omega0_opow_epsilon d) lW
  have hB : Block (Jump.tape true W) (ε_ (d + ε_ d)) := by
    have := lift_rankK 0 hW hW lW
    simpa [Jump.tape, phiK, fVeb] using this
  have hW0 : Block W (fromBase εF (ε_ d) 0) := by rwa [fromBase, pre_zero]
  have hA1 : Block (layer (slot W - 3) (W ++ epsStep (slot W)) W) (ε_ (d + ε_ d)) := by
    have hfb := (fromBase_adv epsilon_jump (omega0_opow_epsilon d)).index hW0 hW0 lW
    rw [place_at, zero_add, JumpChain.fromBase_eps] at hfb
    exact hfb
  have cp := copy_back hW.root.valid k.root.valid lW n
  rw [← as_layer] at cp
  have eqA : stem ++ Jump.tape false W =
      stem ++ (W ++ epsStep (slot W)) ++ [back (slot W) (slot (W ++ epsStep (slot W)))] := by
    simp [Jump.tape, Product.feed, slot_add, List.append_assoc]
  have hM : Raw.case (stem ++ Jump.tape false W) = .M := by
    rw [eqA, Raw.case, if_neg (by simp; omega), cp, if_neg (by simp)]
    rw [back, kind_concat (by simp; omega)]
    have neg : (List.range' (slot W) (slot (W ++ epsStep (slot W)) + 1 - slot W)).take 3 ≠ [0, 1, 2] := by
      intro e
      have h0 : 0 ∈ List.range' (slot W) (slot (W ++ epsStep (slot W)) + 1 - slot W) :=
        List.mem_of_mem_take (show 0 ∈ _ by simp [e])
      rw [List.mem_range'] at h0
      omega
    simp [neg]
  have hne : stem ++ Jump.tape false W ≠ stem ++ Jump.tape true W := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [Jump.tape, cond_false, cond_true, Product.feed, segK, Product.placed, layer,
      relabel, epsStep, List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen
    omega
  have hstepA : ∀ m R, rawStep (stem ++ Jump.tape false W) m = some R →
      R = stem ++ layer (slot W - 3) (W ++ epsStep (slot W)) W := fun m R hm => by
    simp only [rawStep, hM] at hm
    obtain ⟨_, hcp⟩ := hm
    rw [eqA] at hcp
    exact Option.some.inj (hcp.symm.trans cp)
  cases Relation.ReflTransGen.cases_tail w with
  | inl heq => exact hne heq.symm
  | inr hrest =>
    obtain ⟨R, w1, ⟨m, hm⟩⟩ := hrest
    obtain rfl := hstepA m R hm
    have hne1 : stem ++ layer (slot W - 3) (W ++ epsStep (slot W)) W ≠ stem ++ Jump.tape true W := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [Jump.tape, cond_true, segK, Product.placed, layer, relabel, epsStep, feed,
        List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen
      omega
    cases Relation.ReflTransGen.cases_tail w1 with
    | inl heq => exact hne1 heq.symm
    | inr hrest2 =>
      obtain ⟨R', w2, ⟨m', hm'⟩⟩ := hrest2
      have hEm' : E (stem ++ layer (slot W - 3) (W ++ epsStep (slot W)) W) (m' + 1) = some R' := by
        simpa [rawStep, hlim] using hm'
      obtain ⟨y, _, ry⟩ := hasRankRaw_step hA1.rank hm'
      have hdrop := limit_gap hA1.root.valid hA1.root.stable hA1.root.free hA1.rank ry hlim hEm'
      have hle := rank_le_of_reaches ry hB.rank w2
      exact (lt_add_of_pos_right y omega0_pos).not_ge (hdrop.trans hle)

/-- Concrete instance at `W = factorRows`, `d = coreBound`. -/
theorem no_direct_false_to_true_core :
    ¬ Reaches (stem ++ Jump.tape false factorRows) (stem ++ Jump.tape true factorRows) := by
  refine no_direct_false_to_true (d := coreBound) (by rw [core_epsilon]; exact factor_block) ?_
  have hlast : stem ++ layer (slot factorRows - 3) (factorRows ++ epsStep (slot factorRows)) factorRows =
      (stem ++ (factorRows ++ epsStep (slot factorRows)) ++
        relabel (slot factorRows - 3)
          [nodeRow 3 4, ([3, 4, 5, 6], 1), BOGainLimit.rooted 6, ([5, 6, 7, 8], 1)]) ++
        [nodeRow 13 15] := by
    simp [layer, factorRows, relabel, relabelRow, nodeRow, slot, stem, List.append_assoc]
  rw [hlast, case_node, if_neg (by omega)]

end LogicUnity.CrossRepo.GeminiCrossRootJumpKnown

#print axioms LogicUnity.CrossRepo.GeminiCrossRootJumpKnown.am_program_uncond
#print axioms LogicUnity.CrossRepo.GeminiCrossRootJumpKnown.run_program_table
#print axioms LogicUnity.CrossRepo.GeminiCrossRootJumpKnown.jump_table_uncond
#print axioms LogicUnity.CrossRepo.GeminiCrossRootJumpKnown.jump_known_top
#print axioms LogicUnity.CrossRepo.GeminiCrossRootJumpKnown.no_direct_false_to_true
#print axioms LogicUnity.CrossRepo.GeminiCrossRootJumpKnown.no_direct_false_to_true_core
