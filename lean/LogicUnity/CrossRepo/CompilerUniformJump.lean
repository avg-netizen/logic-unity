import LogicUnity.CrossRepo.DotCompilerOmegaPowerJump
import LogicUnity.CrossRepo.RnGeneralWallShiftKappa

/-! # Uniform Transfinite Jump Operation and Complete Compiler Below `φ(2, 0)`

This module constructs one uniform computable order-two jump operation `jumpOp c q`
taking an exact atom `c` for `ε_β` and an arbitrary order-two code `q` for `γ` as input,
and raising the epsilon index from `β` to `β + ω^γ` uniformly for all `β + ω^γ < φ(2, 0)`.

From `jumpOp`, a 6-line structural recursion on normalized Cantor–epsilon terms yields
`compileAll : Code → ℕ`, exact for every ordinal below `φ(2, 0)`.
-/
namespace LogicUnity.CrossRepo.CompilerUniformJump

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnRootsEps RnCodedMinima RnGeneralCoreHierarchy
open RnCarlsonRecurrence RnSerialCalibration RnTopPointUnconditional RnKappaRecursion
open RnGeneralWallShiftKappa
open DotCompilerSerialAll DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse
open DotCompilerEpsilonSuccessor DotCompilerNextBand DotCompilerSeedSupply
open DotCompilerNextPair DotCompilerOmegaLimit DotCompilerFiniteStrip DotCompilerFiniteLevel
open DotCompilerOmegaEndpoint DotCompilerOmegaPowerJump EffectiveSelfIndexedEpsilon
open scoped Ordinal

set_option maxRecDepth 2400
set_option maxHeartbeats 400000

private abbrev O := Ordinal.{0}
private abbrev Mx := RnGeneralWallShiftKappa.Mx
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

private theorem mx_inScope_mono {m n : ℕ} (hmn : m ≤ n) :
    ∀ (p : Mx), p.inScope m → p.inScope n
  | .eqn _ _, h => ⟨h.1.trans_le hmn, h.2.trans_le hmn⟩
  | .le _ _, h => ⟨h.1.trans_le hmn, h.2.trans_le hmn⟩
  | .row _ _ _, h => ⟨h.1.trans_le hmn, h.2.trans_le hmn⟩
  | .add _ _ _, h => ⟨h.1.trans_le hmn, h.2.1.trans_le hmn, h.2.2.trans_le hmn⟩
  | .neg p, h => mx_inScope_mono hmn p h
  | .conj p q, h => ⟨mx_inScope_mono hmn p h.1, mx_inScope_mono hmn q h.2⟩

/-! ## Section 1: Tail Shift Isomorphism `(0, H] ≃ (Y, Y + H]` -/

section TailShiftIso

variable {E : O}

private noncomputable abbrev X (E : O) : O := E * ω
private noncomputable abbrev Y (E : O) : O := E * ω + E

theorem tail_noTargetSucc (D : Data rows E) (A : AvoidSupply rows E) :
    ¬ rows 1 (Y E) (Y E + 1) := by
  have H : X E < Y E := lt_add_pos _ D.pos
  refine RnSigmaExactUnconditional.not_rows1_succ_of_least_rowTwo hR H
    (pair_of_cover_supply hR D A) ?_
  intro z hz hze
  have eq := Ordinal.add_sub_cancel_of_le hz.le
  have dp : 0 < z - X E := (add_lt_add_iff_left _).1 (by rwa [add_zero, eq])
  have de : z - X E < E := (add_lt_add_iff_left _).1 (eq ▸ hze)
  exact eq ▸ D.noBefore hR A _ de dp

theorem tail_cross_rowOne (D : Data rows E) (A : AvoidSupply rows E)
    {H u z : O} (hH : rows 1 (X E) (Y E + H))
    (hu : u ≤ Y E) (hzlo : Y E < z) (hzhi : z ≤ Y E + H) :
    rows 1 u z ↔ u ≤ X E ∧ rows 1 u (X E) := by
  constructor
  · intro h
    by_cases ux : u ≤ X E
    · exact ⟨ux, RnUpperWitness.rows1_between' hR ux (le_self_add.trans hzlo.le) h⟩
    · exfalso
      have xu := lt_of_not_ge ux
      rcases lt_or_eq_of_le hu with uy | rfl
      · have eq := Ordinal.add_sub_cancel_of_le xu.le
        have hd0 : 0 < u - X E := (add_lt_add_iff_left _).1 (by rwa [add_zero, eq])
        have hd : u - X E < E := (add_lt_add_iff_left _).1 (eq ▸ uy)
        exact Data.interior_not_to_end hR D A hd0 hd
          (eq.symm ▸ RnUpperWitness.rows1_between' hR uy.le hzlo.le h)
      · exact tail_noTargetSucc D A
          (RnUpperWitness.rows1_between' hR le_self_add (Order.add_one_le_of_lt hzlo) h)
  · rintro ⟨_, h⟩
    exact RnUpperWitness.rows1_trans' hR h
      (RnUpperWitness.rows1_between' hR (le_self_add.trans hzlo.le) hzhi hH)

theorem tail_cross_noRowTwo (D : Data rows E) (A : AvoidSupply rows E)
    (noFork : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {H u z : O} (hH : rows 1 (X E) (Y E + H))
    (hu : u ≤ Y E) (hzlo : Y E < z) (hzhi : z ≤ Y E + H) :
    ¬ rows 2 u z := by
  intro h
  obtain ⟨ux, hr⟩ := (tail_cross_rowOne D A hH hu hzlo hzhi).1 (rows2_rows1 hR h)
  rcases ux.lt_or_eq with q | rfl
  · obtain ⟨k, hk, rfl⟩ := D.reacher_eq hR q le_rfl (D.hYmul_omega u q) q hr
    exact D.root_noRow2 hR hk (q.trans (lt_add_pos _ D.pos) |>.trans hzlo)
      (fun v hv hvz => RnUpperWitness.rows1_between' hR hv hvz.le (rows2_rows1 hR h)) h
  · exact hzlo.ne (noFork z ((lt_add_pos _ D.pos).trans hzlo) h).symm

/-- Extended low-tuple table: atomic diagram plus the 1-bit reach-to-`X E` flag. -/
private abbrev LowTbl (n : ℕ) := TblN 2 n × (Fin n → Bool)

private noncomputable def lowTbl (E : O) (n : ℕ) (vl : ℕ → O) : LowTbl n :=
  (tblN rows 2 n vl, fun i => decide (vl i.val ≤ X E ∧ rows 1 (vl i.val) (X E)))

private theorem sameTypeN_tail_shift (D : Data rows E) (A : AvoidSupply rows E)
    (noFork : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {H β : O} (hH : rows 1 (X E) (Y E + H)) (hβH : β ≤ H)
    (hS : ShiftBelowN rows 2 (Y E) β) {N : ℕ}
    {F F' w w' : ℕ → O} (M : ℕ → Prop)
    (hF : ∀ i < N, (M i → F i ≤ Y E ∧ F' i ≤ Y E) ∧
      (¬ M i → F i = Y E + w i ∧ F' i = Y E + w' i))
    (hLow : ∀ i < N, ∀ j < N, M i → M j →
      (F i ≤ F j ↔ F' i ≤ F' j) ∧
      ∀ k, 1 ≤ k → k ≤ 2 → (rows k (F i) (F j) ↔ rows k (F' i) (F' j)))
    (hReach : ∀ i < N, M i →
      ((F i ≤ X E ∧ rows 1 (F i) (X E)) ↔ (F' i ≤ X E ∧ rows 1 (F' i) (X E))))
    (hw : ∀ i < N, ¬ M i → 0 < w i ∧ w i < β)
    (hw' : ∀ i < N, ¬ M i → 0 < w' i ∧ w' i < β)
    (hT : ∀ i < N, ∀ j < N, ¬ M i → ¬ M j →
      (w i ≤ w j ↔ w' i ≤ w' j) ∧
      ∀ k, 1 ≤ k → k ≤ 2 → (rows k (w i) (w j) ↔ rows k (w' i) (w' j))) :
    SameTypeN rows 2 N F F' := by
  intro i hi j hj
  by_cases hMi : M i <;> by_cases hMj : M j
  · exact hLow i hi j hj hMi hMj
  · obtain ⟨hiY, hiY'⟩ := (hF i hi).1 hMi
    obtain ⟨ej, ej'⟩ := (hF j hj).2 hMj
    have hlt : Y E < F j := by rw [ej]; exact lt_add_pos_N (Y E) (hw j hj hMj).1
    have hlt' : Y E < F' j := by rw [ej']; exact lt_add_pos_N (Y E) (hw' j hj hMj).1
    have hle : F j ≤ Y E + H := by
      rw [ej]; exact (add_le_add_iff_left _).2 ((hw j hj hMj).2.le.trans hβH)
    have hle' : F' j ≤ Y E + H := by
      rw [ej']; exact (add_le_add_iff_left _).2 ((hw' j hj hMj).2.le.trans hβH)
    refine ⟨iff_of_true (hiY.trans hlt.le) (hiY'.trans hlt'.le), fun k hk1 hk2 => ?_⟩
    interval_cases k
    · rw [tail_cross_rowOne D A hH hiY hlt hle, tail_cross_rowOne D A hH hiY' hlt' hle']
      exact hReach i hi hMi
    · exact iff_of_false
        (tail_cross_noRowTwo D A noFork hH hiY hlt hle)
        (tail_cross_noRowTwo D A noFork hH hiY' hlt' hle')
  · obtain ⟨ei, ei'⟩ := (hF i hi).2 hMi
    obtain ⟨hjY, hjY'⟩ := (hF j hj).1 hMj
    have hlt : F j < F i := hjY.trans_lt (by rw [ei]; exact lt_add_pos_N (Y E) (hw i hi hMi).1)
    have hlt' : F' j < F' i := hjY'.trans_lt (by rw [ei']; exact lt_add_pos_N (Y E) (hw' i hi hMi).1)
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk1 hk2 => ?_⟩
    exact iff_of_false
      (fun h => not_le.2 hlt (rows_le_N hR hk2 h))
      (fun h => not_le.2 hlt' (rows_le_N hR hk2 h))
  · obtain ⟨ei, ei'⟩ := (hF i hi).2 hMi
    obtain ⟨ej, ej'⟩ := (hF j hj).2 hMj
    rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
    refine ⟨(hT i hi j hj hMi hMj).1, fun k hk1 hk2 => ?_⟩
    by_cases hle : w i ≤ w j
    · have hle' : w' i ≤ w' j := (hT i hi j hj hMi hMj).1.1 hle
      rw [hS _ _ hle (hw j hj hMj).2 k hk1 hk2, hS _ _ hle' (hw' j hj hMj).2 k hk1 hk2]
      exact (hT i hi j hj hMi hMj).2 k hk1 hk2
    · have hle' : ¬ w' i ≤ w' j := fun h => hle ((hT i hi j hj hMi hMj).1.2 h)
      exact iff_of_false
        (fun h => hle ((add_le_add_iff_left (Y E)).1 (rows_le_N hR hk2 h)))
        (fun h => hle' ((add_le_add_iff_left (Y E)).1 (rows_le_N hR hk2 h)))

/-- Feferman–Vaught decomposition across the tail boundary `Y E = E * ω + E`. -/
private theorem tail_feferman_vaught (D : Data rows E) (A : AvoidSupply rows E)
    (noFork : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {H β : O} (hH : rows 1 (X E) (Y E + H)) (hβH : β ≤ H)
    (hS : ShiftBelowN rows 2 (Y E) β) :
    ∀ (blocks : List ℕ) (n : ℕ) (p : Mx), p.inScope (blocks.sum + n) →
      ∀ (Low : ℕ → Bool),
      ∃ (items : List (((ℕ → O) → Prop) × List ℕ × Mx)),
        (∀ it ∈ items, it.2.1.length = blocks.length ∧ it.2.2.inScope (it.2.1.sum + (n + 1))) ∧
        ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (vl vh : ℕ → O),
          (∀ i < n, Low i = true → vl i ≤ Y E) →
          (∀ i < n, Low i = false → 0 < vh i ∧ vh i < β) →
          (sigma rows (· ≤ 2) false (Y E + γ) p blocks (combineLH Low vl (fun i => Y E + vh i)) ↔
           ∃ it ∈ items, it.1 vl ∧ sigma rows (· ≤ 2) false γ it.2.2 it.2.1 (snocZero n vh))
  | [], n, p, hs, Low => by
      let Dset : Set (ℕ → O) := {w | ∀ i < n, Low i = false → 0 < w i ∧ w i < β}
      let mkPred : LowTbl n → (ℕ → O) → Prop := fun T vl => lowTbl E n vl = T
      let mkMat : LowTbl n → Mx := fun T =>
        if hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ Y E) ∧ lowTbl E n vl₀ = T then
          let vl₀ := Classical.choose hT
          have hvl₀ : ∀ i < n, Low i = true → vl₀ i ≤ Y E := (Classical.choose_spec hT).1
          let Θ : (ℕ → O) → Prop := fun w => evN rows 2 p (combineLH Low vl₀ (fun i => Y E + w i))
          have hinv : ∀ u ∈ Dset, ∀ w ∈ Dset, SameTypeN rows 2 (n + 1) u w → (Θ u ↔ Θ w) := by
            intro u hu w hw hTy
            apply eval_congrN hR p n _ _ (by simpa using hs)
            refine sameTypeN_tail_shift D A noFork hH hβH hS (w := u) (w' := w)
              (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_ ?_
            · intro i hi
              by_cases hL : Low i = true
              · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
              · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
            · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
            · intro i _ hLi; simp [combineLH, hLi]
            · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
          Classical.choose (definableN (rows := rows) (level := 2) (Nat.succ_pos n) Dset Θ hinv)
        else ffN
      let items : List (((ℕ → O) → Prop) × List ℕ × Mx) :=
        (Finset.univ : Finset (LowTbl n)).toList.map fun T => (mkPred T, [], mkMat T)
      refine ⟨items, ?_, ?_⟩
      · intro it hit
        obtain ⟨T, _, rfl⟩ := List.mem_map.1 hit
        refine ⟨rfl, ?_⟩
        by_cases hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ Y E) ∧ lowTbl E n vl₀ = T
        · have hvl₀ := (Classical.choose_spec hT).1
          have hinv : ∀ u ∈ Dset, ∀ w ∈ Dset, SameTypeN rows 2 (n + 1) u w →
              (evN rows 2 p (combineLH Low (Classical.choose hT) (fun i => Y E + u i)) ↔
               evN rows 2 p (combineLH Low (Classical.choose hT) (fun i => Y E + w i))) := by
            intro u hu w hw hTy
            apply eval_congrN hR p n _ _ (by simpa using hs)
            refine sameTypeN_tail_shift D A noFork hH hβH hS (w := u) (w' := w)
              (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_ ?_
            · intro i hi
              by_cases hL : Low i = true
              · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
              · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
            · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
            · intro i _ hLi; simp [combineLH, hLi]
            · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
          simp only [mkMat, dif_pos hT]
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := 2)
            (Nat.succ_pos n) Dset
            (fun w => evN rows 2 p (combineLH Low (Classical.choose hT) (fun i => Y E + w i))) hinv)
          simpa using hspec.1
        · simp only [mkMat, dif_neg hT, ffN, ttN, OriginalProblems.Patterns.Matrix.inScope]
          exact ⟨by simp, by simp⟩
      · intro γ _ _ vl vh hvl hvh
        have hDvh : snocZero n vh ∈ Dset := fun i hi hF => by
          simpa [snocZero, hi] using hvh i hi hF
        have hT_ex : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ Y E) ∧
            lowTbl E n vl₀ = lowTbl E n vl := ⟨vl, hvl, rfl⟩
        have hmat_eq : ∀ (vl₀ : ℕ → O), (∀ i < n, Low i = true → vl₀ i ≤ Y E) →
            lowTbl E n vl₀ = lowTbl E n vl →
            (evN rows 2 p (combineLH Low vl₀ (fun i => Y E + snocZero n vh i)) ↔
             evN rows 2 p (combineLH Low vl (fun i => Y E + vh i))) := by
          intro vl₀ hvl₀ htbl
          have hST := sameTypeN_of_tbl (congrArg Prod.fst htbl)
          have hRe : ∀ i < n, (vl₀ i ≤ X E ∧ rows 1 (vl₀ i) (X E)) ↔
              (vl i ≤ X E ∧ rows 1 (vl i) (X E)) := fun i hi => by
            have h2 := congrFun (congrArg Prod.snd htbl) ⟨i, hi⟩
            dsimp [lowTbl] at h2
            exact decide_eq_decide.1 h2
          apply eval_congrN hR p n _ _ (by simpa using hs)
          refine sameTypeN_tail_shift D A noFork hH hβH hS (w := snocZero n vh) (w' := vh)
            (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hL : Low i = true
            · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL, hvl i hi hL],
                     fun h => absurd hL h⟩
            · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
          · intro i hi j hj hLi hLj; simpa [combineLH, hLi, hLj] using hST i hi j hj
          · intro i hi hLi; simpa [combineLH, hLi] using hRe i hi
          · intro i hi hLi; simpa [snocZero, hi] using hvh i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi hLi; exact hvh i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi j hj _ _; simp [snocZero, hi, hj]
        have hinv_ex : ∀ (hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ Y E) ∧
            lowTbl E n vl₀ = lowTbl E n vl),
            ∀ u ∈ Dset, ∀ w ∈ Dset, SameTypeN rows 2 (n + 1) u w →
              (evN rows 2 p (combineLH Low (Classical.choose hT) (fun i => Y E + u i)) ↔
               evN rows 2 p (combineLH Low (Classical.choose hT) (fun i => Y E + w i))) := by
          intro hT u hu w hw hTy
          have hvl₀ := (Classical.choose_spec hT).1
          apply eval_congrN hR p n _ _ (by simpa using hs)
          refine sameTypeN_tail_shift D A noFork hH hβH hS (w := u) (w' := w)
            (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hL : Low i = true
            · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
            · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
          · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
          · intro i _ hLi; simp [combineLH, hLi]
          · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
        constructor
        · intro hev
          let T := lowTbl E n vl
          refine ⟨(mkPred T, [], mkMat T),
            List.mem_map.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ T), rfl⟩, rfl, ?_⟩
          simp only [mkMat, sigma]
          rw [dif_pos hT_ex]
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := 2)
            (Nat.succ_pos n) Dset
            (fun w => evN rows 2 p (combineLH Low (Classical.choose hT_ex) (fun i => Y E + w i)))
            (hinv_ex hT_ex))
          exact (hspec.2 _ hDvh).2 ((hmat_eq _ (Classical.choose_spec hT_ex).1 (Classical.choose_spec hT_ex).2).2 hev)
        · rintro ⟨it, hit, hpred, hev⟩
          obtain ⟨T, _, rfl⟩ := List.mem_map.1 hit
          change lowTbl E n vl = T at hpred
          subst hpred
          simp only [mkMat, sigma] at hev
          rw [dif_pos hT_ex] at hev
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := 2)
            (Nat.succ_pos n) Dset
            (fun w => evN rows 2 p (combineLH Low (Classical.choose hT_ex) (fun i => Y E + w i)))
            (hinv_ex hT_ex))
          exact (hmat_eq _ (Classical.choose_spec hT_ex).1 (Classical.choose_spec hT_ex).2).1 ((hspec.2 _ hDvh).1 hev)
  | m :: rest, n, p, hs, Low => by
      have hs' : p.inScope (rest.sum + (m + n)) := by
        have e : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
        rw [e]; exact hs
      let ih_fn : ∀ (Sx : Fin m → Bool),
          {items : List (((ℕ → O) → Prop) × List ℕ × Mx) //
            (∀ it ∈ items, it.2.1.length = rest.length ∧ it.2.2.inScope (it.2.1.sum + (m + n + 1))) ∧
            ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (vl vh : ℕ → O),
              (∀ i < m + n, pushBool m Sx Low i = true → vl i ≤ Y E) →
              (∀ i < m + n, pushBool m Sx Low i = false → 0 < vh i ∧ vh i < β) →
              (sigma rows (· ≤ 2) false (Y E + γ) p rest
                  (combineLH (pushBool m Sx Low) vl (fun i => Y E + vh i)) ↔
               ∃ it ∈ items, it.1 vl ∧ sigma rows (· ≤ 2) false γ it.2.2 it.2.1 (snocZero (m + n) vh))} :=
        fun Sx =>
          let ex := tail_feferman_vaught D A noFork hH hβH hS rest (m + n) p hs' (pushBool m Sx Low)
          ⟨Classical.choose ex, Classical.choose_spec ex⟩
      let mkBranch : ∀ (Sx : Fin m → Bool),
          Finset (Fin (ih_fn Sx).1.length) → ((ℕ → O) → Prop) × List ℕ × Mx :=
        fun Sx S =>
          let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
          have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
            intro it hit
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
            exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
          let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
          let bs' := Classical.choose hd
          let q' := Classical.choose (Classical.choose_spec hd)
          have hq'S : q'.inScope (bs'.sum + (m + n + 1)) :=
            (Classical.choose_spec (Classical.choose_spec hd)).2.1
          let gpos : Mx := conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)
          have hgS : gpos.inScope (m + n + 1) := by
            apply conjLN_scope (Nat.succ_pos (m + n))
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
            by_cases hF : Sx t = false
            · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
            · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
          let hgd := sigma_guard_const hR bs' (m + n + 1) (.neg gpos) q' hgS hq'S
          let q'' := Classical.choose hgd.2
          let Lpred : (ℕ → O) → Prop := fun vl =>
            ∃ xl : Fin m → O, (∀ t, Sx t = true → xl t ≤ Y E) ∧
              ∀ j : Fin (ih_fn Sx).1.length, (((ih_fn Sx).1.get j).1 (push m xl vl) ↔ j ∈ S)
          (Lpred, m :: bs', q'')
      let items : List (((ℕ → O) → Prop) × List ℕ × Mx) :=
        (Finset.univ : Finset (Fin m → Bool)).toList.flatMap fun Sx =>
          (Finset.univ : Finset (Finset (Fin (ih_fn Sx).1.length))).toList.map fun S =>
            mkBranch Sx S
      have hgpos_eval : ∀ (Sx : Fin m → Bool) (xh : Fin m → O) (vh : ℕ → O),
          evN rows 2 (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN))
            (snocZero (m + n) (push m xh vh)) ↔
          ∀ t : Fin m, Sx t = false → 0 < xh t := by
        intro Sx xh vh
        rw [evN_conjL]
        constructor
        · intro h t hF
          have hmem : (if Sx t = false then OriginalProblems.Patterns.Matrix.neg (.eqn t.val (m + n)) else ttN) ∈
              (List.finRange m).map (fun t => if Sx t = false then .neg (.eqn t.val (m + n)) else ttN) :=
            List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩
          have ht := h _ hmem
          simp only [hF, if_true, evN, OriginalProblems.Patterns.Matrix.eval, snocZero,
            show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt,
            ↓reduceDIte, if_false] at ht
          exact lt_of_le_of_ne zero_le (Ne.symm ht)
        · intro h x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          by_cases hF : Sx t = false
          · simp only [hF, if_true, evN, OriginalProblems.Patterns.Matrix.eval, snocZero,
              show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt,
              ↓reduceDIte, if_false]
            exact ne_of_gt (h t hF)
          · simp only [hF]; exact evN_tt _
      refine ⟨items, ?_, ?_⟩
      · intro it hit
        obtain ⟨Sx, _, h2⟩ := List.mem_flatMap.1 hit
        obtain ⟨S, _, rfl⟩ := List.mem_map.1 h2
        dsimp only [mkBranch]
        let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
        have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
          intro it hit
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
          exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
        let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
        have hbs_len := (Classical.choose_spec (Classical.choose_spec hd)).1
        have hq'S := (Classical.choose_spec (Classical.choose_spec hd)).2.1
        have hgS : (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)).inScope (m + n + 1) := by
          apply conjLN_scope (Nat.succ_pos (m + n))
          intro x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          by_cases hF : Sx t = false
          · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
          · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
        let hgd := sigma_guard_const hR (Classical.choose hd) (m + n + 1)
          (.neg (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)))
          (Classical.choose (Classical.choose_spec hd)) hgS hq'S
        refine ⟨?_, ?_⟩
        · change (Classical.choose hd).length + 1 = rest.length + 1
          rw [hbs_len]
        · have hqS := (Classical.choose_spec hgd.2).1
          have e : (Classical.choose hd).sum + (m + n + 1) = (m :: Classical.choose hd).sum + (n + 1) := by
            simp; omega
          change (Classical.choose hgd.2).inScope ((m :: Classical.choose hd).sum + (n + 1))
          rw [← e]
          exact hqS
      · intro γ hγpos hγle vl vh hvl hvh
        have hbranch_iff : ∀ (Sx : Fin m → Bool) (S : Finset (Fin (ih_fn Sx).1.length))
            (xh : Fin m → O),
            (¬ sigma rows (· ≤ 2) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
                (push m xh (snocZero n vh)) ↔
             ((∀ t : Fin m, Sx t = false → 0 < xh t) ∧
              ∀ j ∈ S, ¬ sigma rows (· ≤ 2) false γ
                ((ih_fn Sx).1.get j).2.2 ((ih_fn Sx).1.get j).2.1 (snocZero (m + n) (push m xh vh)))) := by
          intro Sx S xh
          dsimp only [mkBranch, List.tail_cons]
          let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
          have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
            intro it hit
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
            exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
          let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
          let bs' := Classical.choose hd
          let q' := Classical.choose (Classical.choose_spec hd)
          have hq'S := (Classical.choose_spec (Classical.choose_spec hd)).2.1
          have hq'_iff := (Classical.choose_spec (Classical.choose_spec hd)).2.2
          let gpos : Mx := conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)
          have hgS : gpos.inScope (m + n + 1) := by
            apply conjLN_scope (Nat.succ_pos (m + n))
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
            by_cases hF : Sx t = false
            · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
            · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
          let hgd := sigma_guard_const hR bs' (m + n + 1) (.neg gpos) q' hgS hq'S
          have hq''_iff := (Classical.choose_spec hgd.2).2
          have hq''S := (Classical.choose_spec hgd.2).1
          rw [sigma_congr_scope hR bs' (m + n + 1) _ hq''S _ _ (push_snocZero xh vh)]
          rw [hq''_iff γ hγpos (snocZero (m + n) (push m xh vh))]
          change ¬ (¬ evN rows 2 gpos (snocZero (m + n) (push m xh vh)) ∨
              sigma rows (· ≤ 2) false γ q' bs' (snocZero (m + n) (push m xh vh))) ↔ _
          rw [not_or, not_not, hgpos_eval Sx xh vh, ← hq'_iff γ hγpos]
          constructor
          · rintro ⟨hg, hns⟩
            exact ⟨hg, fun j hj hs => hns ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩, hs⟩⟩
          · rintro ⟨hg, hns⟩
            refine ⟨hg, ?_⟩
            rintro ⟨it, hit, hs⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hit
            exact hns j (Finset.mem_toList.1 hj) hs
        constructor
        · rintro ⟨x, hx, hnot⟩
          let Sx : Fin m → Bool := fun t => decide (x t ≤ Y E)
          let xl : Fin m → O := fun t => if Sx t = true then x t else 0
          let xh : Fin m → O := fun t => if Sx t = true then 0 else x t - Y E
          have hxl_le : ∀ t, Sx t = true → xl t ≤ Y E := fun t ht => by
            simp only [xl, ht, if_true]; exact of_decide_eq_true ht
          have hxh_pos : ∀ t, Sx t = false → 0 < xh t := fun t ht => by
            have hlt : Y E < x t := not_le.1 (of_decide_eq_false ht)
            simp only [xh, ht, Bool.false_eq_true, if_false]
            exact (add_lt_add_iff_left (Y E)).1 (by rwa [add_zero, Ordinal.add_sub_cancel_of_le hlt.le])
          have hxh_lt : ∀ t, xh t < γ := fun t => by
            by_cases ht : Sx t = true
            · simp only [xh, ht, if_true]; exact hγpos
            · simp only [xh, ht]
              exact sub_lt_of_lt_add_N (not_le.1 (of_decide_eq_false (Bool.eq_false_iff.2 ht))).le (hx t)
          let S : Finset (Fin (ih_fn Sx).1.length) :=
            Finset.univ.filter fun j => ((ih_fn Sx).1.get j).1 (push m xl vl)
          refine ⟨mkBranch Sx S,
            List.mem_flatMap.2 ⟨Sx, Finset.mem_toList.2 (Finset.mem_univ _),
              List.mem_map.2 ⟨S, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩⟩,
            ⟨xl, hxl_le, fun j => by simp [S]⟩, ?_⟩
          refine ⟨xh, hxh_lt, ?_⟩
          refine (hbranch_iff Sx S xh).2 ⟨hxh_pos, fun j hj hsig => hnot ?_⟩
          have hx_eq : x = fun t => if Sx t = true then xl t else Y E + xh t := by
            funext t
            by_cases ht : Sx t = true
            · simp [xl, ht]
            · have hlt : Y E < x t := not_le.1 (of_decide_eq_false (Bool.eq_false_iff.2 ht))
              simp [xh, ht, Ordinal.add_sub_cancel_of_le hlt.le]
          change sigma rows (· ≤ 2) false (Y E + γ) p rest (push m x (combineLH Low vl (fun i => Y E + vh i)))
          rw [hx_eq, push_combineLH]
          have hvl' : ∀ i < m + n, pushBool m Sx Low i = true → push m xl vl i ≤ Y E := by
            intro i hi hL
            by_cases him : i < m
            · simp only [pushBool, him, ↓reduceDIte] at hL
              simp only [push, him, ↓reduceDIte]; exact hxl_le ⟨i, him⟩ hL
            · simp only [pushBool, him, ↓reduceDIte] at hL
              simp only [push, him, ↓reduceDIte]; exact hvl (i - m) (by omega) hL
          have hvh' : ∀ i < m + n, pushBool m Sx Low i = false →
              0 < push m xh vh i ∧ push m xh vh i < β := by
            intro i hi hF
            by_cases him : i < m
            · simp only [pushBool, him, ↓reduceDIte] at hF
              simp only [push, him, ↓reduceDIte]
              exact ⟨hxh_pos ⟨i, him⟩ hF, (hxh_lt ⟨i, him⟩).trans_le hγle⟩
            · simp only [pushBool, him, ↓reduceDIte] at hF
              simp only [push, him, ↓reduceDIte]; exact hvh (i - m) (by omega) hF
          have hfn_eq : (fun i => Y E + push m xh vh i) = push m (fun t => Y E + xh t) (fun i => Y E + vh i) := by
            funext i; by_cases him : i < m <;> simp [push, him]
          rw [← hfn_eq, (ih_fn Sx).2.2 γ hγpos hγle (push m xl vl) (push m xh vh) hvl' hvh']
          exact ⟨(ih_fn Sx).1.get j, List.get_mem _ j, (Finset.mem_filter.1 hj).2, hsig⟩
        · rintro ⟨it, hit, hLpred, hsig0⟩
          obtain ⟨Sx, _, h2⟩ := List.mem_flatMap.1 hit
          obtain ⟨S, _, rfl⟩ := List.mem_map.1 h2
          obtain ⟨xl, hxl_le, hS_iff⟩ := hLpred
          obtain ⟨xh, hxh_lt, hnot⟩ := hsig0
          have ⟨hxh_pos, hns⟩ := (hbranch_iff Sx S xh).1 hnot
          let x : Fin m → O := fun t => if Sx t = true then xl t else Y E + xh t
          have hx_lt : ∀ t, x t < Y E + γ := fun t => by
            by_cases ht : Sx t = true
            · simp only [x, ht, if_true]
              exact (hxl_le t ht).trans_lt (lt_add_pos_N (Y E) hγpos)
            · simp only [x, ht]
              exact (add_lt_add_iff_left (Y E)).2 (hxh_lt t)
          refine ⟨x, hx_lt, fun hsig => ?_⟩
          have hvl' : ∀ i < m + n, pushBool m Sx Low i = true → push m xl vl i ≤ Y E := by
            intro i hi hL
            by_cases him : i < m
            · simp only [pushBool, him, ↓reduceDIte] at hL
              simp only [push, him, ↓reduceDIte]; exact hxl_le ⟨i, him⟩ hL
            · simp only [pushBool, him, ↓reduceDIte] at hL
              simp only [push, him, ↓reduceDIte]; exact hvl (i - m) (by omega) hL
          have hvh' : ∀ i < m + n, pushBool m Sx Low i = false →
              0 < push m xh vh i ∧ push m xh vh i < β := by
            intro i hi hF
            by_cases him : i < m
            · simp only [pushBool, him, ↓reduceDIte] at hF
              simp only [push, him, ↓reduceDIte]
              exact ⟨hxh_pos ⟨i, him⟩ hF, (hxh_lt ⟨i, him⟩).trans_le hγle⟩
            · simp only [pushBool, him, ↓reduceDIte] at hF
              simp only [push, him, ↓reduceDIte]; exact hvh (i - m) (by omega) hF
          have hfn_eq : (fun i => Y E + push m xh vh i) = push m (fun t => Y E + xh t) (fun i => Y E + vh i) := by
            funext i; by_cases him : i < m <;> simp [push, him]
          change sigma rows (· ≤ 2) false (Y E + γ) p rest (push m x (combineLH Low vl (fun i => Y E + vh i))) at hsig
          rw [show push m x (combineLH Low vl (fun i => Y E + vh i)) =
              combineLH (pushBool m Sx Low) (push m xl vl) (fun i => Y E + push m xh vh i) by
            rw [hfn_eq]; exact push_combineLH Sx xl (fun t => Y E + xh t) Low vl (fun i => Y E + vh i)] at hsig
          rw [(ih_fn Sx).2.2 γ hγpos hγle (push m xl vl) (push m xh vh) hvl' hvh'] at hsig
          obtain ⟨it', hit', hL', hs'⟩ := hsig
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hit'
          exact hns j ((hS_iff j).1 hL') hs'

/-- Forward transfer along `Y E + ·` for any `k ∈ {1, 2}` given `ShiftBelowN` up to `β`. -/
private theorem tail_shift_fwd (D : Data rows E) (A : AvoidSupply rows E)
    (noFork : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {H α β : O} (hH : rows 1 (X E) (Y E + H)) (hβH : β ≤ H)
    (hS : ShiftBelowN rows 2 (Y E) β)
    (hαpos : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hrow : rows k α β) : rows k (Y E + α) (Y E + β) := by
  have hle : Y E + α ≤ Y E + β := (add_le_add_iff_left (Y E)).2 hαβ
  rw [hR.2 k hk1 hk2]
  refine ⟨hle, fun blocks hlen n p hs v hv => ?_⟩
  let Low : ℕ → Bool := fun i => decide (v i ≤ Y E)
  let vl : ℕ → O := fun i => if Low i = true then v i else 0
  let vh : ℕ → O := fun i => if Low i = true then 0 else v i - Y E
  have hvl : ∀ i < n, Low i = true → vl i ≤ Y E := fun i _ hL => by
    simp only [vl, hL, if_true]; exact of_decide_eq_true hL
  have hvh : ∀ i < n, Low i = false → 0 < vh i ∧ vh i < α := fun i hi hF => by
    have hlt : Y E < v i := not_le.1 (of_decide_eq_false hF)
    simp only [vh, hF, Bool.false_eq_true, if_false]
    exact ⟨(add_lt_add_iff_left (Y E)).1 (by rwa [add_zero, Ordinal.add_sub_cancel_of_le hlt.le]),
      sub_lt_of_lt_add_N hlt.le (hv i hi)⟩
  have hvh_β : ∀ i < n, Low i = false → 0 < vh i ∧ vh i < β := fun i hi hF =>
    ⟨(hvh i hi hF).1, (hvh i hi hF).2.trans_le hαβ⟩
  have hv_eq : ∀ i < n, combineLH Low vl (fun j => Y E + vh j) i = v i := fun i _ => by
    by_cases hL : Low i = true
    · simp [combineLH, vl, hL]
    · have hlt : Y E < v i := not_le.1 (of_decide_eq_false (Bool.eq_false_iff.2 hL))
      simp [combineLH, vh, hL, Ordinal.add_sub_cancel_of_le hlt.le]
  obtain ⟨items, hitems, hiff⟩ := tail_feferman_vaught D A noFork hH hβH hS blocks n p hs Low
  rw [← sigma_congr_scope hR blocks n p hs _ _ hv_eq,
      ← sigma_congr_scope hR blocks n p hs _ _ hv_eq,
      hiff α hαpos hαβ vl vh hvl hvh_β,
      hiff β (hαpos.trans_le hαβ) le_rfl vl vh hvl hvh_β]
  refine exists_congr fun it => and_congr_right fun hit => and_congr_right fun _ => ?_
  have ⟨hl_it, hs_it⟩ := hitems it hit
  have hsnoc : ∀ i < n + 1, snocZero n vh i < α := fun i hi => by
    by_cases hin : i < n
    · by_cases hL : Low i = true
      · simp [snocZero, hin, vh, hL, hαpos]
      · simp [snocZero, hin, (hvh i hin (Bool.eq_false_iff.2 hL)).2]
    · simp [snocZero, hin, hαpos]
  exact ((hR.2 k hk1 hk2 α β).1 hrow).2 it.2.1 (hl_it.le.trans hlen) (n + 1) it.2.2 hs_it
    (snocZero n vh) hsnoc

/-- Backward transfer along `Y E + ·` (unshifting) for any `k ∈ {1, 2}` given `ShiftBelowN` up to `β`. -/
private theorem tail_shift_bwd {α β : O} (hS : ShiftBelowN rows 2 (Y E) β)
    (hαpos : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hrow : rows k (Y E + α) (Y E + β)) : rows k α β := by
  rw [hR.2 k hk1 hk2]
  refine ⟨hαβ, fun blocks hlen n p hs v hv => ?_⟩
  have hshift_sigma : ∀ (bs : List ℕ) (m : ℕ) (q : Mx), q.inScope (bs.sum + m) →
      ∀ (γ : O), γ ≤ β → ∀ (u : ℕ → O), (∀ i < m, u i < β) →
      ∃ q' : Mx, q'.inScope (bs.sum + (m + 1)) ∧
        ∀ (γ' : O), 0 < γ' → γ' ≤ β → ∀ (u' : ℕ → O), (∀ i < m, u' i < β) →
          (sigma rows (· ≤ 2) false γ' q bs u' ↔
           sigma rows (· ≤ 2) false (Y E + γ') q' bs (fun i => if i < m then Y E + u' i else Y E)) := by
    intro bs
    induction bs with
    | nil =>
      intro m q hq _ _ _ _
      refine ⟨q, ?_, fun γ' _ _ u' hu' => ?_⟩
      · exact mx_inScope_mono (by simp) q hq
      · change evN rows 2 q u' ↔ evN rows 2 q (fun i => if i < m then Y E + u' i else Y E)
        apply eval_congrN hR q m _ _ (by simpa using hq)
        intro i hi j hj
        simp only [hi, hj, ↓reduceIte, add_le_add_iff_left]
        refine ⟨trivial, fun r hr1 hr2 => ?_⟩
        by_cases hle : u' i ≤ u' j
        · exact (hS _ _ hle (hu' j hj) r hr1 hr2).symm
        · exact iff_of_false
            (fun h => hle (rows_le_N hR hr2 h))
            (fun h => hle ((add_le_add_iff_left (Y E)).1 (rows_le_N hR hr2 h)))
    | cons d rest ih =>
      intro m q hq γ hγ u hu
      have hq' : q.inScope (rest.sum + (d + m)) := by
        have e : rest.sum + (d + m) = (d :: rest).sum + m := by simp; omega
        rw [e]; exact hq
      obtain ⟨r', hr'S, hr'_iff⟩ := ih (d + m) q hq' γ hγ (fun _ => 0) (fun _ _ => hαpos.trans_le hαβ)
      let guard : Mx := conjLN ((List.finRange d).map fun t => .le (d + m) t.val)
      have hguardS : guard.inScope (d + m + 1) := by
        apply conjLN_scope (Nat.succ_pos (d + m))
        intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
        exact ⟨by omega, by have := t.isLt; omega⟩
      obtain ⟨_, ⟨q'', hq''S, hq''_iff⟩⟩ :=
        sigma_guard_const hR rest (d + m + 1) (.neg guard) r' hguardS hr'S
      have eSum : rest.sum + (d + m + 1) = (d :: rest).sum + (m + 1) := by simp; omega
      refine ⟨q'', by rwa [← eSum], fun γ' hγ'pos hγ'le u' hu' => ?_⟩
      have hguard_ev : ∀ (x : Fin d → O),
          evN rows 2 guard (push d x (fun i => if i < m then Y E + u' i else Y E)) ↔
          ∀ t : Fin d, Y E ≤ x t := by
        intro x
        rw [evN_conjL]
        constructor
        · intro h t
          have ht := h _ (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
          simp only [evN, OriginalProblems.Patterns.Matrix.eval, push, t.isLt, ↓reduceDIte,
            show ¬ (d + m < d) by omega, show d + m - d = m by omega, lt_irrefl, ↓reduceIte] at ht
          exact ht
        · intro h z hz
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hz
          simp only [evN, OriginalProblems.Patterns.Matrix.eval, push, t.isLt, ↓reduceDIte,
            show ¬ (d + m < d) by omega, show d + m - d = m by omega, lt_irrefl, ↓reduceIte]
          exact h t
      constructor
      · rintro ⟨x, hx, hnot⟩
        refine ⟨fun t => Y E + x t, fun t => (add_lt_add_iff_left (Y E)).2 (hx t), ?_⟩
        rw [hq''_iff (Y E + γ') (lt_add_pos_N (Y E) hγ'pos |>.trans_le' zero_le)]
        change ¬ (evN rows 2 (.neg guard) (push d (fun t => Y E + x t) (fun i => if i < m then Y E + u' i else Y E)) ∨
            sigma rows (· ≤ 2) false (Y E + γ') r' rest (push d (fun t => Y E + x t) (fun i => if i < m then Y E + u' i else Y E)))
        change ¬ (¬ evN rows 2 guard (push d (fun t => Y E + x t) (fun i => if i < m then Y E + u' i else Y E)) ∨
            sigma rows (· ≤ 2) false (Y E + γ') r' rest (push d (fun t => Y E + x t) (fun i => if i < m then Y E + u' i else Y E)))
        rw [not_or, not_not, hguard_ev]
        refine ⟨fun _ => le_self_add, ?_⟩
        have hpush_eq : ∀ i < d + m + 1,
            push d (fun t => Y E + x t) (fun i => if i < m then Y E + u' i else Y E) i =
            (if i < d + m then Y E + push d x u' i else Y E) := by
          intro i hi
          by_cases hid : i < d
          · simp [push, hid, show i < d + m by omega]
          · by_cases hidm : i < d + m
            · simp [push, hid, hidm, show i - d < m by omega]
            · simp [push, hid, hidm, show ¬ (i - d < m) by omega]
        rw [sigma_congr_scope hR rest (d + m + 1) r' hr'S _ _ hpush_eq]
        rw [← hr'_iff γ' hγ'pos hγ'le (push d x u') (fun i hi => by
          by_cases hid : i < d
          · simp [push, hid, (hx ⟨i, hid⟩).trans_le hγ'le]
          · simp [push, hid, hu' (i - d) (by omega)])]
        exact hnot
      · rintro ⟨x, hx, hnot⟩
        rw [hq''_iff (Y E + γ') (lt_add_pos_N (Y E) hγ'pos |>.trans_le' zero_le)] at hnot
        change ¬ (¬ evN rows 2 guard (push d x (fun i => if i < m then Y E + u' i else Y E)) ∨
            sigma rows (· ≤ 2) false (Y E + γ') r' rest (push d x (fun i => if i < m then Y E + u' i else Y E))) at hnot
        rw [not_or, not_not, hguard_ev] at hnot
        obtain ⟨hge, hnot'⟩ := hnot
        let x' : Fin d → O := fun t => x t - Y E
        have hx'_lt : ∀ t, x' t < γ' := fun t => sub_lt_of_lt_add_N (hge t) (hx t)
        refine ⟨x', hx'_lt, ?_⟩
        have hpush_eq : ∀ i < d + m + 1,
            push d x (fun i => if i < m then Y E + u' i else Y E) i =
            (if i < d + m then Y E + push d x' u' i else Y E) := by
          intro i hi
          by_cases hid : i < d
          · simp [push, hid, show i < d + m by omega, x', Ordinal.add_sub_cancel_of_le (hge ⟨i, hid⟩)]
          · by_cases hidm : i < d + m
            · simp [push, hid, hidm, show i - d < m by omega]
            · simp [push, hid, hidm, show ¬ (i - d < m) by omega]
        rw [sigma_congr_scope hR rest (d + m + 1) r' hr'S _ _ hpush_eq] at hnot'
        rw [← hr'_iff γ' hγ'pos hγ'le (push d x' u') (fun i hi => by
          by_cases hid : i < d
          · simp [push, hid, (hx'_lt ⟨i, hid⟩).trans_le hγ'le]
          · simp [push, hid, hu' (i - d) (by omega)])] at hnot'
        exact hnot'
  obtain ⟨q', hq'S, hq'_iff⟩ := hshift_sigma blocks n p hs β le_rfl v (fun i hi => (hv i hi).trans_le hαβ)
  rw [hq'_iff α hαpos hαβ v (fun i hi => (hv i hi).trans_le hαβ),
      hq'_iff β (hαpos.trans_le hαβ) le_rfl v (fun i hi => (hv i hi).trans_le hαβ)]
  have hv_lt : ∀ i < n + 1, (if i < n then Y E + v i else Y E) < Y E + α := fun i _ => by
    by_cases hin : i < n
    · simp [hin, (add_lt_add_iff_left (Y E)).2 (hv i hin)]
    · simp [hin, lt_add_pos_N (Y E) hαpos]
  exact ((hR.2 k hk1 hk2 (Y E + α) (Y E + β)).1 hrow).2 blocks hlen (n + 1) q' hq'S _ hv_lt

/-- **Tail shift isomorphism**: whenever `rows 1 (E * ω) (E * ω + E + H)` holds and
`E * ω` has no fork (`noFork`), `u ↦ (E * ω + E) + u` is an exact `(≤, rows 1, rows 2)`-isomorphism
from `[0, H]` onto `[Y E, Y E + H]`. -/
theorem tail_shift_iso (D : Data rows E) (A : AvoidSupply rows E)
    (noFork : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {H : O} (hH : rows 1 (X E) (Y E + H)) :
    ∀ v ≤ H, ∀ u ≤ v, ∀ k, 1 ≤ k → k ≤ 2 →
      (rows k (Y E + u) (Y E + v) ↔ rows k u v) := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro hvH u huv k hk1 hk2
    rcases eq_zero_or_pos u with rfl | hupos
    · rcases eq_zero_or_pos v with rfl | hvpos
      · simp only [add_zero]
        exact iff_of_true (rows_refl hR hk1 hk2 _) (rows_refl hR hk1 hk2 _)
      · simp only [add_zero]
        have h1 : ¬ rows k (Y E) (Y E + v) := fun h =>
          tail_noTargetSucc D A
            (RnUpperWitness.rows1_between' hR le_self_add
              (Order.add_one_le_of_lt (lt_add_pos_N (Y E) hvpos))
              (rows_down_N hR (by decide) hk2 hk1 h))
        have h2 : ¬ rows k 0 v := fun h =>
          hardWall_zero_N hR (by decide) 0 le_rfl v hvpos
            (rows_down_N hR (by decide) hk2 hk1 h)
        exact iff_of_false h1 h2
    · have hS : ShiftBelowN rows 2 (Y E) v := fun a b hab hbv r hr1 hr2 =>
        ih b hbv (hbv.le.trans hvH) a hab r hr1 hr2
      exact ⟨tail_shift_bwd hS hupos huv hk1 hk2,
             tail_shift_fwd D A noFork hH hvH hS hupos huv hk1 hk2⟩

end TailShiftIso

/-! ## Section 2: General Ordinal Strip Reflection and Limit-Tail Reach -/

section OrdinalStripAndLimitReach

variable {E : O}

private def Atoms2 (x y x' y' : O) : Prop :=
  (x ≤ y ↔ x' ≤ y') ∧ (rows 1 x y ↔ rows 1 x' y') ∧ (rows 2 x y ↔ rows 2 x' y')

private theorem Atoms2.trans {x y x' y' x'' y'' : O}
    (a : Atoms2 x y x' y') (b : Atoms2 x' y' x'' y'') : Atoms2 x y x'' y'' :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩

private theorem Atoms2.refl {x y : O} : Atoms2 x y x y := ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

private theorem atoms2_rev {x y x' y' : O} (h : y < x) (h' : y' < x') : Atoms2 x y x' y' :=
  ⟨iff_of_false h.not_ge h'.not_ge,
   iff_of_false (fun q => h.not_ge (presented_row_le hR (by decide) q))
     (fun q => h'.not_ge (presented_row_le hR (by decide) q)),
   iff_of_false (fun q => h.not_ge (presented_row_le hR le_rfl q))
     (fun q => h'.not_ge (presented_row_le hR le_rfl q))⟩

private theorem cross_to_later2 (D : Data rows E) {k : ℕ} (_hk : 1 ≤ k) {u y : O}
    (hu : u < E * (k : O)) (hy : E * (k : O) ≤ y) (r : rows 1 (E * (k : O)) y) :
    (rows 1 u y ↔ rows 1 u (E * (k : O))) ∧ ¬ rows 2 u y := by
  have cmp : rows 1 u y ↔ rows 1 u (E * (k : O)) :=
    ⟨fun h => RnUpperWitness.rows1_between' hR hu.le hy h,
     fun h => RnUpperWitness.rows1_trans' hR h r⟩
  refine ⟨cmp, ?_⟩
  intro h
  have one := rows2_rows1 hR h
  obtain ⟨j, hj, rfl⟩ := D.reacher_eq hR hu le_rfl (D.hYmul_nat u hu)
    (hu.trans (D.mul_nat_lt_omega k)) (cmp.1 one)
  exact D.root_noRow2 hR hj (hu.trans_le hy)
    (fun z hz hz' => RnUpperWitness.rows1_between' hR hz hz'.le one) h

private noncomputable def clipOrd (E e : O) (K : ℕ) (z : O) : O :=
  if z < E * ω then z
  else if z < E * ω + E then E * (K : O) + (e * ω + (z - E * ω))
  else E * (K : O) + (e * ω + e + (z - (E * ω + E)))

private inductive FitsOrd (E e : O) (K : ℕ) (H : O) : O → Prop
  | low {z} : z < E * (K : O) → FitsOrd E e K H z
  | middle {d} : d < e → FitsOrd E e K H (E * ω + d)
  | last {r : O} : r ≤ H → FitsOrd E e K H (E * ω + E + r)

private theorem clipOrd_low (D : Data rows E) (K : ℕ) {z e : O} (h : z < E * (K : O)) :
    clipOrd E e K z = z :=
  if_pos (h.trans (D.mul_nat_lt_omega K))

private theorem clipOrd_middle (K : ℕ) {e d : O} (h : d < e) (he : e < E) :
    clipOrd E e K (E * ω + d) = E * (K : O) + (e * ω + d) := by
  rw [clipOrd, if_neg (not_lt_of_ge le_self_add), if_pos ((add_lt_add_iff_left _).2 (h.trans he)),
    Ordinal.add_sub_cancel]

private theorem clipOrd_last (K : ℕ) (e r : O) :
    clipOrd E e K (E * ω + E + r) = E * (K : O) + (e * ω + e + r) := by
  rw [clipOrd, if_neg (not_lt_of_ge (le_self_add.trans le_self_add)),
    if_neg (not_lt_of_ge le_self_add), Ordinal.add_sub_cancel]

private theorem clipOrd_bound (D : Data rows E) {e H : O} {K : ℕ}
    (hr : e * ω + e + H < E) {z : O} (hz : FitsOrd E e K H z) : clipOrd E e K z < E * ω := by
  have hy : e * ω + e < E := le_self_add.trans_lt hr
  have he : e < E := le_add_self.trans_lt hy
  cases hz with
  | low h => rw [clipOrd_low D K h]; exact h.trans (D.mul_nat_lt_omega K)
  | middle h =>
    rw [clipOrd_middle K h he]
    exact (((add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 h).trans hy)).trans_eq
      (eps_mul_succ' E K).symm).trans (D.mul_nat_lt_omega (K + 1))
  | last h =>
    rw [clipOrd_last]
    have h' := ((add_le_add_iff_left (e * ω + e)).2 h).trans_lt hr
    exact (((add_lt_add_iff_left _).2 h').trans_eq
      (eps_mul_succ' E K).symm).trans (D.mul_nat_lt_omega (K + 1))

private theorem clipOrd_type (D : Data rows E) (A : AvoidSupply rows E)
    (nfE : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {e H : O} (De : Data rows e) (Ae : AvoidSupply rows e)
    (nfe : ∀ z, X e < z → rows 2 (X e) z → z = Y e)
    {K : ℕ} (hK : 1 ≤ K) (hr : e * ω + e + H < E)
    (hBig : rows 1 (X E) (Y E + H)) (hSmall : rows 1 (X e) (Y e + H))
    {u v : O} (hu : FitsOrd E e K H u) (hv : FitsOrd E e K H v) :
    Atoms2 u v (clipOrd E e K u) (clipOrd E e K v) := by
  let B := E * (K : O)
  have hE : Y e < E := le_self_add.trans_lt hr
  have he : e < E := le_add_self.trans_lt hE
  have rEY : rows 1 B (Y E + H) :=
    RnUpperWitness.rows1_trans' hR (D.chain_omega hR hK) hBig
  have pairE : rows 2 (X E) (Y E) := pair_of_cover_supply hR D A
  have paire : rows 2 (X e) (Y e) := pair_of_cover_supply hR De Ae
  have cross {a z o : O} (ha : a < B) (hz : X E ≤ z) (hzY : z ≤ Y E + H) (ho : o < E) :
      Atoms2 a z a (B + o) := by
    have r := RnUpperWitness.rows1_between' hR ((D.mul_nat_lt_omega K).le.trans hz) hzY rEY
    have p := cross_to_later2 D hK ha ((D.mul_nat_lt_omega K).le.trans hz) r
    have q := cross_to_later2 D hK ha le_self_add ((D.blocks hR K hK).2 _ ho)
    exact ⟨iff_of_true ((ha.trans (D.mul_nat_lt_omega K)).le.trans hz) (ha.le.trans le_self_add),
      p.1.trans q.1.symm, iff_of_false p.2 q.2⟩
  have shiftHigh {a b : O} (hap : 0 < a) (hab : a ≤ b) : Atoms2 a b (B + a) (B + b) := by
    have h := D.shift_pos hR hK hap hab
    exact ⟨(add_le_add_iff_left _).symm, h.1.symm, h.2.symm⟩
  have monot {r : O} (h : r ≤ H) : Y e + r < E :=
    ((add_le_add_iff_left (Y e)).2 h).trans_lt hr
  have tailEnd {d r : O} (hd : d < e) (hj : r ≤ H) :
      Atoms2 (X E + d) (Y E + r) (X e + d) (Y e + r) := by
    refine ⟨iff_of_true (((add_le_add_iff_left _).2 (hd.trans he).le).trans le_self_add)
      (((add_le_add_iff_left _).2 hd.le).trans le_self_add), ?_⟩
    rcases eq_zero_or_pos d with rfl | h
    · simp only [add_zero]
      have h1 : rows 1 (X E) (Y E + r) := RnUpperWitness.rows1_between' hR
        (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 hj) hBig
      have h2 : rows 1 (X e) (Y e + r) := RnUpperWitness.rows1_between' hR
        (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 hj) hSmall
      refine ⟨iff_of_true h1 h2, ?_⟩
      rcases eq_zero_or_pos r with rfl | hr0
      · simpa only [add_zero] using iff_of_true pairE paire
      · exact iff_of_false
          (fun q => (lt_add_pos_N (Y E) hr0).ne (nfE _ ((lt_add_pos _ D.pos).trans (lt_add_pos_N _ hr0)) q).symm)
          (fun q => (lt_add_pos_N (Y e) hr0).ne (nfe _ ((lt_add_pos _ De.pos).trans (lt_add_pos_N _ hr0)) q).symm)
    · have t : ¬ rows 1 (X E + d) (Y E + r) := fun p =>
        Data.interior_not_to_end hR D A h (hd.trans he)
          (RnUpperWitness.rows1_between' hR ((add_le_add_iff_left _).2 (hd.trans he).le) le_self_add p)
      have t' : ¬ rows 1 (X e + d) (Y e + r) := fun p =>
        Data.interior_not_to_end hR De Ae h hd
          (RnUpperWitness.rows1_between' hR ((add_le_add_iff_left _).2 hd.le) le_self_add p)
      exact ⟨iff_of_false t t',
        iff_of_false (fun r => t (rows2_rows1 hR r)) (fun r => t' (rows2_rows1 hR r))⟩
  cases hu with
  | low hu =>
    cases hv with
    | low hv => rw [clipOrd_low D _ hu, clipOrd_low D _ hv]; exact Atoms2.refl
    | middle hv =>
      rw [clipOrd_low D _ hu, clipOrd_middle _ hv he]
      exact cross hu le_self_add (((add_le_add_iff_left _).2 (hv.trans he).le).trans le_self_add)
        (((add_lt_add_iff_left _).2 hv).trans hE)
    | last h =>
      rw [clipOrd_low D _ hu, clipOrd_last]
      exact cross hu (le_self_add.trans le_self_add)
        ((add_le_add_iff_left _).2 h) (monot h)
  | middle hu =>
    rename_i d
    cases hv with
    | low hv =>
      rw [clipOrd_middle _ hu he, clipOrd_low D _ hv]
      exact atoms2_rev ((hv.trans (D.mul_nat_lt_omega K)).trans_le le_self_add)
        (hv.trans_le le_self_add)
    | middle hv =>
      rename_i f
      rw [clipOrd_middle _ hu he, clipOrd_middle _ hv he]
      rcases le_or_gt d f with hd | hd
      · have ht := positiveTailIso hR D A De Ae he d f hd hv
        exact Atoms2.trans ⟨(add_le_add_iff_left _).trans (add_le_add_iff_left _).symm, ht.1, ht.2⟩
          (shiftHigh (De.one_lt_mul_omega.le.trans_lt' zero_lt_one |>.trans_le le_self_add)
            ((add_le_add_iff_left _).2 hd))
      · exact atoms2_rev ((add_lt_add_iff_left _).2 hd)
          ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 hd))
    | last h =>
      rw [clipOrd_middle _ hu he, clipOrd_last]
      exact (tailEnd hu h).trans (shiftHigh (zero_lt_one.trans De.one_lt_mul_omega |>.trans_le le_self_add)
        (((add_le_add_iff_left _).2 hu.le).trans le_self_add))
  | @last r h =>
    cases hv with
    | low hv =>
      rw [clipOrd_last, clipOrd_low D _ hv]
      exact atoms2_rev ((hv.trans (D.mul_nat_lt_omega K)).trans_le (le_self_add.trans le_self_add))
        (hv.trans_le le_self_add)
    | middle hv =>
      rw [clipOrd_last, clipOrd_middle _ hv he]
      exact atoms2_rev (((add_lt_add_iff_left _).2 (hv.trans he)).trans_le le_self_add)
        ((add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 hv).trans_le le_self_add))
    | @last s h' =>
      rw [clipOrd_last, clipOrd_last]
      rcases le_or_gt r s with ha | ha
      · have hiso1 : rows 1 (Y E + r) (Y E + s) ↔ rows 1 (Y e + r) (Y e + s) :=
          (tail_shift_iso D A nfE hBig s h' r ha 1 le_rfl (by decide)).trans
            (tail_shift_iso De Ae nfe hSmall s h' r ha 1 le_rfl (by decide)).symm
        have hiso2 : rows 2 (Y E + r) (Y E + s) ↔ rows 2 (Y e + r) (Y e + s) :=
          (tail_shift_iso D A nfE hBig s h' r ha 2 (by decide) le_rfl).trans
            (tail_shift_iso De Ae nfe hSmall s h' r ha 2 (by decide) le_rfl).symm
        exact Atoms2.trans
          ⟨(add_le_add_iff_left _).trans (add_le_add_iff_left _).symm, hiso1, hiso2⟩
          (shiftHigh (zero_lt_one.trans De.one_lt_mul_omega |>.trans_le (le_self_add.trans le_self_add))
            ((add_le_add_iff_left _).2 ha))
      · exact atoms2_rev ((add_lt_add_iff_left _).2 ha)
          ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 ha))

/-- Cofinal smaller native pairs reaching `H` past their target block. -/
def CofinalReachOrd (E H : O) : Prop :=
  ∀ d < E, ∃ e : O, d < e ∧ e < E ∧ Data rows e ∧ AvoidSupply rows e ∧
    (∀ z, X e < z → rows 2 (X e) z → z = Y e) ∧ rows 1 (X e) (Y e + H)

/-- **General ordinal strip reflection**: given cofinal `H`-reaches below `E` (with `H < E`),
a one-point extension `Y E + H + 1` is reflected into `X E`. -/
theorem finiteStrip_step_ord (D : Data rows E) (A : AvoidSupply rows E)
    (nfE : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    (mul : IsPrincipal (· * ·) E) (hw : ω + 1 < E)
    {H : O} (hHE : H < E) (C : CofinalReachOrd E H)
    (hBig : rows 1 (X E) (Y E + H)) :
    rows 1 (X E) (Y E + H + 1) := by
  have hXY : X E ≤ Y E + H + 1 := le_self_add.trans (le_self_add.trans le_self_add)
  rw [hR.2 1 one_pos (by decide : 1 ≤ 2)]
  refine ⟨hXY, ?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a, ha, hh⟩
      exact ⟨a, fun t => (ha t).trans_le hXY, hh⟩
    · rintro ⟨a, ha, hh⟩
      let W (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else v (i - m)
      have hW : ∀ i < m + n, W i ≤ Y E + H := by
        intro i hi
        dsimp [W]
        split_ifs with h
        · exact Order.lt_add_one_iff.1 (ha ⟨i, h⟩)
        · exact (hv _ (by omega)).le.trans (le_self_add.trans le_self_add)
      let low := (Finset.range (m + n)).filter (fun i => W i < X E)
      let mid := (Finset.range (m + n)).filter (fun i => X E ≤ W i ∧ W i < Y E)
      have xl : low.sup W < X E := (Finset.sup_lt_iff
        (show (⊥ : O) < X E from zero_lt_one.trans D.one_lt_mul_omega)).2
        (fun i hi => (Finset.mem_filter.1 hi).2)
      have xm : mid.sup (fun i => W i - X E) < E :=
        (Finset.sup_lt_iff (show (⊥ : O) < E from D.pos)).2 (fun i hi =>
          sub_lt_of_lt_add' (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2)
      obtain ⟨k, hk⟩ := D.exists_block_above xl
      let K := k + 1
      have hK : 1 ≤ K := by dsimp [K]; omega
      obtain ⟨e, hm, he, De, Ae, nfe, hSmall⟩ := C _ xm
      have hr : e * ω + e + H < E := by
        have h1 : e * ω + e < E := by rw [← mul_add_one]; exact mul he hw
        exact D.ap h1 hHE
      have fits : ∀ i < m + n, FitsOrd E e K H (W i) := by
        intro i hi
        by_cases q : W i < X E
        · exact .low ((Finset.le_sup (f := W)
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, q⟩)).trans_lt hk)
        · by_cases t : W i < Y E
          · have hsub : W i - X E < e := ((Finset.le_sup (f := fun i => W i - X E))
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, le_of_not_gt q, t⟩)).trans_lt hm
            exact (Ordinal.add_sub_cancel_of_le (le_of_not_gt q)) ▸ FitsOrd.middle hsub
          · have hleY : Y E ≤ W i := le_of_not_gt t
            have hrle : W i - Y E ≤ H :=
              (add_le_add_iff_left (Y E)).1 ((Ordinal.add_sub_cancel_of_le hleY).trans_le (hW i hi))
            exact (Ordinal.add_sub_cancel_of_le hleY) ▸ FitsOrd.last hrle
      let a' (t : Fin m) := clipOrd E e K (a t)
      have hab : ∀ t, a' t < X E := by
        intro t
        have hfit := fits t.val (by have := t.isLt; omega)
        have eq : W t.val = a t := by simp [W, t.isLt]
        exact clipOrd_bound D hr (eq ▸ hfit)
      refine ⟨a', hab, ?_⟩
      intro hp
      apply hh
      change ev rows p W
      have hs' : p.inScope (m + n) := by simpa using hs
      have st : SameType rows (m + n) W (fun i => clipOrd E e K (W i)) :=
        fun i hi j hj => clipOrd_type D A nfE De Ae nfe hK hr hBig hSmall (fits i hi) (fits j hj)
      refine (eval_congr hR p _ _ _ hs' st).2 ?_
      change ev rows p (fun i => if h : i < m then a' ⟨i, h⟩ else v (i - m)) at hp
      have eqq (i : ℕ) (hi : i < m + n) :
          (if h : i < m then a' ⟨i, h⟩ else v (i - m)) = clipOrd E e K (W i) := by
        by_cases im : i < m
        · simp [W, a', im]
        · have q := hv (i - m) (by omega)
          change v (i - m) < E * ω at q
          simp [W, im, clipOrd, q]
      exact (eval_congr_eq hR p hs' eqq).1 hp
  | _ :: _ :: _, hl => exact absurd hl (by simp)

/-- **Limit-tail reach transfer**: if `rows 1 (X E) (Y E + κ)` and `rows 1 κ L` (with `0 < κ ≤ L`),
then `rows 1 (X E) (Y E + L)`. -/
theorem reach_of_kappa_reach (D : Data rows E) (A : AvoidSupply rows E)
    (nfE : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    {κ L : O} (hκ0 : 0 < κ) (hκL : κ ≤ L)
    (hRκ : rows 1 (X E) (Y E + κ)) (hκ_reach : rows 1 κ L) :
    rows 1 (X E) (Y E + L) := by
  suffices h : ∀ z ≤ L, κ ≤ z → rows 1 (X E) (Y E + z) from h L le_rfl hκL
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hzL hκz
    rcases hκz.eq_or_lt with rfl | hκlt
    · exact hRκ
    · rcases Ordinal.zero_or_succ_or_isSuccLimit z with rfl | ⟨w, rfl⟩ | hlim
      · exact (not_lt_zero (hκ0.trans hκlt)).elim
      · have hκw : κ ≤ w := Order.lt_add_one_iff.1 hκlt
        have hwL : w < L := (lt_add_one w).trans_le hzL
        have hRw : rows 1 (X E) (Y E + w) := ih w (lt_add_one w) hwL.le hκw
        have hκw1 : rows 1 κ (w + 1) :=
          RnUpperWitness.rows1_between' hR (hκw.trans le_self_add) hzL hκ_reach
        have hXY : X E ≤ Y E + (w + 1) := le_self_add.trans le_self_add
        rw [hR.2 1 one_pos (by decide : 1 ≤ 2)]
        refine ⟨hXY, ?_⟩
        intro blocks hlen n p hs v hv
        match blocks, hlen with
        | [], _ => exact Iff.rfl
        | [m], _ =>
          constructor
          · rintro ⟨a, ha, hh⟩
            exact ⟨a, fun t => (ha t).trans_le hXY, hh⟩
          · rintro ⟨a, ha, hh⟩
            let N := m + n
            let W (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else v (i - m)
            have hW : ∀ i < N, W i ≤ Y E + w := fun i hi => by
              dsimp [W]
              split_ifs with h
              · exact Order.lt_add_one_iff.1 (by simpa [add_assoc] using ha ⟨i, h⟩)
              · exact (hv _ (by omega)).le.trans (le_self_add.trans le_self_add)
            let High (i : ℕ) : Bool := decide (Y E < W i)
            let u (i : ℕ) : O := if High i = true then W i - Y E else 0
            have hu_lt : ∀ i < N, u i < w + 1 := fun i hi => by
              by_cases hH : High i = true
              · have hgt : Y E < W i := of_decide_eq_true hH
                have hle : W i - Y E ≤ w :=
                  (add_le_add_iff_left (Y E)).1 ((Ordinal.add_sub_cancel_of_le hgt.le).trans_le (hW i hi))
                simp only [u, hH, if_true]
                exact hle.trans_lt (lt_add_one w)
              · simp only [u, hH]; exact hκ0.trans_le (hκw.trans le_self_add)
            have hu_pos : ∀ i < N, High i = true → 0 < u i := fun i _ hH => by
              have hgt : Y E < W i := of_decide_eq_true hH
              simp only [u, hH, if_true]
              exact (add_lt_add_iff_left (Y E)).1 (by rwa [add_zero, Ordinal.add_sub_cancel_of_le hgt.le])
            let T := tblN rows 2 (N + 1) (snocZero N u)
            let χ : Mx := .neg (diagN T)
            have hχS : χ.inScope ([N].sum + 1) := by
              have e : [N].sum + 1 = N + 1 := by simp
              rw [e]; exact diagN_scope (Nat.succ_pos N) T
            have hsat : sigma rows (· ≤ 2) false (w + 1) χ [N] (fun _ => 0) := by
              refine ⟨fun t => u t.val, fun t => hu_lt t.val t.isLt, ?_⟩
              change ¬ ¬ evN rows 2 (diagN T) (push N (fun t => u t.val) (fun _ => 0))
              rw [not_not, evN_diag]
              apply tbl_eq_of_sameTypeN
              intro i hi j hj
              have heq : ∀ r < N + 1, push N (fun t => u t.val) (fun _ => 0) r = snocZero N u r := by
                intro r hr
                by_cases hN : r < N
                · simp [push, snocZero, hN]
                · simp [push, snocZero, hN]
              rw [heq i hi, heq j hj]
              exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
            have hrefl := ((hR.2 1 one_pos (by decide) κ (w + 1)).1 hκw1).2 [N] (by simp) 1 χ hχS
              (fun _ => 0) (fun _ _ => hκ0)
            obtain ⟨u', hu'_lt, hu'_sat⟩ := hrefl.2 hsat
            change ¬ ¬ evN rows 2 (diagN T) (push N u' (fun _ => 0)) at hu'_sat
            rw [not_not, evN_diag] at hu'_sat
            have hST := sameTypeN_of_tbl hu'_sat
            have hu'_pos : ∀ i (hi : i < N), High i = true → 0 < u' ⟨i, hi⟩ := fun i hi hH => by
              have h0 := (hST N (by omega) i (by omega)).1
              have h1 := (hST i (by omega) N (by omega)).1
              simp only [push, show ¬ (N < N) by omega, hi, ↓reduceDIte, snocZero,
                ↓reduceIte] at h0 h1
              have hlt : 0 < u i := hu_pos i hi hH
              exact lt_of_le_of_ne zero_le (fun heq => hlt.not_ge (h1.1 (by rw [← heq])))
            let a'' (t : Fin m) : O :=
              if High t.val = true then Y E + u' ⟨t.val, by have := t.isLt; omega⟩ else a t
            have ha''_lt : ∀ t : Fin m, a'' t < Y E + κ := fun t => by
              by_cases hH : High t.val = true
              · simp only [a'', hH, if_true]
                exact (add_lt_add_iff_left (Y E)).2 (hu'_lt _)
              · simp only [a'', hH]
                have hle : W t.val ≤ Y E := not_lt.1 (of_decide_eq_false (Bool.eq_false_iff.2 hH))
                have eq : W t.val = a t := by simp [W, t.isLt]
                exact (eq ▸ hle).trans_lt (lt_add_pos_N (Y E) hκ0)
            let W' (i : ℕ) : O := if h : i < m then a'' ⟨i, h⟩ else v (i - m)
            have hW'_same : SameType rows N W W' := by
              intro i hi j hj
              have hS_w : ∀ a b, a ≤ b → b ≤ w → ∀ k, 1 ≤ k → k ≤ 2 →
                  (rows k (Y E + a) (Y E + b) ↔ rows k a b) := fun a b hab hbw =>
                tail_shift_iso D A nfE hRw b hbw a hab
              have hW_split : ∀ r (hr : r < N),
                  (High r = false → W r ≤ Y E ∧ W' r = W r) ∧
                  (High r = true → W r = Y E + u r ∧ W' r = Y E + u' ⟨r, hr⟩) := by
                intro r hr
                constructor
                · intro hF
                  have hle : W r ≤ Y E := not_lt.1 (of_decide_eq_false hF)
                  refine ⟨hle, ?_⟩
                  by_cases hm : r < m
                  · simp [W', W, a'', hm, hF]
                  · simp [W', W, hm]
                · intro hT
                  have hgt : Y E < W r := of_decide_eq_true hT
                  refine ⟨by simp [u, hT, Ordinal.add_sub_cancel_of_le hgt.le], ?_⟩
                  have hm : r < m := by
                    by_contra hnm
                    have hv_lt : v (r - m) < X E := hv (r - m) (by omega)
                    have : W r < Y E := by
                      simpa [W, hnm] using hv_lt.trans (lt_add_pos _ D.pos)
                    exact hgt.not_ge this.le
                  simp [W', a'', hm, hT]
              by_cases hHi : High i = true <;> by_cases hHj : High j = true
              · obtain ⟨ei, ei'⟩ := (hW_split i hi).2 hHi
                obtain ⟨ej, ej'⟩ := (hW_split j hj).2 hHj
                have hty := hST i (by omega) j (by omega)
                simp only [push, hi, hj, ↓reduceDIte, snocZero, ↓reduceIte] at hty
                rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
                refine ⟨hty.1.symm, ?_, ?_⟩
                · by_cases hle : u i ≤ u j
                  · have hle' : u' ⟨i, hi⟩ ≤ u' ⟨j, hj⟩ := hty.1.2 hle
                    rw [hS_w _ _ hle (Order.lt_add_one_iff.1 (hu_lt j hj)) 1 le_rfl (by decide),
                        hS_w _ _ hle' ((hu'_lt ⟨j, hj⟩).le.trans hκw) 1 le_rfl (by decide)]
                    exact (hty.2 1 le_rfl (by decide)).symm
                  · have hle' : ¬ u' ⟨i, hi⟩ ≤ u' ⟨j, hj⟩ := fun h => hle (hty.1.1 h)
                    exact iff_of_false
                      (fun h => hle ((add_le_add_iff_left (Y E)).1 (presented_row_le hR (by decide) h)))
                      (fun h => hle' ((add_le_add_iff_left (Y E)).1 (presented_row_le hR (by decide) h)))
                · by_cases hle : u i ≤ u j
                  · have hle' : u' ⟨i, hi⟩ ≤ u' ⟨j, hj⟩ := hty.1.2 hle
                    rw [hS_w _ _ hle (Order.lt_add_one_iff.1 (hu_lt j hj)) 2 (by decide) le_rfl,
                        hS_w _ _ hle' ((hu'_lt ⟨j, hj⟩).le.trans hκw) 2 (by decide) le_rfl]
                    exact (hty.2 2 (by decide) le_rfl).symm
                  · have hle' : ¬ u' ⟨i, hi⟩ ≤ u' ⟨j, hj⟩ := fun h => hle (hty.1.1 h)
                    exact iff_of_false
                      (fun h => hle ((add_le_add_iff_left (Y E)).1 (presented_row_le hR le_rfl h)))
                      (fun h => hle' ((add_le_add_iff_left (Y E)).1 (presented_row_le hR le_rfl h)))
              · obtain ⟨ei, ei'⟩ := (hW_split i hi).2 hHi
                obtain ⟨hjY, ej'⟩ := (hW_split j hj).1 (Bool.eq_false_iff.2 hHj)
                have hlt : W j < W i := hjY.trans_lt (by rw [ei]; exact lt_add_pos_N _ (hu_pos i hi hHi))
                have hlt' : W' j < W' i := by
                  rw [ej', ei']; exact hjY.trans_lt (lt_add_pos_N _ (hu'_pos i hi hHi))
                exact atoms2_rev hlt hlt'
              · obtain ⟨hiY, ei'⟩ := (hW_split i hi).1 (Bool.eq_false_iff.2 hHi)
                obtain ⟨ej, ej'⟩ := (hW_split j hj).2 hHj
                have hlt : Y E < W j := by rw [ej]; exact lt_add_pos_N _ (hu_pos j hj hHj)
                have hlt' : Y E < W' j := by rw [ej']; exact lt_add_pos_N _ (hu'_pos j hj hHj)
                have hle : W j ≤ Y E + w := hW j hj
                have hle' : W' j ≤ Y E + w := by
                  rw [ej']; exact (add_le_add_iff_left _).2 ((hu'_lt ⟨j, hj⟩).le.trans hκw)
                rw [ei']
                exact ⟨iff_of_true (hiY.trans hlt.le) (hiY.trans hlt'.le),
                  (tail_cross_rowOne D A hRw hiY hlt hle).trans
                    (tail_cross_rowOne D A hRw hiY hlt' hle').symm,
                  iff_of_false
                    (tail_cross_noRowTwo D A nfE hRw hiY hlt hle)
                    (tail_cross_noRowTwo D A nfE hRw hiY hlt' hle')⟩
              · obtain ⟨_, ei'⟩ := (hW_split i hi).1 (Bool.eq_false_iff.2 hHi)
                obtain ⟨_, ej'⟩ := (hW_split j hj).1 (Bool.eq_false_iff.2 hHj)
                rw [ei', ej']; exact Atoms2.refl
            have hnot' : ¬ ev rows p W' := fun hp =>
              hh ((eval_congr hR p N W W' (by simpa using hs) hW'_same).2 hp)
            have key := ((hR.2 1 one_pos (by decide) (X E) (Y E + κ)).1 hRκ).2 [m] (by simp) n p hs v hv
            exact key.2 ⟨a'', ha''_lt, hnot'⟩
        | _ :: _ :: _, hl => exact absurd hl (by simp)
      · have hx : X E < Y E + z := (lt_add_pos _ D.pos).trans (lt_add_pos_N _ (hκ0.trans hκlt))
        refine Proofs.N61.rowOne_right_at_limit hR (by decide) hx ?_ ?_
        · intro q hq
          exact ⟨q + 1, (isSuccLimit_add (Y E) hlim).succ_lt hq, lt_add_one q⟩
        · intro q h1 h2
          by_cases hq : q ≤ Y E + κ
          · exact RnUpperWitness.rows1_between' hR h1 hq hRκ
          · have hgt : Y E + κ < q := lt_of_not_ge hq
            have hleY : Y E ≤ q := le_self_add.trans hgt.le
            have eq := Ordinal.add_sub_cancel_of_le hleY
            have hlt : q - Y E < z := (add_lt_add_iff_left (Y E)).1 (by rwa [eq])
            have hκle : κ ≤ q - Y E := (add_le_add_iff_left (Y E)).1 (by rw [eq]; exact hgt.le)
            rw [← eq]
            exact ih (q - Y E) hlt (hlt.le.trans hzL) hκle

end OrdinalStripAndLimitReach

/-! ## Section 3: The Uniform Jump Operation `jumpOp c q` -/

section UniformJumpOp

def hasZeroEdgeBool (q : ℕ) : Bool :=
  (List.range (size q)).any fun j => decide (0 < j ∧ rawRowBit q 1 0 j = true)

theorem hasZeroEdgeBool_iff {q : ℕ} : hasZeroEdgeBool q = true ↔ HasZeroEdge q := by
  simp only [hasZeroEdgeBool, List.any_eq_true, List.mem_range, decide_eq_true_eq, HasZeroEdge]
  constructor
  · rintro ⟨j, hj, hj0, hbit⟩
    exact ⟨j, hj0, hj, (rawRowBit_spec q 1 0 j (by decide)).1 hbit⟩
  · rintro ⟨j, hj0, hj, hrel⟩
    exact ⟨j, hj, hj0, (rawRowBit_spec q 1 0 j (by decide)).2 hrel⟩

/-- Uniform jump layer when `q` has a positive least cover (`HasZeroEdge q`):
places all `size q` nodes of `q` strictly after the pair target `b = size c + 1`. -/
def jumpLayerPos (c q : ℕ) : ℕ :=
  encodeMatrix 2 (size c + 2 + size q) fun k i j =>
    rawRowBit (layer c (size q)) k i j ||
      decide (size c + 2 ≤ i ∧ size c + 2 ≤ j ∧
        rawRowBit q k (i - (size c + 2)) (j - (size c + 2)) = true)

theorem jumpLayerPos_size (c q : ℕ) : size (jumpLayerPos c q) = size c + 2 + size q :=
  size_encodeMatrix _ _ _

theorem jumpLayerPos_rel {c q k i j : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c + 2 + size q) (hj : j < size c + 2 + size q) :
    rel (jumpLayerPos c q) k i j ↔
      rel (layer c (size q)) k i j ∨
      (size c + 2 ≤ i ∧ size c + 2 ≤ j ∧ rel q k (i - (size c + 2)) (j - (size c + 2))) := by
  rw [jumpLayerPos, rel_encodeMatrix _ _ _ hp hk hi hj]
  simp only [Bool.or_eq_true, rawRowBit_spec _ _ _ _ (by omega : k ≠ 0), decide_eq_true_eq]

private theorem jumpLayerPos_order {c q k i j : ℕ} (hc : pattern 2 c) (hq : pattern 2 q)
    (hk : k ≤ 2) (hi : i < size c + 2 + size q) (hj : j < size c + 2 + size q)
    (r : rel (jumpLayerPos c q) k i j) : i ≤ j := by
  by_cases h : k = 0
  · simpa only [h, rel, if_true] using r
  · rcases (jumpLayerPos_rel (by omega) hk hi hj).1 r with r | ⟨hi2, hj2, rq⟩
    · exact pattern_rel_le (layer_pattern hc (size q)) k hk
        (by rw [layer_size]; omega) (by rw [layer_size]; omega) r
    · have := pattern_rel_le hq k hk (by omega) (by omega) rq
      omega

theorem jumpLayerPos_pattern {c q : ℕ} (hc : pattern 2 c) (hq : pattern 2 q) :
    pattern 2 (jumpLayerPos c q) := by
  let P := layer_pattern hc (size q)
  refine ⟨by rw [jumpLayerPos_size]; omega, ?_⟩
  intro k hk x hx y hy z hz
  rw [jumpLayerPos_size] at hx hy hz
  have x0 : x < size (layer c (size q)) := by rw [layer_size]; omega
  have y0 : y < size (layer c (size q)) := by rw [layer_size]; omega
  have z0 : z < size (layer c (size q)) := by rw [layer_size]; omega
  have kp : 1 ≤ k + 1 := by omega
  have kq : k + 1 ≤ 2 := by omega
  let law := P.2 k hk x x0 y y0 z z0
  refine ⟨(jumpLayerPos_rel kp kq hx hx).2 (Or.inl law.1), ?_, ?_, ?_⟩
  · intro e
    by_cases hk0 : k = 0
    · simpa only [hk0, rel, if_true] using jumpLayerPos_order hc hq kq hx hy e
    · rcases (jumpLayerPos_rel kp kq hx hy).1 e with p | ⟨hx2, hy2, pq⟩
      · exact (jumpLayerPos_rel (by omega) (by omega) hx hy).2 (Or.inl (law.2.1 p))
      · exact (jumpLayerPos_rel (by omega) (by omega) hx hy).2
          (Or.inr ⟨hx2, hy2, (hq.2 k hk _ (by omega) _ (by omega) 0 hq.1).2.1 pq⟩)
  · intro a b
    rcases (jumpLayerPos_rel kp kq hx hy).1 a with a' | ⟨hx2, hy2, aq⟩ <;>
      rcases (jumpLayerPos_rel kp kq hy hz).1 b with b' | ⟨hy2', hz2, bq⟩
    · exact (jumpLayerPos_rel kp kq hx hz).2 (Or.inl (law.2.2.1 a' b'))
    · rcases (layer_rel kp kq (by omega) (by omega)).1 a' with e | ⟨e, h1 | h2⟩ | ⟨_, _, _, yt, _⟩
      · exact (jumpLayerPos_rel kp kq hx hz).2 (Or.inr ⟨e ▸ hy2', hz2, e ▸ bq⟩)
      · exact (jumpLayerPos_rel kp kq hx hz).2 (Or.inl
          ((layer_rel kp kq (by omega) (by omega)).2 (Or.inr (Or.inl ⟨e, Or.inl h1⟩))))
      · omega
      · omega
    · rcases (layer_rel kp kq (by omega) (by omega)).1 b' with e | ⟨e, _⟩ | ⟨_, ys, _, _, _⟩
      · exact e ▸ a
      · omega
      · omega
    · exact (jumpLayerPos_rel kp kq hx hz).2
        (Or.inr ⟨hx2, hz2, (hq.2 k hk _ (by omega) _ (by omega) _ (by omega)).2.2.1 aq bq⟩)
  · intro a b g
    have xy := jumpLayerPos_order hc hq (by omega) hx hy a
    have yz := jumpLayerPos_order hc hq (by omega) hy hz b
    rcases (jumpLayerPos_rel kp kq hx hz).1 g with g' | ⟨hx2, hz2, gq⟩
    · by_cases hk0 : k = 0
      · subst k
        exact (jumpLayerPos_rel kp kq hx hy).2 (Or.inl (law.2.2.2
          (show rel (layer c (size q)) 0 x y from xy)
          (show rel (layer c (size q)) 0 y z from yz) g'))
      · rcases (jumpLayerPos_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hx hy).1 a with aa | ⟨hx2, hy2, _⟩ <;>
          rcases (jumpLayerPos_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hy hz).1 b with bb | ⟨hy2', hz2, _⟩
        · exact (jumpLayerPos_rel kp kq hx hy).2 (Or.inl (law.2.2.2 aa bb g'))
        · rcases (layer_rel kp kq (by omega) (by omega)).1 g' with eq | ⟨_, h1 | h2⟩ | ⟨_, _, _, zt, _⟩
          · obtain rfl : y = x := by omega
            exact (jumpLayerPos_rel kp kq hx hx).2 (Or.inl law.1)
          · omega
          · omega
          · omega
        · rcases (layer_rel kp kq (by omega) (by omega)).1 g' with eq | ⟨_, h1 | h2⟩ | ⟨_, _, _, zt, _⟩
          · obtain rfl : y = x := by omega
            exact (jumpLayerPos_rel kp kq hx hx).2 (Or.inl law.1)
          · omega
          · omega
          · omega
        · rcases (layer_rel kp kq (by omega) (by omega)).1 g' with eq | ⟨_, h1 | h2⟩ | ⟨_, _, _, zt, _⟩
          · obtain rfl : y = x := by omega
            exact (jumpLayerPos_rel kp kq hx hx).2 (Or.inl law.1)
          · omega
          · omega
          · omega
    · have hy2 : size c + 2 ≤ y := by omega
      by_cases hk0 : k = 0
      · subst k
        exact (jumpLayerPos_rel kp kq hx hy).2 (Or.inr ⟨hx2, hy2,
          (hq.2 0 hk _ (by omega) _ (by omega) _ (by omega)).2.2.2
            (show rel q 0 (x - (size c + 2)) (y - (size c + 2)) by simp [rel]; omega)
            (show rel q 0 (y - (size c + 2)) (z - (size c + 2)) by simp [rel]; omega) gq⟩)
      · have aq : rel q k (x - (size c + 2)) (y - (size c + 2)) := by
          rcases (jumpLayerPos_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hx hy).1 a with aa | ⟨_, _, aq⟩
          · rcases (layer_rel (by omega) (by omega) (by omega) (by omega)).1 aa with eq | ⟨_, _⟩ | ⟨_, _, _, _, _⟩
            · subst eq
              have := (hq.2 (k - 1) (by omega) (x - (size c + 2)) (by omega) 0 hq.1 0 hq.1).1
              rwa [show k - 1 + 1 = k by omega] at this
            · omega
            · omega
          · exact aq
        have bq : rel q k (y - (size c + 2)) (z - (size c + 2)) := by
          rcases (jumpLayerPos_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hy hz).1 b with bb | ⟨_, _, bq⟩
          · rcases (layer_rel (by omega) (by omega) (by omega) (by omega)).1 bb with eq | ⟨_, _⟩ | ⟨_, _, _, _, _⟩
            · subst eq
              have := (hq.2 (k - 1) (by omega) (y - (size c + 2)) (by omega) 0 hq.1 0 hq.1).1
              rwa [show k - 1 + 1 = k by omega] at this
            · omega
            · omega
          · exact bq
        exact (jumpLayerPos_rel kp kq hx hy).2 (Or.inr ⟨hx2, hy2,
          (hq.2 k hk _ (by omega) _ (by omega) _ (by omega)).2.2.2 aq bq gq⟩)

/-- Uniform jump layer when `¬ HasZeroEdge q` and `size q ≥ 2`:
identifies node `0` of `q` with `b = size c + 1` and places nodes `1..size q - 1` after `b`. -/
def jumpLayerZero (c q : ℕ) : ℕ :=
  encodeMatrix 2 (size c + 1 + size q) fun k i j =>
    rawRowBit (layer c (size q - 1)) k i j ||
      decide (size c + 2 ≤ i ∧ size c + 2 ≤ j ∧
        rawRowBit q k (i - (size c + 1)) (j - (size c + 1)) = true)

theorem jumpLayerZero_size (c q : ℕ) : size (jumpLayerZero c q) = size c + 1 + size q :=
  size_encodeMatrix _ _ _

theorem jumpLayerZero_rel {c q k i j : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c + 1 + size q) (hj : j < size c + 1 + size q) :
    rel (jumpLayerZero c q) k i j ↔
      rel (layer c (size q - 1)) k i j ∨
      (size c + 2 ≤ i ∧ size c + 2 ≤ j ∧ rel q k (i - (size c + 1)) (j - (size c + 1))) := by
  rw [jumpLayerZero, rel_encodeMatrix _ _ _ hp hk hi hj]
  simp only [Bool.or_eq_true, rawRowBit_spec _ _ _ _ (by omega : k ≠ 0), decide_eq_true_eq]

private theorem jumpLayerZero_order {c q k i j : ℕ} (hc : pattern 2 c) (hq : pattern 2 q)
    (hk : k ≤ 2) (hi : i < size c + 1 + size q) (hj : j < size c + 1 + size q)
    (r : rel (jumpLayerZero c q) k i j) : i ≤ j := by
  have hq1 : 1 ≤ size q := hq.1
  by_cases h : k = 0
  · simpa only [h, rel, if_true] using r
  · rcases (jumpLayerZero_rel (by omega) hk hi hj).1 r with r | ⟨hi2, hj2, rq⟩
    · exact pattern_rel_le (layer_pattern hc (size q - 1)) k hk
        (by rw [layer_size]; omega) (by rw [layer_size]; omega) r
    · have := pattern_rel_le hq k hk (by omega) (by omega) rq
      omega

theorem jumpLayerZero_pattern {c q : ℕ} (hc : pattern 2 c) (hq : pattern 2 q) :
    pattern 2 (jumpLayerZero c q) := by
  have hq1 : 1 ≤ size q := hq.1
  let P := layer_pattern hc (size q - 1)
  refine ⟨by rw [jumpLayerZero_size]; omega, ?_⟩
  intro k hk x hx y hy z hz
  rw [jumpLayerZero_size] at hx hy hz
  have x0 : x < size (layer c (size q - 1)) := by rw [layer_size]; omega
  have y0 : y < size (layer c (size q - 1)) := by rw [layer_size]; omega
  have z0 : z < size (layer c (size q - 1)) := by rw [layer_size]; omega
  have kp : 1 ≤ k + 1 := by omega
  have kq : k + 1 ≤ 2 := by omega
  let law := P.2 k hk x x0 y y0 z z0
  refine ⟨(jumpLayerZero_rel kp kq hx hx).2 (Or.inl law.1), ?_, ?_, ?_⟩
  · intro e
    by_cases hk0 : k = 0
    · simpa only [hk0, rel, if_true] using jumpLayerZero_order hc hq kq hx hy e
    · rcases (jumpLayerZero_rel kp kq hx hy).1 e with p | ⟨hx2, hy2, pq⟩
      · exact (jumpLayerZero_rel (by omega) (by omega) hx hy).2 (Or.inl (law.2.1 p))
      · exact (jumpLayerZero_rel (by omega) (by omega) hx hy).2
          (Or.inr ⟨hx2, hy2, (hq.2 k hk _ (by omega) _ (by omega) 0 hq.1).2.1 pq⟩)
  · intro a b
    rcases (jumpLayerZero_rel kp kq hx hy).1 a with a' | ⟨hx2, hy2, aq⟩ <;>
      rcases (jumpLayerZero_rel kp kq hy hz).1 b with b' | ⟨hy2', hz2, bq⟩
    · exact (jumpLayerZero_rel kp kq hx hz).2 (Or.inl (law.2.2.1 a' b'))
    · rcases (layer_rel kp kq (by omega) (by omega)).1 a' with e | ⟨e, h1 | h2⟩ | ⟨_, _, _, yt, _⟩
      · exact (jumpLayerZero_rel kp kq hx hz).2 (Or.inr ⟨e ▸ hy2', hz2, e ▸ bq⟩)
      · exact (jumpLayerZero_rel kp kq hx hz).2 (Or.inl
          ((layer_rel kp kq (by omega) (by omega)).2 (Or.inr (Or.inl ⟨e, Or.inl h1⟩))))
      · omega
      · omega
    · rcases (layer_rel kp kq (by omega) (by omega)).1 b' with e | ⟨e, _⟩ | ⟨_, ys, _, _, _⟩
      · exact e ▸ a
      · omega
      · omega
    · exact (jumpLayerZero_rel kp kq hx hz).2
        (Or.inr ⟨hx2, hz2, (hq.2 k hk _ (by omega) _ (by omega) _ (by omega)).2.2.1 aq bq⟩)
  · intro a b g
    have xy := jumpLayerZero_order hc hq (by omega) hx hy a
    have yz := jumpLayerZero_order hc hq (by omega) hy hz b
    rcases (jumpLayerZero_rel kp kq hx hz).1 g with g' | ⟨hx2, hz2, gq⟩
    · by_cases hk0 : k = 0
      · subst k
        exact (jumpLayerZero_rel kp kq hx hy).2 (Or.inl (law.2.2.2
          (show rel (layer c (size q - 1)) 0 x y from xy)
          (show rel (layer c (size q - 1)) 0 y z from yz) g'))
      · rcases (jumpLayerZero_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hx hy).1 a with aa | ⟨hx2, hy2, _⟩ <;>
          rcases (jumpLayerZero_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hy hz).1 b with bb | ⟨hy2', hz2, _⟩
        · exact (jumpLayerZero_rel kp kq hx hy).2 (Or.inl (law.2.2.2 aa bb g'))
        · rcases (layer_rel kp kq (by omega) (by omega)).1 g' with eq | ⟨_, h1 | h2⟩ | ⟨_, _, _, zt, _⟩
          · obtain rfl : y = x := by omega
            exact (jumpLayerZero_rel kp kq hx hx).2 (Or.inl law.1)
          · omega
          · omega
          · omega
        · rcases (layer_rel kp kq (by omega) (by omega)).1 g' with eq | ⟨_, h1 | h2⟩ | ⟨_, _, _, zt, _⟩
          · obtain rfl : y = x := by omega
            exact (jumpLayerZero_rel kp kq hx hx).2 (Or.inl law.1)
          · omega
          · omega
          · omega
        · rcases (layer_rel kp kq (by omega) (by omega)).1 g' with eq | ⟨_, h1 | h2⟩ | ⟨_, _, _, zt, _⟩
          · obtain rfl : y = x := by omega
            exact (jumpLayerZero_rel kp kq hx hx).2 (Or.inl law.1)
          · omega
          · omega
          · omega
    · have hy2 : size c + 2 ≤ y := by omega
      by_cases hk0 : k = 0
      · subst k
        exact (jumpLayerZero_rel kp kq hx hy).2 (Or.inr ⟨hx2, hy2,
          (hq.2 0 hk _ (by omega) _ (by omega) _ (by omega)).2.2.2
            (show rel q 0 (x - (size c + 1)) (y - (size c + 1)) by simp [rel]; omega)
            (show rel q 0 (y - (size c + 1)) (z - (size c + 1)) by simp [rel]; omega) gq⟩)
      · have aq : rel q k (x - (size c + 1)) (y - (size c + 1)) := by
          rcases (jumpLayerZero_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hx hy).1 a with aa | ⟨_, _, aq⟩
          · rcases (layer_rel (by omega) (by omega) (by omega) (by omega)).1 aa with eq | ⟨_, _⟩ | ⟨_, _, _, _, _⟩
            · subst eq
              have := (hq.2 (k - 1) (by omega) (x - (size c + 1)) (by omega) 0 hq.1 0 hq.1).1
              rwa [show k - 1 + 1 = k by omega] at this
            · omega
            · omega
          · exact aq
        have bq : rel q k (y - (size c + 1)) (z - (size c + 1)) := by
          rcases (jumpLayerZero_rel (by omega : 1 ≤ k) (by omega : k ≤ 2) hy hz).1 b with bb | ⟨_, _, bq⟩
          · rcases (layer_rel (by omega) (by omega) (by omega) (by omega)).1 bb with eq | ⟨_, _⟩ | ⟨_, _, _, _, _⟩
            · subst eq
              have := (hq.2 (k - 1) (by omega) (y - (size c + 1)) (by omega) 0 hq.1 0 hq.1).1
              rwa [show k - 1 + 1 = k by omega] at this
            · omega
            · omega
          · exact bq
        exact (jumpLayerZero_rel kp kq hx hy).2 (Or.inr ⟨hx2, hy2,
          (hq.2 k hk _ (by omega) _ (by omega) _ (by omega)).2.2.2 aq bq gq⟩)

/-- **The uniform computable jump operation**: takes an exact atom `c` for `ε_β` and
any order-two code `q` for `γ`, and produces an exact atom for `ε_(β + ω^γ)`. -/
def jumpOp (c q : ℕ) : ℕ :=
  if size q ≤ 1 then succCode c
  else if hasZeroEdgeBool q then jumpLayerPos c q
  else jumpLayerZero c q

theorem jumpOp_pattern {c q : ℕ} (hc : pattern 2 c) (hq : pattern 2 q) :
    pattern 2 (jumpOp c q) := by
  unfold jumpOp
  split_ifs
  · exact layer_pattern (append_pattern hc) 0
  · exact jumpLayerPos_pattern hc hq
  · exact jumpLayerZero_pattern hc hq

theorem jumpOp_hasZeroEdge {c q : ℕ} (_hc : pattern 2 c) (hq : pattern 2 q) :
    HasZeroEdge (jumpOp c q) := by
  have hq1 : 1 ≤ size q := hq.1
  unfold jumpOp
  split_ifs with h1 h2
  · exact ⟨size (appendCode c) + 1, by omega, by rw [succCode, layer_size]; omega,
      (layer_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  · exact ⟨size c + 1, by omega, by rw [jumpLayerPos_size]; omega,
      (jumpLayerPos_rel (by decide) (by decide) (by omega) (by omega)).2
        (Or.inl ((layer_rel (by decide) (by decide) (by omega) (by omega)).2
          (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩
  · exact ⟨size c + 1, by omega, by rw [jumpLayerZero_size]; omega,
      (jumpLayerZero_rel (by decide) (by decide) (by omega) (by omega)).2
        (Or.inl ((layer_rel (by decide) (by decide) (by omega) (by omega)).2
          (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩

theorem jumpOp_side_epsilon {c q : ℕ} (hc : pattern 2 c) (hq : pattern 2 q) :
    (ω : O) ^ (valueIndex (asValue (jumpOp c q) (jumpOp_pattern hc hq))) =
      valueIndex (asValue (jumpOp c q) (jumpOp_pattern hc hq)) := by
  have hq1 : 1 ≤ size q := hq.1
  by_cases h1 : size q ≤ 1
  · have eq : jumpOp c q = succCode c := by simp [jumpOp, h1]
    have p' : pattern 2 (succCode c) := layer_pattern (append_pattern hc) 0
    have ev : asValue (jumpOp c q) (jumpOp_pattern hc hq) = asValue (succCode c) p' :=
      Subtype.ext (congrArg (canonicalValue 2) eq)
    rw [ev]
    apply side_edge_epsilon (k := size (appendCode c) + 1) p'
    · rw [succCode, layer_size]; omega
    · omega
    · exact layer_pair (appendCode c) 0
    · rw [succCode, layer_size, show size (appendCode c) + 0 + 2 - 1 = size (appendCode c) + 0 + 1 by omega]
      exact layer_span (appendCode c) 0
  · by_cases h2 : hasZeroEdgeBool q = true
    · have eq : jumpOp c q = jumpLayerPos c q := by simp [jumpOp, h1, h2]
      have p' : pattern 2 (jumpLayerPos c q) := jumpLayerPos_pattern hc hq
      have ev : asValue (jumpOp c q) (jumpOp_pattern hc hq) = asValue (jumpLayerPos c q) p' :=
        Subtype.ext (congrArg (canonicalValue 2) eq)
      rw [ev]
      apply side_edge_epsilon (k := size c + 1) p'
      · rw [jumpLayerPos_size]; omega
      · omega
      · exact (jumpLayerPos_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inl (layer_pair c (size q)))
      · rw [jumpLayerPos_size, show size c + 2 + size q - 1 = size c + size q + 1 by omega]
        exact (jumpLayerPos_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inl (layer_span c (size q)))
    · have eq : jumpOp c q = jumpLayerZero c q := by simp [jumpOp, h1, h2]
      have p' : pattern 2 (jumpLayerZero c q) := jumpLayerZero_pattern hc hq
      have ev : asValue (jumpOp c q) (jumpOp_pattern hc hq) = asValue (jumpLayerZero c q) p' :=
        Subtype.ext (congrArg (canonicalValue 2) eq)
      rw [ev]
      apply side_edge_epsilon (k := size c + 1) p'
      · rw [jumpLayerZero_size]; omega
      · omega
      · exact (jumpLayerZero_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inl (layer_pair c (size q - 1)))
      · rw [jumpLayerZero_size, show size c + 1 + size q - 1 = size c + (size q - 1) + 1 by omega]
        exact (jumpLayerZero_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inl (layer_span c (size q - 1)))

/-- Helper: if `size q ≤ 1` and `pattern 2 q`, then `canonicalValue 2 q = 0` and `valueIndex = 0`. -/
theorem size_le_one_value_zero {q : ℕ} (hq : pattern 2 q) (h1 : size q ≤ 1) :
    canonicalValue 2 q = 0 := by
  have hq1 : size q = 1 := le_antisymm h1 hq.1
  let f : Fin (size q) → O := fun _ => 0
  have hf : covers rows 2 q f := by
    refine ⟨fun i j hij => by omega, ?_⟩
    intro k hk i j _
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · exact le_rfl
    · exact rows_refl hR kp hk 0
  have hG : IsGreatest (Set.range f) 0 := ⟨⟨⟨0, by omega⟩, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
  have val := codeValue_valueIs hR hq
  rw [codeValue_eq_canonical hR hq] at val
  exact le_antisymm (val.2 ⟨f, hf, hG⟩) zero_le

theorem size_le_one_index_zero {q : ℕ} (hq : pattern 2 q) (h1 : size q ≤ 1) :
    valueIndex (asValue q hq) = 0 := by
  have hv : canonicalValue 2 q = 0 := size_le_one_value_zero hq h1
  have heq : asValue q hq = ⟨lhVal 0, lhVal_mem zero_lt_canonicalAnswer_two⟩ :=
    Subtype.ext (hv.trans lhVal_zero.symm)
  rw [heq, valueIndex_lhVal zero_lt_canonicalAnswer_two]

/-- Assemble a cover of `jumpLayerPos c q` from an inner cover `g` of `c` in `(a, b)`
and a tail cover `w` of `q` in `(b, e]` with `rows 2 a b` and `rows 1 a e`. -/
private theorem jumpLayerPos_cover {c q : ℕ} (hq : pattern 2 q)
    {a b e : O} {g : Fin (size c) → O} {w : Fin (size q) → O}
    (hg : covers rows 2 c g) (hga : ∀ i, a < g i) (hgb : ∀ i, g i < b)
    (hw : covers rows 2 q w) (hwb : ∀ i, b < w i) (hwe : ∀ i, w i ≤ e)
    (hab : a < b) (r2 : rows 2 a b) (r1 : rows 1 a e) :
    ∃ f : Fin (size (jumpLayerPos c q)) → O,
      covers rows 2 (jumpLayerPos c q) f ∧ ∀ i, f i ≤ e := by
  have hq1 : 1 ≤ size q := hq.1
  let f : Fin (size (jumpLayerPos c q)) → O := fun i =>
    if h0 : i.val = 0 then a
    else if h1 : i.val ≤ size c then g ⟨i.val - 1, by omega⟩
    else if h2 : i.val = size c + 1 then b
    else w ⟨i.val - (size c + 2), by have := i.isLt; have := jumpLayerPos_size c q; omega⟩
  have hbe : b < e := (hwb ⟨0, hq1⟩).trans_le (hwe ⟨0, hq1⟩)
  have hf_le : ∀ i, f i ≤ e := fun i => by
    simp only [f]
    split_ifs
    · exact (hab.trans hbe).le
    · exact ((hgb _).trans hbe).le
    · exact hbe.le
    · exact hwe _
  have mono : StrictMono f := by
    intro i j hij
    have hi : i.val < size c + 2 + size q := by simpa only [jumpLayerPos_size] using i.isLt
    have hj : j.val < size c + 2 + size q := by simpa only [jumpLayerPos_size] using j.isLt
    have hlt : i.val < j.val := hij
    simp only [f]
    split_ifs <;> first
      | omega
      | exact hga _
      | exact hab
      | exact hab.trans (hwb _)
      | exact hg.1 (show i.val - 1 < j.val - 1 by omega)
      | exact hgb _
      | exact (hgb _).trans (hwb _)
      | exact hwb _
      | exact hw.1 (show i.val - (size c + 2) < j.val - (size c + 2) by omega)
  refine ⟨f, ⟨mono, ?_⟩, hf_le⟩
  intro k hk i j h
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · exact mono.monotone (show i ≤ j from h)
  have hi : i.val < size c + 2 + size q := by simpa only [jumpLayerPos_size] using i.isLt
  have hj : j.val < size c + 2 + size q := by simpa only [jumpLayerPos_size] using j.isLt
  rcases (jumpLayerPos_rel kp hk hi hj).1 h with hlay | ⟨hi2, hj2, hqrel⟩
  · rcases (layer_rel kp hk (by omega) (by omega)).1 hlay with
      eq | ⟨i0, k1 | je⟩ | ⟨ip, is, jp, js, G⟩
    · obtain rfl : i = j := Fin.ext eq
      exact rows_refl hR kp hk _
    · subst k
      have eql : f i = a := by simp only [f, dif_pos i0]
      rw [eql]
      exact (laws hR).between r1 (eql ▸ mono.monotone (show i ≤ j from by change i.val ≤ j.val; omega)) (hf_le j)
    · have eqi : f i = a := by simp only [f, dif_pos i0]
      have eqj : f j = b := by
        simp only [f, dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : ¬ j.val ≤ size c),
          dif_pos je]
      rw [eqi, eqj]
      exact presented_row_down hR hk le_rfl hk r2
    · simp only [f, dif_neg (by omega : i.val ≠ 0), dif_neg (by omega : j.val ≠ 0),
        dif_pos is, dif_pos js]
      exact hg.2 k hk _ _ G
  · simp only [f, dif_neg (by omega : i.val ≠ 0), dif_neg (by omega : ¬ i.val ≤ size c),
      dif_neg (by omega : i.val ≠ size c + 1),
      dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : ¬ j.val ≤ size c),
      dif_neg (by omega : j.val ≠ size c + 1)]
    exact hw.2 k hk _ _ hqrel

/-- Assemble a cover of `jumpLayerZero c q` (when `¬ HasZeroEdge q`, `size q ≥ 2`) from
an inner cover `g` of `c` in `(a, b)` and a tail cover `w` of `q` with `w 0 = b` and `w i ≤ e`. -/
private theorem jumpLayerZero_cover {c q : ℕ} (_hq : pattern 2 q) (hq2 : 2 ≤ size q)
    {a b e : O} {g : Fin (size c) → O} {w : Fin (size q) → O}
    (hg : covers rows 2 c g) (hga : ∀ i, a < g i) (hgb : ∀ i, g i < b)
    (hw : covers rows 2 q w) (hw0 : w ⟨0, by omega⟩ = b) (hwe : ∀ i, w i ≤ e)
    (hab : a < b) (r2 : rows 2 a b) (r1 : rows 1 a e) :
    ∃ f : Fin (size (jumpLayerZero c q)) → O,
      covers rows 2 (jumpLayerZero c q) f ∧ ∀ i, f i ≤ e := by
  let f : Fin (size (jumpLayerZero c q)) → O := fun i =>
    if h0 : i.val = 0 then a
    else if h1 : i.val ≤ size c then g ⟨i.val - 1, by omega⟩
    else w ⟨i.val - (size c + 1), by have := i.isLt; have := jumpLayerZero_size c q; omega⟩
  have hbe : b ≤ e := hw0 ▸ hwe ⟨0, by omega⟩
  have hf_le : ∀ i, f i ≤ e := fun i => by
    simp only [f]
    split_ifs
    · exact (hab.trans_le hbe).le
    · exact ((hgb _).trans_le hbe).le
    · exact hwe _
  have mono : StrictMono f := by
    intro i j hij
    have hi : i.val < size c + 1 + size q := by simpa only [jumpLayerZero_size] using i.isLt
    have hj : j.val < size c + 1 + size q := by simpa only [jumpLayerZero_size] using j.isLt
    have hlt : i.val < j.val := hij
    simp only [f]
    split_ifs <;> try omega
    · exact hga _
    · exact hab.trans_le (hw0 ▸ hw.1.monotone (Nat.zero_le _))
    · exact hg.1 (show i.val - 1 < j.val - 1 by omega)
    · exact (hgb _).trans_le (hw0 ▸ hw.1.monotone (Nat.zero_le _))
    · exact hw.1 (show i.val - (size c + 1) < j.val - (size c + 1) by omega)
  refine ⟨f, ⟨mono, ?_⟩, hf_le⟩
  intro k hk i j h
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · exact mono.monotone (show i ≤ j from h)
  have hi : i.val < size c + 1 + size q := by simpa only [jumpLayerZero_size] using i.isLt
  have hj : j.val < size c + 1 + size q := by simpa only [jumpLayerZero_size] using j.isLt
  rcases (jumpLayerZero_rel kp hk hi hj).1 h with hlay | ⟨hi2, hj2, hqrel⟩
  · rcases (layer_rel kp hk (by omega) (by omega)).1 hlay with
      eq | ⟨i0, k1 | je⟩ | ⟨ip, is, jp, js, G⟩
    · obtain rfl : i = j := Fin.ext eq
      exact rows_refl hR kp hk _
    · subst k
      have eql : f i = a := by simp only [f, dif_pos i0]
      rw [eql]
      exact (laws hR).between r1 (eql ▸ mono.monotone (show i ≤ j from by change i.val ≤ j.val; omega)) (hf_le j)
    · have eqi : f i = a := by simp only [f, dif_pos i0]
      have eqj : f j = b := by
        simp only [f, dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : ¬ j.val ≤ size c)]
        have hidx : (⟨j.val - (size c + 1), by have := j.isLt; have := jumpLayerZero_size c q; omega⟩ : Fin (size q)) =
            ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hw0]
      rw [eqi, eqj]
      exact presented_row_down hR hk le_rfl hk r2
    · simp only [f, dif_neg (by omega : i.val ≠ 0), dif_neg (by omega : j.val ≠ 0),
        dif_pos is, dif_pos js]
      exact hg.2 k hk _ _ G
  · simp only [f, dif_neg (by omega : i.val ≠ 0), dif_neg (by omega : ¬ i.val ≤ size c),
      dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : ¬ j.val ≤ size c)]
    exact hw.2 k hk _ _ hqrel

/-- When `¬ HasZeroEdge q`, any cover `u` of `q` can be replaced by a cover `u'` with
`u' 0 = 0` and `u' i = u i` for `i > 0` (preserving the upper bound on all nodes). -/
private theorem cover_zero_base_of_noZeroEdge {q : ℕ} (hq : pattern 2 q) (hno : ¬ HasZeroEdge q)
    {u : Fin (size q) → O} (hu : covers rows 2 q u) :
    let u' : Fin (size q) → O := fun i => if i.val = 0 then 0 else u i
    covers rows 2 q u' ∧ u' ⟨0, hq.1⟩ = 0 ∧ ∀ i, u' i ≤ u i := by
  intro u'
  have hle : ∀ i, u' i ≤ u i := fun i => by
    simp only [u']; split_ifs
    · exact zero_le
    · exact le_rfl
  refine ⟨⟨?_, ?_⟩, by simp [u'], hle⟩
  · intro i j hij
    have hlt : i.val < j.val := hij
    simp only [u']
    split_ifs with hi hj
    · omega
    · exact (zero_le (a := u i)).trans_lt (hu.1 hij)
    · omega
    · exact hu.1 hij
  · intro k hk i j hr
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · simp only [u']
      split_ifs with hi hj
      · exact le_rfl
      · exact zero_le
      · have : i.val ≤ j.val := hr; omega
      · exact hu.1.monotone (show i ≤ j from hr)
    · by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · have : i = j := Fin.ext (hi.trans hj.symm)
          subst this; exact rows_refl hR kp hk _
        · exfalso
          have h1 : rel q 1 0 j.val := by
            have hk12 : k = 1 ∨ k = 2 := by omega
            rcases hk12 with rfl | rfl
            · exact hi ▸ hr
            · exact (hq.2 1 (by decide) 0 hq.1 j.val j.isLt 0 hq.1).2.1 (hi ▸ hr)
          exact hno ⟨j.val, by omega, j.isLt, h1⟩
      · have hj : j.val ≠ 0 := by
          have := pattern_rel_le hq k hk i.isLt j.isLt hr; omega
        simp only [u', if_neg hi, if_neg hj]
        exact hu.2 k hk i j hr

/-- **Uniform upper bound for `jumpOp c q`**: under `ExactAtom c β`, `Data`/`AvoidSupply`/`noFork`
at `E = ε_(β + ω^γ)`, and `rows 1 (X E) (Y E + lhVal γ)`, the canonical value of `jumpOp c q`
is at most `Y E + lhVal γ`. -/
theorem jumpOp_top_upper {c q : ℕ} {β : O} (S : ExactAtom c β) (hq : pattern 2 q)
    (D : Data rows (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))))
    (A : AvoidSupply rows (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))))
    (noFork : ∀ z, X (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))) < z →
      rows 2 (X (ε_ (β + (ω : O) ^ valueIndex (asValue q hq)))) z →
      z = Y (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))))
    (hTail : rows 1 (X (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))))
      (Y (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))) + lhVal (valueIndex (asValue q hq)))) :
    canonicalValue 2 (jumpOp c q) ≤
      Y (ε_ (β + (ω : O) ^ valueIndex (asValue q hq))) + lhVal (valueIndex (asValue q hq)) := by
  set γ := valueIndex (asValue q hq)
  set E := ε_ (β + (ω : O) ^ γ)
  have hqval : canonicalValue 2 q = lhVal γ := (lhVal_valueIndex (asValue q hq)).symm
  have hab : X E < Y E := lt_add_pos_N (X E) D.pos
  have r2 : rows 2 (X E) (Y E) := pair_of_cover_supply hR D A
  have h1le : (1 : O) ≤ (ω : O) ^ γ := by
    simpa only [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le (a := γ))
  have ht : canonicalValue 2 c < E :=
    S.cap.trans_le ((veblen_right_strictMono 1).monotone ((add_le_add_iff_left β).2 h1le))
  -- Inner cover `g` of `c` in `(X E, Y E)`
  obtain ⟨⟨f0, hf0, hpos0, hTop0⟩, _⟩ := positiveTop_of_zeroEdge S.good S.positive
  have cap0 : ∀ i, f0 i ≤ canonicalValue 2 c := fun i => hTop0.2 ⟨i, rfl⟩
  have inner0 := D.cover_in_finite hR hf0 hpos0 (by decide : 1 ≤ 1) cap0
  simp only [Nat.cast_one, mul_one] at inner0
  obtain ⟨g, hg, hgb⟩ := aboveCover_shift hR
    (by simpa only [Nat.cast_one, mul_one] using D.iso A hR (by decide : 1 ≤ 1)) ht inner0
  have hga : ∀ i, X E < g i := fun i => (hgb i).1
  have hgY : ∀ i, g i < Y E := fun i => (hgb i).2.trans_lt ((add_lt_add_iff_left (X E)).2 ht)
  -- Tail shift isomorphism on `[0, lhVal γ]`
  have hShift := tail_shift_iso D A noFork hTail
  -- Split on the 3 branches of `jumpOp c q`
  by_cases h1 : size q ≤ 1
  · have hγ0 : γ = 0 := size_le_one_index_zero hq h1
    have eqJ : jumpOp c q = succCode c := by simp [jumpOp, h1]
    rw [eqJ]
    have htop := layer_top_of_seed S.toSeed (zero_lt_one.trans_le le_add_self)
    simpa only [succCode, E, hγ0, opow_zero, Y, mul_add_one] using htop.trans le_self_add
  · by_cases h2 : hasZeroEdgeBool q = true
    · have eqJ : jumpOp c q = jumpLayerPos c q := by simp [jumpOp, h1, h2]
      rw [eqJ]
      have hpos : HasZeroEdge q := hasZeroEdgeBool_iff.1 h2
      obtain ⟨⟨u, hu, hupos, huTop⟩, _⟩ := positiveTop_of_zeroEdge hq hpos
      have hule : ∀ i, u i ≤ lhVal γ := fun i => (huTop.2 ⟨i, rfl⟩).trans_eq hqval
      let w : Fin (size q) → O := fun i => Y E + u i
      have hw : covers rows 2 q w := by
        refine ⟨fun i j hij => (add_lt_add_iff_left (Y E)).2 (hu.1 hij), ?_⟩
        intro k hk i j hr
        rcases Nat.eq_zero_or_pos k with rfl | kp
        · exact (add_le_add_iff_left (Y E)).2 (hu.1.monotone (show i ≤ j from hr))
        · exact (hShift (u j) (hule j) (u i) (hu.1.monotone (pattern_rel_le hq k hk i.isLt j.isLt hr))
            k kp hk).2 (hu.2 k hk i j hr)
      obtain ⟨F, hF, hFle⟩ := jumpLayerPos_cover hq hg hga hgY hw
        (fun i => lt_add_pos_N (Y E) (hupos i)) (fun i => (add_le_add_iff_left (Y E)).2 (hule i))
        hab r2 hTail
      have hLast : IsGreatest (Set.range F)
          (F ⟨size (jumpLayerPos c q) - 1, by rw [jumpLayerPos_size]; omega⟩) := by
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hF.1.monotone (show i.val ≤ size (jumpLayerPos c q) - 1 by have := i.isLt; omega)
      have val := codeValue_valueIs hR (jumpLayerPos_pattern S.good hq)
      rw [codeValue_eq_canonical hR (jumpLayerPos_pattern S.good hq)] at val
      exact (val.2 ⟨F, hF, hLast⟩).trans (hFle _)
    · have eqJ : jumpOp c q = jumpLayerZero c q := by simp [jumpOp, h1, h2]
      rw [eqJ]
      have hno : ¬ HasZeroEdge q := fun h => h2 (hasZeroEdgeBool_iff.2 h)
      have hvalq := codeValue_valueIs hR hq
      rw [codeValue_eq_canonical hR hq] at hvalq
      obtain ⟨⟨u, hu, huTop⟩, _⟩ := hvalq
      obtain ⟨hu', hu'0, hu'le⟩ := cover_zero_base_of_noZeroEdge hq hno hu
      let u' : Fin (size q) → O := fun i => if i.val = 0 then 0 else u i
      have hule : ∀ i, u' i ≤ lhVal γ := fun i => (hu'le i).trans ((huTop.2 ⟨i, rfl⟩).trans_eq hqval)
      let w : Fin (size q) → O := fun i => Y E + u' i
      have hw : covers rows 2 q w := by
        refine ⟨fun i j hij => (add_lt_add_iff_left (Y E)).2 (hu'.1 hij), ?_⟩
        intro k hk i j hr
        rcases Nat.eq_zero_or_pos k with rfl | kp
        · exact (add_le_add_iff_left (Y E)).2 (hu'.1.monotone (show i ≤ j from hr))
        · exact (hShift (u' j) (hule j) (u' i) (hu'.1.monotone (pattern_rel_le hq k hk i.isLt j.isLt hr))
            k kp hk).2 (hu'.2 k hk i j hr)
      have hw0 : w ⟨0, hq.1⟩ = Y E := by simp [w, u']
      obtain ⟨F, hF, hFle⟩ := jumpLayerZero_cover hq (by omega) hg hga hgY hw hw0
        (fun i => (add_le_add_iff_left (Y E)).2 (hule i)) hab r2 hTail
      have hLast : IsGreatest (Set.range F)
          (F ⟨size (jumpLayerZero c q) - 1, by rw [jumpLayerZero_size]; omega⟩) := by
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hF.1.monotone (show i.val ≤ size (jumpLayerZero c q) - 1 by have := i.isLt; omega)
      have val := codeValue_valueIs hR (jumpLayerZero_pattern S.good hq)
      rw [codeValue_eq_canonical hR (jumpLayerZero_pattern S.good hq)] at val
      exact (val.2 ⟨F, hF, hLast⟩).trans (hFle _)

/-- **Lower-bound exclusion for `jumpOp c q`**: `jumpOp c q` cannot land on any `E' = ε_θ'`
whose tail length `lhVal δ'` has `δ' < γ = valueIndex q` and `lhVal δ' < Y E'`. -/
theorem jumpOp_ne_smaller_tail {c q : ℕ} {β : O} (S : ExactAtom c β) (hq : pattern 2 q)
    {E' δ' : O} (D' : Data rows E') (A' : AvoidSupply rows E')
    (noFork' : ∀ z, X E' < z → rows 2 (X E') z → z = Y E')
    (hδ'γ : δ' < valueIndex (asValue q hq))
    (hδ'Y : lhVal δ' < Y E')
    (hTail' : rows 1 (X E') (Y E' + lhVal δ'))
    (hEq' : lhVal E' = Y E' + lhVal δ')
    (hE' : valueIndex (asValue (jumpOp c q) (jumpOp_pattern S.good hq)) = E') :
    False := by
  set γ := valueIndex (asValue q hq)
  have hqval : canonicalValue 2 q = lhVal γ := (lhVal_valueIndex (asValue q hq)).symm
  have hγpos : 0 < γ := (zero_le (a := δ')).trans_lt hδ'γ
  have hnot1 : ¬ size q ≤ 1 := fun h1 => hγpos.ne' (size_le_one_index_zero hq h1)
  have hq2 : 2 ≤ size q := by omega
  have hJval : canonicalValue 2 (jumpOp c q) = Y E' + lhVal δ' := by
    have h1 := lhVal_valueIndex (asValue (jumpOp c q) (jumpOp_pattern S.good hq))
    rw [hE', hEq'] at h1
    exact h1.symm
  have hShift' := tail_shift_iso D' A' noFork' hTail'
  -- Helper: extract contradiction from a least cover `f` of `jumpLayerPos` or `jumpLayerZero`
  -- with top `e = Y E' + lhVal δ'`, `a = f 0`, `b = f (size c + 1)`, `rows 2 a b`, `rows 1 a e`,
  -- and tail-unshifting when `a = X E'` (hence `b = Y E'`).
  have hXE_lt_YE : X E' < Y E' := lt_add_pos_N (X E') D'.pos
  have hContra_a : ∀ {p : ℕ} (hp : pattern 2 p) (hvalp : canonicalValue 2 p = Y E' + lhVal δ')
      (f : Fin (size p) → O) (hf : covers rows 2 p f)
      (hTop : IsGreatest (Set.range f) (Y E' + lhVal δ'))
      (h0lt : 0 < size p) (hblt : size c + 1 < size p)
      (hlast_gt : size c + 1 < size p - 1)
      (hr2 : rows 2 (f ⟨0, h0lt⟩) (f ⟨size c + 1, hblt⟩))
      (hr1 : rows 1 (f ⟨0, h0lt⟩) (f ⟨size p - 1, by omega⟩))
      (hCaseX : f ⟨0, h0lt⟩ = X E' → f ⟨size c + 1, hblt⟩ = Y E' → False),
      False := by
    intro p hp hvalp f hf hTop h0lt hblt hlast_gt hr2 hr1 hCaseX
    let a := f ⟨0, h0lt⟩
    let b := f ⟨size c + 1, hblt⟩
    let e := f ⟨size p - 1, by omega⟩
    have he_eq : e = Y E' + lhVal δ' := by
      apply le_antisymm (hTop.2 ⟨_, rfl⟩)
      obtain ⟨⟨i, hi⟩, hfe⟩ := hTop.1
      exact hfe ▸ hf.1.monotone (show i ≤ size p - 1 by omega)
    have hab : a < b := hf.1 (show (0 : ℕ) < size c + 1 by omega)
    have hbe : b < e := hf.1 hlast_gt
    have hr1' : rows 1 a (Y E' + lhVal δ') := he_eq ▸ hr1
    rcases lt_trichotomy a (X E') with haX | haX | haX
    · -- Case 2: `a < X E'`
      have h1aX : rows 1 a (X E') :=
        RnUpperWitness.rows1_between' hR haX.le (hXE_lt_YE.le.trans le_self_add) hr1'
      obtain ⟨k, hk, hak⟩ := D'.reacher_eq hR haX le_rfl (D'.hYmul_omega a haX) haX h1aX
      exact D'.root_noRow2 hR hk (hak ▸ hab)
        (fun z hz hzb => RnUpperWitness.rows1_between' hR hz hzb.le (rows2_rows1 hR (hak ▸ hr2)))
        (hak ▸ hr2)
    · -- Case 1: `a = X E'`
      have hbY : b = Y E' := noFork' b (haX ▸ hab) (haX ▸ hr2)
      exact hCaseX haX hbY
    · rcases lt_trichotomy a (Y E') with haY | haY | haY
      · -- Case 3: `X E' < a < Y E'`
        have hd : a = X E' + (a - X E') := (Ordinal.add_sub_cancel_of_le haX.le).symm
        have hd0 : 0 < a - X E' := pos_iff_ne_zero.2 fun h0 => haX.ne' (by simpa [h0] using hd)
        have hdE : a - X E' < E' := by
          have : X E' + (a - X E') < X E' + E' := hd ▸ haY
          exact (add_lt_add_iff_left (X E')).1 this
        have h1aY : rows 1 (X E' + (a - X E')) (X E' + E') :=
          hd ▸ RnUpperWitness.rows1_between' hR haY.le le_self_add hr1'
        exact Data.interior_not_to_end hR D' A' hd0 hdE h1aY
      · -- Case 4: `a = Y E'`
        have h1succ : rows 1 (Y E') (Y E' + 1) :=
          RnUpperWitness.rows1_between' hR le_self_add
            (Order.add_one_le_of_lt ((haY ▸ hab).trans (hbe.trans_eq he_eq)))
            (haY ▸ hr1')
        exact tail_noTargetSucc D' A' h1succ
      · -- Case 5: `Y E' < a`
        let v : Fin (size p) → O := fun i => f i - Y E'
        have hfi : ∀ i, Y E' + v i = f i := fun i =>
          Ordinal.add_sub_cancel_of_le (haY.le.trans (hf.1.monotone (Nat.zero_le _)))
        have hvle : ∀ i, v i ≤ lhVal δ' := fun i =>
          (add_le_add_iff_left (Y E')).1 ((hfi i).symm ▸ (hTop.2 ⟨i, rfl⟩))
        have hv : covers rows 2 p v := by
          refine ⟨fun i j hij => (add_lt_add_iff_left (Y E')).1 (by rw [hfi, hfi]; exact hf.1 hij), ?_⟩
          intro k hk i j hr
          rcases Nat.eq_zero_or_pos k with rfl | kp
          · exact (add_le_add_iff_left (Y E')).1 (by rw [hfi, hfi]; exact hf.1.monotone (show i ≤ j from hr))
          · exact (hShift' (v j) (hvle j) (v i)
              ((add_le_add_iff_left (Y E')).1 (by rw [hfi, hfi]; exact hf.1.monotone (pattern_rel_le hp k hk i.isLt j.isLt hr)))
              k kp hk).1 (by rw [hfi, hfi]; exact hf.2 k hk i j hr)
        have hvLast : IsGreatest (Set.range v) (v ⟨size p - 1, by omega⟩) := by
          refine ⟨⟨_, rfl⟩, ?_⟩
          rintro _ ⟨i, rfl⟩
          exact hv.1.monotone (show i.val ≤ size p - 1 by have := i.isLt; omega)
        have valp := codeValue_valueIs hR hp
        rw [codeValue_eq_canonical hR hp, hvalp] at valp
        have hle := (valp.2 ⟨v, hv, hvLast⟩).trans (hvle _)
        exact (hδ'Y.trans_le le_self_add).not_ge hle
  -- Now apply `hContra_a` to `jumpLayerPos` or `jumpLayerZero`
  by_cases h2 : hasZeroEdgeBool q = true
  · have eqJ : jumpOp c q = jumpLayerPos c q := by simp [jumpOp, hnot1, h2]
    have hp := jumpLayerPos_pattern S.good hq
    have hvalp : canonicalValue 2 (jumpLayerPos c q) = Y E' + lhVal δ' := eqJ ▸ hJval
    have hspec := codeValue_valueIs hR hp
    rw [codeValue_eq_canonical hR hp, hvalp] at hspec
    obtain ⟨⟨f, hf, hTop⟩, _⟩ := hspec
    have hsz : size (jumpLayerPos c q) = size c + 2 + size q := jumpLayerPos_size c q
    have hr2_rel : rel (jumpLayerPos c q) 2 0 (size c + 1) :=
      (jumpLayerPos_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inl (layer_pair c (size q)))
    have hr1_rel : rel (jumpLayerPos c q) 1 0 (size (jumpLayerPos c q) - 1) := by
      have h1 : size (jumpLayerPos c q) - 1 = size c + size q + 1 := by omega
      rw [h1]
      exact (jumpLayerPos_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inl (layer_span c (size q)))
    exact hContra_a hp hvalp f hf hTop (by omega) (by omega) (by omega)
      (hf.2 2 le_rfl ⟨0, by omega⟩ ⟨size c + 1, by omega⟩ hr2_rel)
      (hf.2 1 (by decide) ⟨0, by omega⟩ ⟨size (jumpLayerPos c q) - 1, by omega⟩ hr1_rel) fun _ hbY => by
      let v : Fin (size q) → O := fun i => f ⟨size c + 2 + i.val, by omega⟩ - Y E'
      have hfi : ∀ i : Fin (size q), Y E' + v i = f ⟨size c + 2 + i.val, by omega⟩ := fun i =>
        Ordinal.add_sub_cancel_of_le (hbY ▸ (hf.1 (show size c + 1 < size c + 2 + i.val by omega)).le)
      have hvle : ∀ i, v i ≤ lhVal δ' := fun i =>
        (add_le_add_iff_left (Y E')).1 ((hfi i).symm ▸ (hTop.2 ⟨_, rfl⟩))
      have hv : covers rows 2 q v := by
        refine ⟨fun i j hij => (add_lt_add_iff_left (Y E')).1 (by
          rw [hfi, hfi]; exact hf.1 (show size c + 2 + i.val < size c + 2 + j.val by omega)), ?_⟩
        intro k hk i j hr
        rcases Nat.eq_zero_or_pos k with rfl | kp
        · exact (add_le_add_iff_left (Y E')).1 (by
            rw [hfi, hfi]; exact hf.1.monotone (show size c + 2 + i.val ≤ size c + 2 + j.val by
              have : i.val ≤ j.val := hr; omega))
        · refine (hShift' (v j) (hvle j) (v i)
            ((add_le_add_iff_left (Y E')).1 (by
              rw [hfi, hfi]; exact hf.1.monotone (show size c + 2 + i.val ≤ size c + 2 + j.val by
                have := pattern_rel_le hq k hk i.isLt j.isLt hr; omega)))
            k kp hk).1 ?_
          rw [hfi, hfi]
          exact hf.2 k hk ⟨size c + 2 + i.val, by omega⟩ ⟨size c + 2 + j.val, by omega⟩
            ((jumpLayerPos_rel kp hk (by omega) (by omega)).2
              (Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
                by simpa only [Nat.add_sub_cancel_left] using hr⟩))
      have hvLast : IsGreatest (Set.range v) (v ⟨size q - 1, by omega⟩) := by
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hv.1.monotone (show i.val ≤ size q - 1 by have := i.isLt; omega)
      have valq := codeValue_valueIs hR hq
      rw [codeValue_eq_canonical hR hq, hqval] at valq
      have hle := (valq.2 ⟨v, hv, hvLast⟩).trans (hvle _)
      exact (lhVal_strictMono hδ'γ (valueIndex_lt_answer (asValue q hq))).not_ge hle
  · have eqJ : jumpOp c q = jumpLayerZero c q := by simp [jumpOp, hnot1, h2]
    have hp := jumpLayerZero_pattern S.good hq
    have hvalp : canonicalValue 2 (jumpLayerZero c q) = Y E' + lhVal δ' := eqJ ▸ hJval
    have hspec := codeValue_valueIs hR hp
    rw [codeValue_eq_canonical hR hp, hvalp] at hspec
    obtain ⟨⟨f, hf, hTop⟩, _⟩ := hspec
    have hsz : size (jumpLayerZero c q) = size c + 1 + size q := jumpLayerZero_size c q
    have hr2_rel : rel (jumpLayerZero c q) 2 0 (size c + 1) :=
      (jumpLayerZero_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inl (layer_pair c (size q - 1)))
    have hr1_rel : rel (jumpLayerZero c q) 1 0 (size (jumpLayerZero c q) - 1) := by
      have h1 : size (jumpLayerZero c q) - 1 = size c + (size q - 1) + 1 := by omega
      rw [h1]
      exact (jumpLayerZero_rel (by decide) (by decide) (by omega) (by omega)).2 (Or.inl (layer_span c (size q - 1)))
    exact hContra_a hp hvalp f hf hTop (by omega) (by omega) (by omega)
      (hf.2 2 le_rfl ⟨0, by omega⟩ ⟨size c + 1, by omega⟩ hr2_rel)
      (hf.2 1 (by decide) ⟨0, by omega⟩ ⟨size (jumpLayerZero c q) - 1, by omega⟩ hr1_rel) fun _ hbY => by
      let v : Fin (size q) → O := fun i => f ⟨size c + 1 + i.val, by omega⟩ - Y E'
      have hfi : ∀ i : Fin (size q), Y E' + v i = f ⟨size c + 1 + i.val, by omega⟩ := fun i =>
        Ordinal.add_sub_cancel_of_le (hbY ▸ hf.1.monotone (show size c + 1 ≤ size c + 1 + i.val by omega))
      have hvle : ∀ i, v i ≤ lhVal δ' := fun i =>
        (add_le_add_iff_left (Y E')).1 ((hfi i).symm ▸ (hTop.2 ⟨_, rfl⟩))
      have hv : covers rows 2 q v := by
        refine ⟨fun i j hij => (add_lt_add_iff_left (Y E')).1 (by
          rw [hfi, hfi]; exact hf.1 (show size c + 1 + i.val < size c + 1 + j.val by omega)), ?_⟩
        intro k hk i j hr
        rcases Nat.eq_zero_or_pos k with rfl | kp
        · exact (add_le_add_iff_left (Y E')).1 (by
            rw [hfi, hfi]; exact hf.1.monotone (show size c + 1 + i.val ≤ size c + 1 + j.val by
              have : i.val ≤ j.val := hr; omega))
        · by_cases hij : i.val = j.val
          · have : i = j := Fin.ext hij
            subst this; exact rows_refl hR kp hk _
          · have hle_ij : i.val ≤ j.val := pattern_rel_le hq k hk i.isLt j.isLt hr
            have hi_pos : 0 < i.val := by
              by_contra h0
              have hi0 : i.val = 0 := by omega
              have h1 : rel q 1 0 j.val := by
                rcases Nat.eq_or_lt_of_le kp with rfl | h12
                · exact hi0 ▸ hr
                · have hk2 : k = 2 := by omega
                  subst hk2
                  exact (hq.2 1 (by decide) 0 hq.1 j.val j.isLt 0 hq.1).2.1 (hi0 ▸ hr)
              exact h2 (hasZeroEdgeBool_iff.2 ⟨j.val, by omega, j.isLt, h1⟩)
            refine (hShift' (v j) (hvle j) (v i)
              ((add_le_add_iff_left (Y E')).1 (by
                rw [hfi, hfi]; exact hf.1.monotone (show size c + 1 + i.val ≤ size c + 1 + j.val by omega)))
              k kp hk).1 ?_
            rw [hfi, hfi]
            have hiLt := i.isLt
            have hjLt := j.isLt
            exact hf.2 k hk ⟨size c + 1 + i.val, by omega⟩ ⟨size c + 1 + j.val, by omega⟩
              ((jumpLayerZero_rel kp hk (by omega) (by omega)).2
                (Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
                  by simpa only [Nat.add_sub_cancel_left] using hr⟩))
      have hvLast : IsGreatest (Set.range v) (v ⟨size q - 1, by omega⟩) := by
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hv.1.monotone (show i.val ≤ size q - 1 by have := i.isLt; omega)
      have valq := codeValue_valueIs hR hq
      rw [codeValue_eq_canonical hR hq, hqval] at valq
      have hle := (valq.2 ⟨v, hv, hvLast⟩).trans (hvle _)
      exact (lhVal_strictMono hδ'γ (valueIndex_lt_answer (asValue q hq))).not_ge hle

/-- Every jump strictly increases the epsilon index: `ε_β < valueIndex (jumpOp c q)`. -/
theorem jumpOp_index_gt {c q : ℕ} {β : O} (S : ExactAtom c β) (hq : pattern 2 q) :
    ε_ β < valueIndex (asValue (jumpOp c q) (jumpOp_pattern S.good hq)) := by
  by_cases h1 : size q ≤ 1
  · have eqJ : jumpOp c q = succCode c := by simp [jumpOp, h1]
    have ev : asValue (jumpOp c q) (jumpOp_pattern S.good hq) = asValue (succCode c) S.succ.good :=
      Subtype.ext (congrArg (canonicalValue 2) eqJ)
    rw [ev, S.succ.index]
    exact (veblen_right_strictMono 1) (lt_add_one β)
  · have hq2 : 2 ≤ size q := by omega
    have hlt_val : canonicalValue 2 c < canonicalValue 2 (jumpOp c q) := by
      -- In any cover `f` of `jumpLayerPos c q` or `jumpLayerZero c q`, nodes `1..size c`
      -- form a cover of `c` strictly below `f (size c + 1) < f (last)`.
      have hsub : ∀ {p : ℕ} (hp : pattern 2 p) (hsz : size c + 3 ≤ size p)
          (hinner : ∀ k, 1 ≤ k → k ≤ 2 → ∀ i j, i < size c → j < size c →
            rel c k i j → rel p k (i + 1) (j + 1)),
          canonicalValue 2 c < canonicalValue 2 p := by
        intro p hp hsz hinner
        have hspec := codeValue_valueIs hR hp
        rw [codeValue_eq_canonical hR hp] at hspec
        obtain ⟨⟨f, hf, hTop⟩, _⟩ := hspec
        let g : Fin (size c) → O := fun i => f ⟨i.val + 1, by omega⟩
        have hg : covers rows 2 c g := by
          refine ⟨fun i j hij => hf.1 (Nat.add_lt_add_right hij 1), ?_⟩
          intro k hk i j hr
          rcases Nat.eq_zero_or_pos k with rfl | kp
          · exact hf.1.monotone (Nat.add_le_add_right (show i.val ≤ j.val from hr) 1)
          · exact hf.2 k hk ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (hinner k kp hk i.val j.val i.isLt j.isLt hr)
        have hc1 : 1 ≤ size c := S.good.1
        have hgLast : IsGreatest (Set.range g) (g ⟨size c - 1, by omega⟩) := by
          refine ⟨⟨_, rfl⟩, ?_⟩
          rintro _ ⟨i, rfl⟩
          exact hg.1.monotone (show i.val ≤ size c - 1 by have := i.isLt; omega)
        have valc := codeValue_valueIs hR S.good
        rw [codeValue_eq_canonical hR S.good] at valc
        have hle : canonicalValue 2 c ≤ g ⟨size c - 1, by omega⟩ := valc.2 ⟨g, hg, hgLast⟩
        have hlt1 : g ⟨size c - 1, by omega⟩ < f ⟨size c + 1, by omega⟩ :=
          hf.1 (show size c - 1 + 1 < size c + 1 by omega)
        exact (hle.trans_lt hlt1).trans_le (hTop.2 ⟨_, rfl⟩)
      by_cases h2 : hasZeroEdgeBool q = true
      · have eqJ : jumpOp c q = jumpLayerPos c q := by simp [jumpOp, h1, h2]
        rw [eqJ]
        have hsz := jumpLayerPos_size c q
        refine hsub (jumpLayerPos_pattern S.good hq) (by omega) fun k kp hk i j hi hj hr => ?_
        exact (jumpLayerPos_rel kp hk (by omega) (by omega)).2 (Or.inl
          ((layer_rel kp hk (by omega) (by omega)).2
            (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by simpa only [Nat.add_sub_cancel] using hr⟩))))
      · have eqJ : jumpOp c q = jumpLayerZero c q := by simp [jumpOp, h1, h2]
        rw [eqJ]
        have hsz := jumpLayerZero_size c q
        refine hsub (jumpLayerZero_pattern S.good hq) (by omega) fun k kp hk i j hi hj hr => ?_
        exact (jumpLayerZero_rel kp hk (by omega) (by omega)).2 (Or.inl
          ((layer_rel kp hk (by omega) (by omega)).2
            (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by simpa only [Nat.add_sub_cancel] using hr⟩))))
    rw [← S.index]
    exact (valueIndex_lt_iff (asValue c S.good) (asValue (jumpOp c q) (jumpOp_pattern S.good hq))).2 hlt_val

end UniformJumpOp

/-! ## Section 4: Master Induction Below `φ(2, 0)` and Exactness of `jumpOp` -/

section MasterInductionAndUniformJump

/-- Concrete order-two code for `ε_0`: `serialCode 1 0`. -/
def epsZeroCode : ℕ := RnCompositionalCode.serialCode 1 0

theorem epsZero_exact : ExactAtom epsZeroCode 0 := by
  have hp : pattern 2 epsZeroCode := RnCompositionalCode.serialCode_pattern (k := 1) (n := 0) (by decide)
  have hpos : HasZeroEdge epsZeroCode :=
    ⟨1, by decide, by rw [epsZeroCode, RnCompositionalCode.serialCode_size]; decide,
      (RnCompositionalCode.serialCode_first (k := 1) (n := 0) (by decide) (by decide)).2 (by decide)⟩
  have hval : canonicalValue 2 epsZeroCode = RnSerialCalibration.P := by
    change RnCompositionalCode.value 1 0 = RnSerialCalibration.P
    rw [RnSerialCalibration.value_eq hR (by decide : 0 < 1) 0, RnIndexCalibration.Bw_eq_mul]
    simp
  have hidx : valueIndex (asValue epsZeroCode hp) = ε_ 0 := by
    have e : asValue epsZeroCode hp = RnIndexCalibration.Pv := Subtype.ext hval
    rw [e, RnIndexCalibration.valueIndex_P]
  have hcap : canonicalValue 2 epsZeroCode < ε_ (0 + 1) := by
    rw [hval, RnSerialCalibration.P_eq]
    simpa only [zero_add] using RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ 0
  exact ⟨hp, hpos, hidx, hcap⟩

/-- Helper: `noFork` for any `E = ε_θ` with `θ < segmentTop`, `Data rows E`, `AvoidSupply rows E`. -/
private theorem noFork_of_lt_top {θ : O} (hθ : θ < segmentTop)
    (D : Data rows (ε_ θ)) (A : AvoidSupply rows (ε_ θ)) :
    ∀ z, X (ε_ θ) < z → rows 2 (X (ε_ θ)) z → z = Y (ε_ θ) := by
  have eT : ε_ θ < segmentTop := ((veblen_right_strictMono 1) hθ).trans_eq top_epsilon_fixed
  have hw : (ω : O) < segmentTop := by
    obtain ⟨a, ea⟩ := epsilon_in_range top_power_fixed
    exact ea ▸ omega0_lt_epsilon a
  have xT : X (ε_ θ) < segmentTop :=
    (top_epsilon_fixed ▸ RnSigmaExactUnconditional.eps_mul_principal segmentTop) eT hw
  have hab : X (ε_ θ) < Y (ε_ θ) := lt_add_pos_N (X (ε_ θ)) D.pos
  have hp : rows 2 (X (ε_ θ)) (Y (ε_ θ)) := pair_of_cover_supply hR D A
  intro z hz h2
  rcases lt_trichotomy z (Y (ε_ θ)) with h | h | h
  · exact False.elim (xT.not_ge (RnPhiTwoZero.veblen_two_zero_le_fork_source hR hz h h2 hp))
  · exact h
  · exact False.elim (xT.not_ge (RnPhiTwoZero.veblen_two_zero_le_fork_source hR hab h hp h2))

/-- Transfinite closure of `finiteStrip_step_ord`: cofinal `H`-reaches below `E` (with `H < E`)
yield `rows 1 (X E) (Y E + H)`. -/
theorem reach_of_cofinalReachOrd {E : O} (D : Data rows E) (A : AvoidSupply rows E)
    (nfE : ∀ z, X E < z → rows 2 (X E) z → z = Y E)
    (mul : IsPrincipal (· * ·) E) (hw : ω + 1 < E)
    {H : O} (hHE : H < E) (C : CofinalReachOrd E H) :
    rows 1 (X E) (Y E + H) := by
  suffices h : ∀ z ≤ H, rows 1 (X E) (Y E + z) from h H le_rfl
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hzH
    rcases Ordinal.zero_or_succ_or_isSuccLimit z with rfl | ⟨v, rfl⟩ | hlim
    · simpa only [add_zero] using (D.roots hR A).top_end hR
    · rw [Order.succ_eq_add_one] at hzH ⊢
      have hvH : v < H := (lt_add_one v).trans_le hzH
      have hvE : v < E := hvH.trans hHE
      have Cv : CofinalReachOrd E v := fun d hd => by
        obtain ⟨e, hde, heE, De, Ae, nfe, hre⟩ := C d hd
        exact ⟨e, hde, heE, De, Ae, nfe,
          RnUpperWitness.rows1_between' hR (le_self_add.trans le_self_add) ((add_le_add_iff_left (Y e)).2 hvH.le) hre⟩
      have hBig : rows 1 (X E) (Y E + v) := ih v (lt_add_one v) hvH.le
      simpa only [add_assoc] using finiteStrip_step_ord D A nfE mul hw hvE Cv hBig
    · have hx : X E < Y E + z := (lt_add_pos_N (X E) D.pos).trans (lt_add_pos_N (Y E) hlim.bot_lt)
      refine Proofs.N61.rowOne_right_at_limit hR (by decide) hx ?_ ?_
      · intro q hq
        exact ⟨q + 1, (isSuccLimit_add (Y E) hlim).succ_lt hq, lt_add_one q⟩
      · intro q h1 h2
        by_cases hq : q ≤ Y E
        · exact RnUpperWitness.rows1_between' hR h1 hq ((D.roots hR A).top_end hR)
        · have hleY : Y E ≤ q := (lt_of_not_ge hq).le
          have eq := Ordinal.add_sub_cancel_of_le hleY
          have hlt : q - Y E < z := (add_lt_add_iff_left (Y E)).1 (by rwa [eq])
          rw [← eq]
          exact ih (q - Y E) hlt (hlt.le.trans hzH)

/-- Uniqueness of the last Cantor-normal-form exponent `γ` in `θ = β + ω^γ`. -/
private theorem add_opow_last_unique {β₁ β₂ γ₁ γ₂ : O}
    (heq : β₁ + (ω : O) ^ γ₁ = β₂ + (ω : O) ^ γ₂) : γ₁ = γ₂ := by
  have hlt_contra : ∀ {a b x y : O}, a + (ω : O) ^ x = b + (ω : O) ^ y → x < y → False := by
    intro a b x y h hxy
    have hpow : (ω : O) ^ x < (ω : O) ^ y := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hxy
    rcases le_or_gt b a with hba | hab
    · have ha : a < b + (ω : O) ^ y := by
        rw [← h]; exact lt_add_pos_N a (opow_pos x omega0_pos)
      have eq := Ordinal.add_sub_cancel_of_le hba
      have hr : a - b < (ω : O) ^ y := (add_lt_add_iff_left b).1 (eq.symm ▸ ha)
      have hsum : (a - b) + (ω : O) ^ x < (ω : O) ^ y :=
        (Ordinal.isPrincipal_add_omega0_opow y) hr hpow
      have hlt : a + (ω : O) ^ x < b + (ω : O) ^ y := by
        rw [← eq, add_assoc]; exact (add_lt_add_iff_left b).2 hsum
      exact hlt.ne h
    · have hlt : a + (ω : O) ^ x < b + (ω : O) ^ y :=
        (add_le_add_left hab.le ((ω : O) ^ x)).trans_lt ((add_lt_add_iff_left b).2 hpow)
      exact hlt.ne h
  rcases lt_trichotomy γ₁ γ₂ with h | h | h
  · exact False.elim (hlt_contra heq h)
  · exact h
  · exact False.elim (hlt_contra heq.symm h)

/-- The unique last Cantor-normal-form exponent of `θ` (`0` when `θ = 0`). -/
noncomputable def tailExp (θ : O) : O :=
  if h : 0 < θ then (RnCarlsonRecurrence.exists_add_opow_last θ h).choose_spec.choose else 0

theorem tailExp_spec {θ : O} (hθ : 0 < θ) :
    ∃ β : O, θ = β + (ω : O) ^ tailExp θ ∧ (ω : O) ^ tailExp θ ≤ θ := by
  have h := (RnCarlsonRecurrence.exists_add_opow_last θ hθ).choose_spec.choose_spec
  exact ⟨(RnCarlsonRecurrence.exists_add_opow_last θ hθ).choose, by simpa only [tailExp, dif_pos hθ] using h⟩

theorem tailExp_eq_of_add_opow {β γ : O} : tailExp (β + (ω : O) ^ γ) = γ := by
  have hpos : 0 < β + (ω : O) ^ γ := (opow_pos γ omega0_pos).trans_le le_add_self
  obtain ⟨β', heq, _⟩ := tailExp_spec hpos
  exact (add_opow_last_unique heq).symm

theorem tailExp_lt_of_between {β γ θ' : O} (h1 : β < θ') (h2 : θ' < β + (ω : O) ^ γ) :
    tailExp θ' < γ := by
  have hξpos : 0 < θ' - β := pos_iff_ne_zero.2 fun h0 => h1.ne' (by
    have := Ordinal.add_sub_cancel_of_le h1.le; simpa [h0] using this.symm)
  have hξlt : θ' - β < (ω : O) ^ γ :=
    (add_lt_add_iff_left β).1 (by rwa [Ordinal.add_sub_cancel_of_le h1.le])
  obtain ⟨ξ₀, δ, hξeq, hδle⟩ := RnCarlsonRecurrence.exists_add_opow_last (θ' - β) hξpos
  have hθ'eq : θ' = (β + ξ₀) + (ω : O) ^ δ := by
    rw [add_assoc, ← hξeq, Ordinal.add_sub_cancel_of_le h1.le]
  rw [hθ'eq, tailExp_eq_of_add_opow]
  exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).1 (hδle.trans_lt hξlt)

/-- Helper: `ξ ≤ kappaVal rows ξ` for all `ξ < canonicalAnswer 2`. -/
private theorem id_le_kappaVal {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    ξ ≤ kappaVal rows ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    apply le_of_forall_lt
    intro α hα
    exact (ih α hα (hα.trans hξ)).trans_lt (kappaVal_strictMono hR hα hξ)

/-- Helper: if `Data rows E` and `rows 1 E (Y E + H)` and `lhVal E ≤ Y E + H`,
then `lhVal E = Y E + H`. -/
private theorem lhVal_eq_of_data_tail {E H : O} (hE : E < canonicalAnswer 2)
    (D : Data rows E) (hReach : rows 1 (X E) (Y E + H)) (hUp : lhVal E ≤ Y E + H) :
    lhVal E = Y E + H := by
  have hE_reach : rows 1 E (Y E + H) := by
    have h1 : rows 1 (E * (1 : ℕ)) (X E) := D.chain_omega hR le_rfl
    simp only [Nat.cast_one, mul_one] at h1
    exact RnUpperWitness.rows1_trans' hR h1 hReach
  have hκ_eq : kappaVal rows E = E := by
    apply le_antisymm _ (id_le_kappaVal hE)
    by_contra! hgt
    have hspec := kappaVal_spec hR hE
    have hκ_le : kappaVal rows E ≤ lhVal E := (laws hR).le hspec.2.1.1
    have h1 : rows 1 E (kappaVal rows E) :=
      RnUpperWitness.rows1_between' hR hgt.le (hκ_le.trans hUp) hE_reach
    exact hspec.1 E hgt h1
  have hLo : Y E + H ≤ lhVal E := by
    have hspec := (kappaVal_spec hR hE).2.1
    rw [hκ_eq] at hspec
    exact hspec.2 hE_reach
  exact le_antisymm hUp hLo

/-- Master structural record at every `0 < θ < segmentTop = φ(2, 0)`. -/
structure EpsData (θ : O) where
  data : Data rows (ε_ θ)
  avoid : AvoidSupply rows (ε_ θ)
  tail : rows 1 (X (ε_ θ)) (Y (ε_ θ) + lhVal (tailExp θ))
  lh_eq : lhVal (ε_ θ) = Y (ε_ θ) + lhVal (tailExp θ)
  lh_tail_lt : lhVal (tailExp θ) < ε_ θ
  hasAtom : ∃ c, ExactAtom c θ

/-- **Master strong induction below `φ(2, 0)`**: for every `0 < θ < segmentTop`,
`ε_θ` has `Data`, `AvoidSupply`, exact tail reach `Y(ε_θ) + lhVal (tailExp θ)`,
exact `lhVal(ε_θ) = Y(ε_θ) + lhVal (tailExp θ)`, and an `ExactAtom`. -/
theorem eps_data_below_top (θ : O) (hθ0 : 0 < θ) (hθ : θ < segmentTop) : EpsData θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    have hAtomBelow : ∀ α < θ, ∃ c, ExactAtom c α := fun α hα => by
      rcases eq_zero_or_pos α with rfl | hα0
      · exact ⟨epsZeroCode, epsZero_exact⟩
      · exact (ih α hα hα0 (hα.trans hθ)).hasAtom
    obtain ⟨β, hθeq, hpow_le⟩ := tailExp_spec hθ0
    set γ := tailExp θ
    set E := ε_ θ
    have hE_lt_top : E < segmentTop := ((veblen_right_strictMono 1) hθ).trans_eq top_epsilon_fixed
    have hE_lt_ca : E < canonicalAnswer 2 :=
      hE_lt_top.trans RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer
    have hγ_le_θ : γ ≤ θ := (Ordinal.right_le_opow γ one_lt_omega0).trans hpow_le
    have hγ_lt_top : γ < segmentTop := hγ_le_θ.trans_lt hθ
    have hγ_lt_ca : γ < canonicalAnswer 2 :=
      hγ_lt_top.trans RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer
    have hβ_lt_θ : β < θ := by
      rw [hθeq]; exact lt_add_pos_N β (opow_pos γ omega0_pos)
    -- Step 1: `Data rows E` and `AvoidSupply rows E`
    have hDA : Data rows E ∧ AvoidSupply rows E := by
      rcases eq_zero_or_pos γ with hγ0 | hγpos
      · have hθs : θ = β + 1 := by rw [hθeq, hγ0, opow_zero]
        obtain ⟨cβ, Sβ⟩ := hAtomBelow β hβ_lt_θ
        dsimp only [E]
        rw [hθs]
        exact ⟨seedData Sβ.toSeed (hθs ▸ hθ0), seedAvoid Sβ.toSeed⟩
      · have hlim_pow : Order.IsSuccLimit ((ω : O) ^ γ) :=
          Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hγpos.ne'
        have hlim_θ : Order.IsSuccLimit θ := hθeq ▸ isSuccLimit_add β hlim_pow
        have hC : CofinalPairData rows E := fun d hd => by
          obtain ⟨α, hαθ, hdα⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hlim_θ).1 hd
          let α' := max α 1
          have h1lt : (1 : O) < θ := by
            simpa only [Order.succ_eq_add_one, zero_add] using hlim_θ.succ_lt hθ0
          have hα'θ : α' < θ := max_lt hαθ h1lt
          have hα'0 : 0 < α' := zero_lt_one.trans_le (le_max_right α 1)
          have hIH := ih α' hα'θ hα'0 (hα'θ.trans hθ)
          exact ⟨ε_ α', hdα.trans_le ((isNormal_veblen 1).monotone (le_max_left α 1)),
            (veblen_right_strictMono 1) hα'θ, hIH.data, hIH.avoid⟩
        exact ⟨data_of_cofinal hR (epsilon_pos θ) (RnSigmaExactUnconditional.eps_ap θ) hC,
               avoid_of_cofinal hC⟩
    obtain ⟨D, A⟩ := hDA
    -- Step 2: `noFork` at `E`
    have nfE : ∀ z, X E < z → rows 2 (X E) z → z = Y E := noFork_of_lt_top hθ D A
    -- Step 3: `lhVal γ < E`
    have hlhγ_lt_E : lhVal γ < E := by
      rcases eq_zero_or_pos γ with hγ0 | hγpos
      · rw [hγ0, lhVal_zero]; exact epsilon_pos θ
      · rcases hγ_le_θ.lt_or_eq with hγθ | hγθ
        · obtain ⟨cγ, Sγ⟩ := hAtomBelow γ hγθ
          have hγ_lt_eps : γ < ε_ γ := strict_epsilon_below_top hγ_lt_top
          have h1 : lhVal γ < lhVal (ε_ γ) :=
            lhVal_strictMono hγ_lt_eps
              ((((veblen_right_strictMono 1) hγ_lt_top).trans_eq top_epsilon_fixed).trans
                RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer)
          have h2 : lhVal (ε_ γ) = canonicalValue 2 cγ := by
            rw [← Sγ.index, lhVal_valueIndex]; rfl
          exact (h1.trans_eq h2).trans (Sγ.cap.trans_le
            ((veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hγθ)))
        · -- `γ = θ`, so `ω^θ = θ`, hence `θ = ε_α` with `α < θ`
          have hfix : (ω : O) ^ θ = θ :=
            le_antisymm (hγθ ▸ hpow_le) (Ordinal.right_le_opow θ one_lt_omega0)
          obtain ⟨α, hαeq⟩ := epsilon_in_range hfix
          have hαθ : α < θ := by
            by_contra! hge
            have hlt_eps : θ < ε_ θ := strict_epsilon_below_top hθ
            exact hlt_eps.not_ge (((isNormal_veblen 1).monotone hge).trans_eq hαeq)
          obtain ⟨cα, Sα⟩ := hAtomBelow α hαθ
          have h1 : lhVal γ = canonicalValue 2 cα := by
            have h2 := lhVal_valueIndex (asValue cα Sα.good)
            rw [Sα.index] at h2
            rw [hγθ, ← hαeq]
            exact h2
          exact h1 ▸ Sα.cap.trans_le ((veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hαθ))
    -- Step 4: `tail : rows 1 (X E) (Y E + lhVal γ)`
    have hmulE : IsPrincipal (· * ·) E := RnSigmaExactUnconditional.eps_mul_principal θ
    have hwE : (ω : O) + 1 < E := RnSigmaOmegaOmega.add_one_lt_epsilon (omega0_lt_epsilon θ)
    have hTail : rows 1 (X E) (Y E + lhVal γ) := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit γ with hγ0 | ⟨δ, hγs⟩ | hγlim
      · rw [hγ0, lhVal_zero, add_zero]
        exact (D.roots hR A).top_end hR
      · -- Successor `γ = Order.succ δ = δ + 1`
        rw [Order.succ_eq_add_one] at hγs
        have hδ_lt_γ : δ < γ := hγs ▸ lt_add_one δ
        have hδ_lt_ca : δ < canonicalAnswer 2 := hδ_lt_γ.trans hγ_lt_ca
        have hlhδ_lt_E : lhVal δ < E :=
          (lhVal_strictMono hδ_lt_γ hγ_lt_ca).trans hlhγ_lt_E
        have hCδ : CofinalReachOrd E (lhVal δ) := fun d hd => by
          let F : O → O := fun a => ε_ (β + (ω : O) ^ δ * a)
          have hnorm : Order.IsNormal F :=
            (isNormal_veblen 1).comp ((isNormal_add_right β).comp
              (isNormal_mul_right (opow_pos δ omega0_pos)))
          have hFω : F ω = E := by
            dsimp only [F]; rw [← opow_succ, Order.succ_eq_add_one, hγs, ← hθeq]
          obtain ⟨a, haω, hda⟩ := (hnorm.lt_iff_exists_lt isSuccLimit_omega0).1 (hFω.symm ▸ hd)
          obtain ⟨n, rfl⟩ := lt_omega0.1 haω
          let α := β + (ω : O) ^ δ * ((n + 1 : ℕ) : O)
          have hα_eq : α = (β + (ω : O) ^ δ * (n : O)) + (ω : O) ^ δ := by
            dsimp only [α]; rw [Nat.cast_succ, mul_add_one, add_assoc]
          have hα0 : 0 < α := hα_eq ▸ (opow_pos δ omega0_pos).trans_le le_add_self
          have hαθ : α < θ := by
            rw [hθeq, ← hγs, ← Order.succ_eq_add_one, opow_succ]
            exact (add_lt_add_iff_left β).2
              ((isNormal_mul_right (opow_pos δ omega0_pos)).strictMono (natCast_lt_omega0 (n + 1)))
          have hIH := ih α hαθ hα0 (hαθ.trans hθ)
          have hte : tailExp α = δ := hα_eq ▸ tailExp_eq_of_add_opow
          refine ⟨ε_ α, hda.trans_le (hnorm.monotone (by exact_mod_cast Nat.le_succ n)),
            (veblen_right_strictMono 1) hαθ, hIH.data, hIH.avoid,
            noFork_of_lt_top (hαθ.trans hθ) hIH.data hIH.avoid, ?_⟩
          simpa only [hte] using hIH.tail
        have hReachδ : rows 1 (X E) (Y E + lhVal δ) :=
          reach_of_cofinalReachOrd D A nfE hmulE hwE hlhδ_lt_E hCδ
        have hReachSucc : rows 1 (X E) (Y E + (lhVal δ + 1)) := by
          simpa only [add_assoc] using finiteStrip_step_ord D A nfE hmulE hwE hlhδ_lt_E hCδ hReachδ
        have hκ_eq : kappaVal rows γ = lhVal δ + 1 := by
          rw [← hγs]; exact kappaVal_succ hR (hγs.symm ▸ hγ_lt_ca)
        have hκ_spec := kappaVal_spec hR hγ_lt_ca
        exact reach_of_kappa_reach D A nfE
          (by rw [hκ_eq]; exact zero_lt_one.trans_le le_add_self)
          ((laws hR).le hκ_spec.2.1.1)
          (hκ_eq ▸ hReachSucc) hκ_spec.2.1.1
      · -- Limit `γ`
        have hκ_eq : kappaVal rows γ = ⨆ δ : Set.Iio γ, lhVal δ.1 :=
          (iSup_lhVal_eq_kappaVal_limit hR hγlim hγ_lt_ca).symm
        have hκ_spec := kappaVal_spec hR hγ_lt_ca
        have hκ_le_lh : kappaVal rows γ ≤ lhVal γ := (laws hR).le hκ_spec.2.1.1
        have hκ_lt_E : kappaVal rows γ < E := hκ_le_lh.trans_lt hlhγ_lt_E
        have hκ_sup : kappaVal rows γ = ⨆ ξ : Set.Iio γ, kappaVal rows ξ.1 :=
          kappaVal_limit hR hγlim hγ_lt_ca
        haveI : Nonempty (Set.Iio γ) := ⟨⟨0, hγlim.bot_lt⟩⟩
        have hκ_lim : Order.IsSuccLimit (kappaVal rows γ) := by
          refine ⟨?_, fun a hcov => ?_⟩
          · intro hmin
            have h1 : (1 : O) < γ := by
              have h0γ : (0 : O) < γ := hγlim.bot_lt
              simpa only [Order.succ_eq_add_one, zero_add] using hγlim.succ_lt h0γ
            have h0lt : (0 : O) < kappaVal rows γ :=
              (zero_lt_one.trans_le (id_le_kappaVal (h1.trans hγ_lt_ca))).trans
                (kappaVal_strictMono hR h1 hγ_lt_ca)
            exact (hmin h0lt.le).not_gt h0lt
          · have ha : a < ⨆ ξ : Set.Iio γ, kappaVal rows ξ.1 := hκ_sup ▸ hcov.1
            obtain ⟨⟨ξ, hξγ⟩, haξ⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).1 ha
            have h1 : Order.succ a ≤ kappaVal rows ξ := Order.succ_le_of_lt haξ
            exact hcov.2 (Order.lt_succ a) (h1.trans_lt (kappaVal_strictMono hR hξγ hγ_lt_ca))
        have hReachLt : ∀ w < kappaVal rows γ, rows 1 (X E) (Y E + w) := fun w hw => by
          have hw' : w < ⨆ δ : Set.Iio γ, lhVal δ.1 := hκ_eq ▸ hw
          obtain ⟨⟨δ₀, hδ₀γ⟩, hwδ₀⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).1 hw'
          have hCw : CofinalReachOrd E w := fun d hd => by
            let F : O → O := fun a => ε_ (β + (ω : O) ^ a)
            have hnorm : Order.IsNormal F :=
              (isNormal_veblen 1).comp ((isNormal_add_right β).comp (isNormal_opow one_lt_omega0))
            have hFγ : F γ = E := by dsimp only [F]; rw [← hθeq]
            obtain ⟨δ, hδγ, hdδ⟩ := (hnorm.lt_iff_exists_lt hγlim).1 (hFγ.symm ▸ hd)
            let δ' := max δ δ₀
            have hδ'γ : δ' < γ := max_lt hδγ hδ₀γ
            let α := β + (ω : O) ^ δ'
            have hα0 : 0 < α := (opow_pos δ' omega0_pos).trans_le le_add_self
            have hαθ : α < θ := by
              rw [hθeq]; exact (add_lt_add_iff_left β).2 ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hδ'γ)
            have hIH := ih α hαθ hα0 (hαθ.trans hθ)
            have hte : tailExp α = δ' := tailExp_eq_of_add_opow
            have hwle : w ≤ lhVal δ' :=
              hwδ₀.le.trans (by
                rcases (le_max_right δ δ₀).lt_or_eq with h | h
                · exact (lhVal_strictMono h (hδ'γ.trans hγ_lt_ca)).le
                · exact le_of_eq (congrArg lhVal h))
            refine ⟨ε_ α, hdδ.trans_le (hnorm.monotone (le_max_left δ δ₀)),
              (veblen_right_strictMono 1) hαθ, hIH.data, hIH.avoid,
              noFork_of_lt_top (hαθ.trans hθ) hIH.data hIH.avoid, ?_⟩
            exact RnUpperWitness.rows1_between' hR
              ((lt_add_pos_N (X (ε_ α)) hIH.data.pos).le.trans le_self_add)
              ((add_le_add_iff_left (Y (ε_ α))).2 hwle) (hte ▸ hIH.tail)
          exact reach_of_cofinalReachOrd D A nfE hmulE hwE (hw.trans hκ_lt_E) hCw
        have hReachκ : rows 1 (X E) (Y E + kappaVal rows γ) := by
          have hx : X E < Y E + kappaVal rows γ :=
            (lt_add_pos_N (X E) D.pos).trans (lt_add_pos_N (Y E) hκ_lim.bot_lt)
          refine Proofs.N61.rowOne_right_at_limit hR (by decide) hx ?_ ?_
          · intro q hq
            exact ⟨q + 1, (isSuccLimit_add (Y E) hκ_lim).succ_lt hq, lt_add_one q⟩
          · intro q h1 h2
            by_cases hq : q ≤ Y E
            · exact RnUpperWitness.rows1_between' hR h1 hq ((D.roots hR A).top_end hR)
            · have hleY : Y E ≤ q := (lt_of_not_ge hq).le
              have eq := Ordinal.add_sub_cancel_of_le hleY
              have hlt : q - Y E < kappaVal rows γ := (add_lt_add_iff_left (Y E)).1 (by rwa [eq])
              rw [← eq]
              exact hReachLt (q - Y E) hlt
        exact reach_of_kappa_reach D A nfE hκ_lim.bot_lt hκ_le_lh hReachκ hκ_spec.2.1.1
    -- Step 5: `hasAtom` and `lh_eq`
    obtain ⟨cβ, Sβ⟩ := hAtomBelow β hβ_lt_θ
    obtain ⟨wγ, hwγ⟩ := valueIndex_surjective_below hγ_lt_ca
    obtain ⟨q, hq, hqval⟩ := wγ.2
    have hqidx : valueIndex (asValue q hq) = γ := by
      have : asValue q hq = wγ := Subtype.ext hqval
      rwa [this]
    have hUp_val : canonicalValue 2 (jumpOp cβ q) ≤ Y E + lhVal γ := by
      have h := jumpOp_top_upper Sβ hq (by rwa [hqidx, ← hθeq]) (by rwa [hqidx, ← hθeq])
        (by rwa [hqidx, ← hθeq]) (by rwa [hqidx, ← hθeq])
      simpa only [hqidx, ← hθeq] using h
    have hCap : canonicalValue 2 (jumpOp cβ q) < ε_ (θ + 1) := by
      apply hUp_val.trans_lt
      exact (RnSigmaExactUnconditional.eps_ap (θ + 1))
        (by simpa only [Y, mul_add_one] using RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ θ)
        (hlhγ_lt_E.trans ((veblen_right_strictMono 1) (lt_add_one θ)))
    have hpJ := jumpOp_pattern Sβ.good hq
    obtain ⟨θ', hθ'eq⟩ := epsilon_in_range (jumpOp_side_epsilon Sβ.good hq)
    have hθ'le : θ' ≤ θ := by
      have h1 : ε_ θ' < ε_ (θ + 1) := by
        rw [show ε_ θ' = valueIndex (asValue (jumpOp cβ q) hpJ) from hθ'eq]
        exact (RnIndexCalibration.valueIndex_le_val (asValue (jumpOp cβ q) hpJ)).trans_lt hCap
      exact Order.lt_add_one_iff.1 ((veblen_right_strictMono 1).lt_iff_lt.1 h1)
    have hβ_lt_θ' : β < θ' := by
      have h1 := jumpOp_index_gt Sβ hq
      rw [← hθ'eq] at h1
      exact (veblen_right_strictMono 1).lt_iff_lt.1 h1
    have hθ'_eq_θ : θ' = θ := by
      by_contra hne
      have hlt' : θ' < θ := lt_of_le_of_ne hθ'le hne
      have hθ'0 : 0 < θ' := (zero_le (a := β)).trans_lt hβ_lt_θ'
      have hIH' := ih θ' hlt' hθ'0 (hlt'.trans hθ)
      have hδ'γ : tailExp θ' < γ := tailExp_lt_of_between hβ_lt_θ' (hθeq ▸ hlt')
      have hδ'Y : lhVal (tailExp θ') < Y (ε_ θ') :=
        hIH'.lh_tail_lt.trans_le le_add_self
      exact jumpOp_ne_smaller_tail Sβ hq hIH'.data hIH'.avoid
        (noFork_of_lt_top (hlt'.trans hθ) hIH'.data hIH'.avoid)
        (hqidx.symm ▸ hδ'γ) hδ'Y hIH'.tail hIH'.lh_eq hθ'eq.symm
    have hAtom : ExactAtom (jumpOp cβ q) θ :=
      ⟨hpJ, jumpOp_hasZeroEdge Sβ.good hq, hθ'_eq_θ ▸ hθ'eq.symm, hCap⟩
    have hlhE_le : lhVal E ≤ Y E + lhVal γ := by
      have h1 := lhVal_valueIndex (asValue (jumpOp cβ q) hpJ)
      rw [hAtom.index] at h1
      exact h1 ▸ hUp_val
    have hlh_eq : lhVal E = Y E + lhVal γ := lhVal_eq_of_data_tail hE_lt_ca D hTail hlhE_le
    exact ⟨D, A, hTail, hlh_eq, hlhγ_lt_E, ⟨jumpOp cβ q, hAtom⟩⟩

/-- **Main Uniform Jump Theorem**: for ANY exact atom `c` for `ε_β` and ANY order-two
code `q` for `γ` with `β + ω^γ < φ(2, 0)`, `jumpOp c q` is an exact atom for `ε_(β + ω^γ)`. -/
theorem jumpOp_exact {c q : ℕ} {β : O} (S : ExactAtom c β) (hq : pattern 2 q)
    (hlt : β + (ω : O) ^ valueIndex (asValue q hq) < segmentTop) :
    ExactAtom (jumpOp c q) (β + (ω : O) ^ valueIndex (asValue q hq)) := by
  set γ := valueIndex (asValue q hq)
  set θ := β + (ω : O) ^ γ
  have hθ0 : 0 < θ := (opow_pos γ omega0_pos).trans_le le_add_self
  have hte : tailExp θ = γ := tailExp_eq_of_add_opow
  have hD := eps_data_below_top θ hθ0 hlt
  have nfE := noFork_of_lt_top hlt hD.data hD.avoid
  have hTail : rows 1 (X (ε_ θ)) (Y (ε_ θ) + lhVal γ) := hte ▸ hD.tail
  have hUp : canonicalValue 2 (jumpOp c q) ≤ Y (ε_ θ) + lhVal γ :=
    jumpOp_top_upper S hq hD.data hD.avoid nfE hTail
  have hCap : canonicalValue 2 (jumpOp c q) < ε_ (θ + 1) := by
    apply hUp.trans_lt
    exact (RnSigmaExactUnconditional.eps_ap (θ + 1))
      (by simpa only [Y, mul_add_one] using RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ θ)
      ((hte ▸ hD.lh_tail_lt).trans ((veblen_right_strictMono 1) (lt_add_one θ)))
  have hpJ := jumpOp_pattern S.good hq
  obtain ⟨θ', hθ'eq⟩ := epsilon_in_range (jumpOp_side_epsilon S.good hq)
  have hθ'le : θ' ≤ θ := by
    have h1 : ε_ θ' < ε_ (θ + 1) := by
      rw [show ε_ θ' = valueIndex (asValue (jumpOp c q) hpJ) from hθ'eq]
      exact (RnIndexCalibration.valueIndex_le_val (asValue (jumpOp c q) hpJ)).trans_lt hCap
    exact Order.lt_add_one_iff.1 ((veblen_right_strictMono 1).lt_iff_lt.1 h1)
  have hβ_lt_θ' : β < θ' := by
    have h1 := jumpOp_index_gt S hq
    rw [← hθ'eq] at h1
    exact (veblen_right_strictMono 1).lt_iff_lt.1 h1
  have hθ'_eq_θ : θ' = θ := by
    by_contra hne
    have hlt' : θ' < θ := lt_of_le_of_ne hθ'le hne
    have hθ'0 : 0 < θ' := (zero_le (a := β)).trans_lt hβ_lt_θ'
    have hD' := eps_data_below_top θ' hθ'0 (hlt'.trans hlt)
    have hδ'γ : tailExp θ' < γ := tailExp_lt_of_between hβ_lt_θ' hlt'
    have hδ'Y : lhVal (tailExp θ') < Y (ε_ θ') :=
      hD'.lh_tail_lt.trans_le le_add_self
    exact jumpOp_ne_smaller_tail S hq hD'.data hD'.avoid
      (noFork_of_lt_top (hlt'.trans hlt) hD'.data hD'.avoid)
      hδ'γ hδ'Y hD'.tail hD'.lh_eq hθ'eq.symm
  exact ⟨hpJ, jumpOp_hasZeroEdge S.good hq, hθ'_eq_θ ▸ hθ'eq.symm, hCap⟩

end MasterInductionAndUniformJump

/-! ## Section 5: Complete Uniform Compiler Below `φ(2, 0)` -/

section UniformCompilerBelowPhiTwoZero

/-- Iterated uniform jump: applies `jumpOp · q` `n` times to `c`. -/
def repeatJump (q : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | n + 1, c => jumpOp (repeatJump q n c) q

theorem repeatJump_exact {c q : ℕ} {β : O} (S : ExactAtom c β) (hq : pattern 2 q) (n : ℕ)
    (hlt : β + (ω : O) ^ valueIndex (asValue q hq) * (n : O) < segmentTop) :
    ExactAtom (repeatJump q n c) (β + (ω : O) ^ valueIndex (asValue q hq) * (n : O)) := by
  induction n with
  | zero => simpa only [repeatJump, Nat.cast_zero, mul_zero, add_zero] using S
  | succ k ih =>
    have hstep : β + (ω : O) ^ valueIndex (asValue q hq) * (k : O) +
        (ω : O) ^ valueIndex (asValue q hq) =
        β + (ω : O) ^ valueIndex (asValue q hq) * ((k + 1 : ℕ) : O) := by
      rw [Nat.cast_succ, mul_add_one, add_assoc]
    have hk_lt : β + (ω : O) ^ valueIndex (asValue q hq) * (k : O) < segmentTop :=
      (le_self_add.trans_eq hstep).trans_lt hlt
    exact hstep ▸ jumpOp_exact (ih hk_lt) hq (hstep.symm ▸ hlt)

/- **Uniform structural compiler** for all normalized `Code` terms below `φ(2, 0)`:
no band-by-band table, no case split on index height, only `jumpOp` for every `ε_i`. -/
mutual
  def compileAll : Code → ℕ
    | .zero => pointCode
    | .eps i => addIndex epsZeroCode i
    | .node e n r => serialAll (repeatAdd (omegaPowerCode (compileAll e)) n) (compileAll r)

  def addIndex (c : ℕ) : Code → ℕ
    | .zero => c
    | .eps j => jumpOp c (addIndex epsZeroCode j)
    | .node e n r => addIndex (repeatJump (compileAll e) n c) r
end

/-- `compileAll` agrees with `DotCompilerEpsilonAlphabet.compile (addIndex epsZeroCode)`. -/
theorem compileAll_eq_compile : ∀ t : Code, compileAll t = compile (addIndex epsZeroCode) t
  | .zero => rfl
  | .eps _ => rfl
  | .node e n r => by
    simp only [compileAll, compile, compileAll_eq_compile e, compileAll_eq_compile r]

/-- Joint correctness of `compileAll` and `addIndex` for all good `Code` terms below `φ(2, 0)`. -/
private theorem compileAll_and_addIndex_exact :
    ∀ t : Code, t.Good →
      (eval t < segmentTop →
        ∃ hc : pattern 2 (compileAll t), valueIndex (asValue (compileAll t) hc) = eval t) ∧
      (∀ c β, ExactAtom c β → β + eval t < segmentTop →
        ExactAtom (addIndex c t) (β + eval t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ => ⟨zero_pattern, zero_index⟩, fun c β S _ => ?_⟩
    simpa only [addIndex, eval, add_zero] using S
  | eps i ih =>
    intro hi
    have hspec := ih hi
    have hAtom : ∀ hlt : eval (.eps i) < segmentTop,
        ExactAtom (addIndex epsZeroCode i) (eval i) := fun hlt => by
      have hi_lt : eval i < segmentTop :=
        (right_le_veblen 1 (eval i)).trans_lt hlt
      simpa only [zero_add] using hspec.2 epsZeroCode 0 epsZero_exact (by simpa only [zero_add] using hi_lt)
    refine ⟨fun hlt => ?_, fun c β S hlt => ?_⟩
    · have hA := hAtom hlt
      exact ⟨hA.good, hA.index⟩
    · have hi_lt : eval (.eps i) < segmentTop := le_add_self.trans_lt hlt
      have hA := hAtom hi_lt
      have hfix : (ω : O) ^ ε_ (eval i) = ε_ (eval i) := omega0_opow_epsilon (eval i)
      have hJ := jumpOp_exact S hA.good (by rw [hA.index, hfix]; exact hlt)
      simpa only [addIndex, eval, hA.index, hfix] using hJ
  | node e n r ihe ihr =>
    intro hG
    obtain ⟨he, hr, hp, _, _⟩ := hG
    have hse := ihe he
    have hsr := ihr hr
    have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hp
    have hpowLe : (ω : O) ^ eval e ≤ eval (.node e n r) :=
      ((mul_one _).symm.trans_le (mul_le_mul_right h1 _)).trans le_self_add
    refine ⟨fun hlt => ?_, fun c β S hlt => ?_⟩
    · have hlt_ca : eval (.node e n r) < canonicalAnswer 2 :=
        hlt.trans RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer
      have he_lt : eval e < segmentTop :=
        (Ordinal.right_le_opow (eval e) one_lt_omega0).trans_lt (hpowLe.trans_lt hlt)
      have hr_lt : eval r < segmentTop := le_add_self.trans_lt hlt
      obtain ⟨ec, ev⟩ := hse.1 he_lt
      obtain ⟨rc, rv⟩ := hsr.1 hr_lt
      have good : (ω : O) ^ valueIndex (asValue (compileAll e) ec) < canonicalAnswer 2 := by
        rw [ev]; exact hpowLe.trans_lt hlt_ca
      have powC := (omegaPower_correct ec good).1
      have powV := omegaPower_index ec good
      have mulC := repeat_pattern powC n
      refine ⟨(serialAll_correct mulC rc).1, ?_⟩
      have eq := serialAll_index mulC rc
      rw [repeat_index powC n, powV, ev, rv] at eq
      exact eq
    · have he_lt : eval e < segmentTop :=
        (Ordinal.right_le_opow (eval e) one_lt_omega0).trans_lt
          (hpowLe.trans_lt (le_add_self.trans_lt hlt))
      obtain ⟨ec, ev⟩ := hse.1 he_lt
      have hmul_lt : β + (ω : O) ^ eval e * (n : O) < segmentTop :=
        (add_le_add le_rfl (le_self_add (b := eval r))).trans_lt hlt
      have hR1 := repeatJump_exact S ec n (ev.symm ▸ hmul_lt)
      have hR2 := hsr.2 (repeatJump (compileAll e) n c) (β + (ω : O) ^ eval e * (n : O))
        (ev ▸ hR1) (by simpa only [eval, add_assoc] using hlt)
      rw [show β + eval (.node e n r) = β + (ω : O) ^ eval e * (n : O) + eval r by
        simp only [eval, add_assoc]]
      exact hR2

/-- **Full-segment exactness below `φ(2, 0)`**: `compileAll` compiles every normalized
`Code` term below `φ(2, 0)` to an exact order-two pattern code. -/
theorem compileAll_exact : ExactBelow compileAll segmentTop :=
  fun t hg hlt => (compileAll_and_addIndex_exact t hg).1 hlt

/-- **Epsilon-alphabet exactness below `φ(2, 0)`**: `addIndex epsZeroCode` supplies an
exact order-two code for `ε_β` uniformly in every normalized `β < φ(2, 0)`. -/
theorem uniform_epsilon_alphabet : EpsilonAlphabet (addIndex epsZeroCode) segmentTop :=
  fun i hi hlt => (compileAll_and_addIndex_exact (.eps i) hi).1 hlt

/-- **Surjectivity below `φ(2, 0)`**: every ordinal `x < φ(2, 0)` is realized by a
normalized `Code` compiled uniformly via `compileAll`. -/
theorem covers_phi_two_zero {x : O} (hx : x < segmentTop) :
    ∃ t : Code, t.Good ∧ eval t = x ∧
      ∃ hc : pattern 2 (compileAll t), valueIndex (asValue (compileAll t) hc) = x := by
  obtain ⟨t, hg, he⟩ := represent_below_top x hx
  exact ⟨t, hg, he, he ▸ compileAll_exact t hg (he.symm ▸ hx)⟩

/-- **Order preservation below `φ(2, 0)`**: the syntactic comparator `less` matches the
order of canonical values of `compileAll`. -/
theorem compileAll_comparator_preserved {a b : Code} (ha : a.Good) (hb : b.Good)
    (ba : eval a < segmentTop) (bb : eval b < segmentTop) :
    less a b = true ↔ canonicalValue 2 (compileAll a) < canonicalValue 2 (compileAll b) := by
  rw [compileAll_eq_compile a, compileAll_eq_compile b]
  exact comparator_preserved (addIndex epsZeroCode) ha hb
    (alphabet_of_atoms (addIndex epsZeroCode) uniform_epsilon_alphabet a ha ba)
    (alphabet_of_atoms (addIndex epsZeroCode) uniform_epsilon_alphabet b hb bb)
    (ba.trans RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer)
    (bb.trans RnPhiTwoZero.veblen_two_zero_lt_canonicalAnswer)

end UniformCompilerBelowPhiTwoZero

#print axioms tail_shift_iso
#print axioms finiteStrip_step_ord
#print axioms reach_of_kappa_reach
#print axioms jumpOp_pattern
#print axioms jumpOp_exact
#print axioms eps_data_below_top
#print axioms compileAll_exact
#print axioms uniform_epsilon_alphabet
#print axioms covers_phi_two_zero
#print axioms compileAll_comparator_preserved

end LogicUnity.CrossRepo.CompilerUniformJump
