import LogicUnity.CrossRepo.RnNodeFaithful

/-!
# The normalized node encoder on the serial, `A_n` and shared-root sources

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-FAITHFUL-draft.md`.

On each of the three source families the normal form `N` lays out to exactly the old
original code (rows one and two agree point by point), so the value of `E` is the known
calibrated value:

* `E_source_value`: serial sources `source ms n` ↦ `V(|ms|, n)` (A-R1040);
* `E_aSource_value`: `aSource n` (a root over one unit and `n` leaves, rank `ε₀·ωⁿ`) ↦
  `A(n)` (A-R1045);
* `E_rooted_value`: shared-root sources `rootedSource ms n`, `|ms| ≥ 2` ↦ `W(|ms|, n)`
  (A-R1054).
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulFragment

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnCompositionalSource (units source unitKids units_singleton
  source_value keyValue keyValue_lt_iff)
open LogicUnity.CrossRepo.RnCrossBlockSource (rootedSource rootedSource_value rootedKeyValue
  rootedKeyValue_lt_iff rootedKeyValue_power)

/-! ### Normal forms of the sources -/

/-- `k` normalized serial blocks: a root over a bare unit pair, `k` times. -/
def blocks : ℕ → U
  | 0 => .nil
  | k + 1 => .child (blocks k) (.unit .nil .nil)

/-- The `A_n` source: one root over a `pEp` unit followed by `n` leaves (rank `ε₀·ωⁿ`). -/
def aSource (n : ℕ) : U := .child .nil (U.rep n (.unit .nil (.child .nil .nil)) .nil)

theorem epsB_wrap_unitKids : ∀ m : ℕ, epsB (RnUnitWrapping.wrap m unitKids) = true
  | 0 => rfl
  | m + 1 => by simpa [RnUnitWrapping.wrap, epsB] using epsB_wrap_unitKids m

theorem strip_wrap_unitKids : ∀ m : ℕ, strip (RnUnitWrapping.wrap m unitKids) = .unit .nil .nil
  | 0 => rfl
  | m + 1 => by
    rw [RnUnitWrapping.wrap, strip, epsB_wrap_unitKids m, if_pos rfl, strip_wrap_unitKids m]

theorem N_units : ∀ ms : List ℕ, N (units ms) = blocks ms.length
  | [] => rfl
  | m :: ms => by
    show U.child (N (units ms)) (strip (RnUnitWrapping.wrap m unitKids)) = _
    rw [N_units ms, strip_wrap_unitKids]; rfl

theorem N_rep (x : U) : ∀ n : ℕ, N (U.rep n x .nil) = U.rep n (N x) .nil
  | 0 => rfl
  | n + 1 => by
    show U.child (N (U.rep n x .nil)) (strip .nil) = _
    rw [N_rep x n]; rfl

theorem N_source (ms : List ℕ) (n : ℕ) :
    N (source ms n) = U.rep n (blocks ms.length) .nil := by
  rw [source, N_rep, N_units]

theorem N_rootedSource {ms : List ℕ} (hms : 2 ≤ ms.length) (n : ℕ) :
    N (rootedSource ms n) = U.rep n (.child .nil (blocks ms.length)) .nil := by
  rw [rootedSource, N_rep]
  congr 1
  match ms, hms with
  | m :: m' :: ms', _ =>
    show U.child .nil (strip (U.child (U.child (units ms') (RnUnitWrapping.wrap m' unitKids))
      (RnUnitWrapping.wrap m unitKids))) = _
    rw [strip_eq_N_of_child_child, ← N_units (m :: m' :: ms')]
    rfl

theorem strip_rep_unit : ∀ n : ℕ,
    strip (U.rep n (.unit .nil (.child .nil .nil)) .nil) = U.rep n (.unit .nil .nil) .nil
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show strip (U.child (U.child (U.rep n _ .nil) .nil) .nil) = _
    rw [strip_eq_N_of_child_child]
    show U.child (N (U.rep (n + 1) (.unit .nil (.child .nil .nil)) .nil)) (strip .nil) = _
    rw [N_rep]; rfl

theorem N_aSource (n : ℕ) : N (aSource n) = .child .nil (U.rep n (.unit .nil .nil) .nil) := by
  show U.child .nil (strip _) = _
  rw [strip_rep_unit]

/-- **Wrappers are invisible to the normal form.** -/
theorem N_wrap_pEp : ∀ m : ℕ, N (RnUnitWrapping.wrap m pEp) = N pEp
  | 0 => rfl
  | m + 1 => by
    have he : ∀ m, epsB (RnUnitWrapping.wrap m pEp) = true := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simpa [RnUnitWrapping.wrap, epsB] using ih
    have hs : ∀ m, strip (RnUnitWrapping.wrap m pEp) = .unit .nil .nil := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [RnUnitWrapping.wrap, strip, he m, if_pos rfl, ih]
    show U.child (N .nil) (strip (RnUnitWrapping.wrap m pEp)) = _
    rw [hs m]; rfl

theorem E_wrap_pEp (m : ℕ) : E (RnUnitWrapping.wrap m pEp) = E pEp := by
  rw [E, E, N_wrap_pEp]

/-! ### Layouts -/

def blk : Lay := [(2, .node), (1, .src), (0, .tgt)]

theorem lay_blocks_succ (k : ℕ) : lay (blocks (k + 1)) = lay (blocks k) ++ blk := by
  simp [blocks, lay, blk]

theorem lay_blocks_length : ∀ k : ℕ, (lay (blocks k)).length = 3 * k
  | 0 => rfl
  | k + 1 => by rw [lay_blocks_succ, List.length_append, lay_blocks_length k]; simp [blk]; ring

theorem lay_rep (x : U) : ∀ n : ℕ,
    lay (U.rep n x .nil) = lay x ++ List.replicate n ((0 : ℕ), RnNodeEncoder.K.node)
  | 0 => by simp [U.rep]
  | n + 1 => by
    simp only [U.rep, lay, lay_rep x n, List.length_nil,
      List.replicate_succ', List.append_assoc]

theorem sp_replicate : ∀ (n i : ℕ), sp (List.replicate n ((0 : ℕ), RnNodeEncoder.K.node)) i = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => sp_replicate n i

theorem kd_replicate : ∀ (n i : ℕ), kd (List.replicate n ((0 : ℕ), RnNodeEncoder.K.node)) i = .node
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => kd_replicate n i

theorem sp_kd_blocks : ∀ (k : ℕ) (T : Lay) (i : ℕ), i < 3 * k →
    sp (lay (blocks k) ++ T) i = 2 - i % 3 ∧ (kd (lay (blocks k) ++ T) i = .src ↔ i % 3 = 1)
  | 0, _, _, h => by omega
  | k + 1, T, i, h => by
    rw [lay_blocks_succ, List.append_assoc]
    rcases Nat.lt_or_ge i (3 * k) with h' | h'
    · exact sp_kd_blocks k (blk ++ T) i h'
    · have hl := lay_blocks_length k
      rw [sp_append_right (by omega), kd_append_right (by omega), hl]
      rcases (show i - 3 * k = 0 ∨ i - 3 * k = 1 ∨ i - 3 * k = 2 by omega) with e | e | e <;>
        rw [e] <;> simp [blk, sp, kd] <;> omega

theorem sp_kd_tail (k : ℕ) (T : Lay) (i : ℕ) (h : 3 * k ≤ i) :
    sp (lay (blocks k) ++ T) i = sp T (i - 3 * k) ∧ kd (lay (blocks k) ++ T) i = kd T (i - 3 * k) := by
  have hl := lay_blocks_length k
  rw [sp_append_right (by omega), kd_append_right (by omega), hl]
  exact ⟨rfl, rfl⟩

/-! ### Equal relations give equal values -/

theorem value_eq_of_rel {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d) (hs : size c = size d)
    (h : ∀ r, (r = 1 ∨ r = 2) → ∀ i < size c, ∀ j < size c, (rel c r i j ↔ rel d r i j)) :
    Proofs.N61.canonicalValue 2 c = Proofs.N61.canonicalValue 2 d := by
  have hR := RnWilken313.presents_rows
  refine le_antisymm (RnNodeEncoderCompare.value_le_of_codeCovers' hR hc hd ?_)
    (RnNodeEncoderCompare.value_le_of_codeCovers' hR hd hc ?_)
  · exact codeCovers_of id (fun i hi => hs ▸ hi) (fun _ _ h _ => h)
      (fun r hr i hi j hj hr' => (h r hr i hi j hj).1 hr')
  · exact codeCovers_of id (fun i hi => hs.symm ▸ hi) (fun _ _ h _ => h)
      (fun r hr i hi j hj hr' => (h r hr i (hs ▸ hi) j (hs ▸ hj)).2 hr')

/-! ### Serial sources -/

theorem serial_rel (k n : ℕ) {r i j : ℕ} (hr : r = 1 ∨ r = 2)
    (hi : i < 3 * k + n) (hj : j < 3 * k + n) :
    rel (layCode (lay (U.rep n (blocks k) .nil))) r i j ↔
      rel (RnCompositionalCode.serialCode k n) r i j := by
  have hlen : (lay (U.rep n (blocks k) .nil)).length = 3 * k + n := by
    rw [lay_rep, List.length_append, lay_blocks_length, List.length_replicate]
  have key : ∀ i, (i < 3 * k → sp (lay (U.rep n (blocks k) .nil)) i = 2 - i % 3 ∧
      (kd (lay (U.rep n (blocks k) .nil)) i = .src ↔ i % 3 = 1)) ∧
      (3 * k ≤ i → sp (lay (U.rep n (blocks k) .nil)) i = 0 ∧
      kd (lay (U.rep n (blocks k) .nil)) i ≠ .src) := by
    intro i
    rw [lay_rep]
    refine ⟨sp_kd_blocks k _ i, fun h => ?_⟩
    rw [(sp_kd_tail k _ i h).1, (sp_kd_tail k _ i h).2, sp_replicate, kd_replicate]
    exact ⟨rfl, by simp⟩
  rcases hr with rfl | rfl
  · rw [layCode_one (hlen ▸ hi) (hlen ▸ hj), RnCompositionalCode.serialCode_first hi hj]
    unfold R1 RnCompositionalCode.first
    rcases Nat.lt_or_ge i (3 * k) with h | h
    · rw [((key i).1 h).1]; omega
    · rw [((key i).2 h).1]; omega
  · rw [layCode_two (hlen ▸ hi) (hlen ▸ hj), RnCompositionalCode.serialCode_second hi hj]
    unfold R2 RnCompositionalCode.second
    rcases Nat.lt_or_ge i (3 * k) with h | h
    · rw [((key i).1 h).2]; omega
    · have := ((key i).2 h).2
      constructor
      · rintro (e | ⟨hs, -⟩)
        · exact Or.inl e
        · exact absurd hs this
      · rintro (e | ⟨h1, -, -, h4⟩)
        · exact Or.inl e
        · omega

/-- **Serial sources: the normalized node value is `V(k,n)`.** -/
theorem E_source_value {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) :
    Proofs.N61.canonicalValue 2 (E (source ms n)) =
      RnCompositionalCode.value ms.length n := by
  have hk : 0 < ms.length := List.length_pos_iff.mpr hms
  have hlen : (lay (U.rep n (blocks ms.length) .nil)).length = 3 * ms.length + n := by
    rw [lay_rep, List.length_append, lay_blocks_length, List.length_replicate]
  rw [E, N_source, nodeCode, RnCompositionalCode.value]
  refine value_eq_of_rel (layCode_pattern (lay_wf _) (by omega))
    (RnCompositionalCode.serialCode_pattern (by omega)) ?_ ?_
  · rw [layCode_size, hlen, RnCompositionalCode.serialCode_size]
  · intro r hr i hi j hj
    rw [layCode_size, hlen] at hi hj
    exact serial_rel _ n hr hi hj

/-! ### Shared-root sources -/

/-- **Shared-root sources: the normalized node value is `W(k,n)`.** -/
theorem E_rooted_value {ms : List ℕ} (hms : 2 ≤ ms.length) (n : ℕ) :
    Proofs.N61.canonicalValue 2 (E (rootedSource ms n)) =
      RnSharedRootCode.value ms.length n := by
  set k := ms.length
  set L := lay (U.rep n (.child .nil (blocks k)) .nil) with hL
  have hL' : L = ((3 * k : ℕ), RnNodeEncoder.K.node) ::
      (lay (blocks k) ++ List.replicate n ((0 : ℕ), RnNodeEncoder.K.node)) := by
    rw [hL, lay_rep]; simp [lay, lay_blocks_length]
  have hlen : L.length = 3 * k + 1 + n := by
    rw [hL']; simp [lay_blocks_length]; ring
  have key : ∀ i, (i < 3 * k → sp L (i + 1) = 2 - i % 3 ∧ (kd L (i + 1) = .src ↔ i % 3 = 1)) ∧
      (3 * k ≤ i → sp L (i + 1) = 0 ∧ kd L (i + 1) ≠ .src) := by
    intro i
    rw [hL', sp_cons_succ, kd_cons_succ]
    refine ⟨sp_kd_blocks k _ i, fun h => ?_⟩
    rw [(sp_kd_tail k _ i h).1, (sp_kd_tail k _ i h).2, sp_replicate, kd_replicate]
    exact ⟨rfl, by simp⟩
  have h0 : sp L 0 = 3 * k ∧ kd L 0 = .node := by rw [hL']; exact ⟨rfl, rfl⟩
  rw [E, N_rootedSource hms, nodeCode, RnSharedRootCode.value]
  refine value_eq_of_rel (layCode_pattern (lay_wf _) (by rw [← hL]; omega))
    (RnSharedRootCode.sharedCode_pattern k n) ?_ ?_
  · rw [layCode_size, ← hL, hlen, RnSharedRootCode.sharedCode_size]
  · intro r hr i hi j hj
    rw [layCode_size, ← hL, hlen] at hi hj
    rcases hr with rfl | rfl
    · rw [layCode_one (hlen ▸ hi) (hlen ▸ hj), RnSharedRootCode.sharedCode_first hi hj]
      unfold R1 RnSharedRootCode.first
      rcases i with _ | i
      · rw [h0.1]; omega
      · rcases Nat.lt_or_ge i (3 * k) with h | h
        · rw [((key i).1 h).1]; omega
        · rw [((key i).2 h).1]; omega
    · rw [layCode_two (hlen ▸ hi) (hlen ▸ hj), RnSharedRootCode.sharedCode_second hi hj]
      unfold R2 RnSharedRootCode.second
      rcases i with _ | i
      · rw [h0.2]; simp
      · rcases Nat.lt_or_ge i (3 * k) with h | h
        · rw [((key i).1 h).2]; omega
        · have := ((key i).2 h).2
          constructor
          · rintro (e | ⟨hs, -⟩)
            · exact Or.inl e
            · exact absurd hs this
          · rintro (e | ⟨-, h2, h3⟩)
            · exact Or.inl e
            · omega

/-! ### The `A_n` sources -/

theorem anCode_value (n : ℕ) :
    Proofs.N61.canonicalValue 2 (RnAnFamily.anCode n) = RnAnFamily.val n := by
  have hR := RnWilken313.presents_rows
  have h1 := RnAnFamily.an_valueIs hR n
  have h2 := RnCodedMinima.codeValue_valueIs hR (RnAnFamily.anCode_pattern n)
  rw [← RnCodedMinima.codeValue_eq_canonical hR (RnAnFamily.anCode_pattern n)]
  exact h2.unique h1

/-- **`A_n` sources: the normalized node value is `A(n)`.** -/
theorem E_aSource_value (n : ℕ) :
    Proofs.N61.canonicalValue 2 (E (aSource n)) = RnAnFamily.val n := by
  set L := lay (.child .nil (U.rep n (.unit .nil .nil) .nil)) with hL
  have hL' : L = ((n + 2 : ℕ), RnNodeEncoder.K.node) :: ((1 : ℕ), RnNodeEncoder.K.src) :: ((0 : ℕ), RnNodeEncoder.K.tgt) ::
      List.replicate n ((0 : ℕ), RnNodeEncoder.K.node) := by
    rw [hL]; simp only [lay, lay_rep]; simp
  have hlen : L.length = n + 3 := by rw [hL']; simp
  have hsp : ∀ i, sp L (i + 3) = 0 ∧ kd L (i + 3) = .node := by
    intro i; rw [hL']; exact ⟨sp_replicate n i, kd_replicate n i⟩
  rw [E, N_aSource, nodeCode, ← anCode_value]
  refine value_eq_of_rel (layCode_pattern (lay_wf _) (by rw [← hL]; omega))
    (RnAnFamily.anCode_pattern n) ?_ ?_
  · rw [layCode_size, ← hL, hlen, RnAnFamily.anCode_size]
  · intro r hr i hi j hj
    rw [layCode_size, ← hL, hlen] at hi hj
    rcases hr with rfl | rfl
    · rw [layCode_one (hlen ▸ hi) (hlen ▸ hj), RnAnFamily.anCode_first hi hj]
      unfold R1 RnAnFamily.first
      rw [← hL]
      match i, hsp with
      | 0, _ =>
        rw [hL']
        show 0 ≤ j ∧ j ≤ 0 + (n + 2) ↔ _
        omega
      | 1, _ =>
        rw [hL']
        show 1 ≤ j ∧ j ≤ 1 + 1 ↔ _
        omega
      | 2, _ =>
        rw [hL']
        show 2 ≤ j ∧ j ≤ 2 + 0 ↔ _
        omega
      | i + 3, hsp => rw [(hsp i).1]; omega
    · rw [layCode_two (hlen ▸ hi) (hlen ▸ hj), RnAnFamily.anCode_second hi hj]
      unfold R2 RnAnFamily.second
      rw [← hL]
      match i, hsp with
      | 0, _ => rw [hL']; simp
      | 1, _ => rw [hL']; simp
      | 2, _ => rw [hL']; simp
      | i + 3, hsp => rw [(hsp i).2]; simp

end LogicUnity.CrossRepo.RnNodeFaithfulFragment

#print axioms LogicUnity.CrossRepo.RnNodeFaithfulFragment.E_source_value
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulFragment.E_rooted_value
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulFragment.E_aSource_value
