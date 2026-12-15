import LogicUnity.CrossRepo.RnNodeEncoder
import LogicUnity.CrossRepo.RnLimitIterationSource
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon

/-!
# The node encoder against the existing normalising encoders

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-ENCODER-draft.md`.

The existing encoders normalise wrappers and limit leaves away. Here the existing code of
a term is shown to cover into its node code, so it is a (normalised) sub-pattern of the
node code, and its original value is at most the node-code value.

* `node_map_count` — the node map: `lay x` has one point per child node and two per unit.
* `sibling_covers_node` — B(j): `siblingCode j` (the code of the retained-forest iteration
  `repeated 0 j`, rank `ε_j`) covers into `nodeCode (repeated 0 j)`; it is carried by the
  outer wrapper, the last unit's pair and `j` later points under that unit's source.
* `serial_covers_node` — the serial code `serialCode |ms| n` covers into
  `nodeCode (source ms n)`, for every wrapper list `ms`.
* `sibling_value_le_node`, `serial_value_le_node` — the old original values are at most
  the node-code values, in every pure-R₂ presentation.
-/

namespace LogicUnity.CrossRepo.RnNodeEncoderCompare

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder

/-! ### The node map -/

/-- Number of child nodes. -/
def nc : U → ℕ
  | .nil => 0
  | .child i c => nc i + 1 + nc c
  | .unit i l => nc i + nc l

/-- The node map: one point per child node, two (a row-two pair) per unit node. -/
theorem node_map_count : ∀ x : U, (lay x).length = nc x + 2 * nu x
  | .nil => rfl
  | .child i c => by
    simp only [lay, List.length_append, List.length_cons, nc, nu, node_map_count i,
      node_map_count c]; ring
  | .unit i l => by
    simp only [lay, List.length_append, List.length_cons, nc, nu, node_map_count i,
      node_map_count l]; ring

/-! ### Coverings of a code into a layout -/

/-- A strictly increasing map of the points of an original code into a layout that carries
rows one and two forward. -/
structure CCov (c : ℕ) (M : Lay) (g : ℕ → ℕ) : Prop where
  lt : ∀ i < size c, g i < M.length
  mono : ∀ i j, i < j → j < size c → g i < g j
  one : ∀ i < size c, ∀ j < size c, rel c 1 i j → R1 M (g i) (g j)
  two : ∀ i < size c, ∀ j < size c, rel c 2 i j → R2 M (g i) (g j)

theorem CCov.codeCovers {c : ℕ} {M : Lay} {g : ℕ → ℕ} (h : CCov c M g) :
    CodeCovers c (layCode M) := by
  refine codeCovers_of g ?_ h.mono ?_
  · intro i hi; rw [layCode_size]; exact h.lt i hi
  · intro r hr i hi j hj hij
    have gi := h.lt i hi
    have gj := h.lt j hj
    rcases hr with rfl | rfl
    · rw [layCode_one gi gj]; exact h.one i hi j hj hij
    · rw [layCode_two gi gj]; exact h.two i hi j hj hij

theorem CCov.comp {c : ℕ} {L M : Lay} {g h : ℕ → ℕ} (hg : CCov c L g) (hh : LCov L M h) :
    CCov c M (h ∘ g) := by
  refine ⟨fun i hi => hh.lt _ (hg.lt i hi), fun i j hij hj =>
    hh.mono _ _ (hg.mono i j hij hj) (hg.lt j hj), ?_, ?_⟩
  · intro i hi j hj hij
    have h1 := hg.one i hi j hj hij
    have gj := hg.lt j hj
    refine ⟨?_, hh.r1 _ _ gj h1.1 h1.2⟩
    rcases h1.1.lt_or_eq with h' | h'
    · exact (hh.mono _ _ h' gj).le
    · exact (congrArg h h').le
  · intro i hi j hj hij
    have gi := hg.lt i hi
    rcases hg.two i hi j hj hij with h' | ⟨hs, h'⟩
    · exact Or.inl (congrArg h h')
    · refine Or.inr ⟨(hh.kind _ gi).trans hs, ?_⟩
      simp only [Function.comp, h', hh.succ _ gi hs]

theorem value_le_of_codeCovers' {rows : Rows} (hR : presents (· ≤ 2) false rows) {c d : ℕ}
    (hc : pattern 2 c) (hd : pattern 2 d) (h : CodeCovers c d) :
    Proofs.N61.canonicalValue 2 c ≤ Proofs.N61.canonicalValue 2 d := by
  have vs : ∀ {e}, pattern 2 e → valueIs rows 2 e (Proofs.N61.canonicalValue 2 e) := by
    intro e he
    rw [← RnCodedMinima.codeValue_eq_canonical hR he]
    exact RnCodedMinima.codeValue_valueIs hR he
  exact value_le_of_codeCovers hc.1 h (vs hc) (vs hd)

/-! ### B(j): retained-forest unit iteration -/

open LogicUnity.CrossRepo.RnLimitRowCode (siblingCode siblingCode_size siblingCode_first
  siblingCode_second siblingCode_pattern leaves)
open LogicUnity.CrossRepo.RnLimitIterationSource (repeated enclose)

theorem lay_repUnit_length (n : ℕ) : (lay (U.repUnit n .nil (leaves 1))).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [U.repUnit, lay, List.length_cons, List.length_append, ih]
    simp [leaves, U.rep, lay]; omega

/-- The layout of B(j): two wrappers, then the last unit's pair, its retained init and its
leaf. -/
theorem lay_repeated (j : ℕ) :
    ∃ R : Lay, R.length = 3 * j + 1 ∧
      lay (repeated 0 j) = (R.length + 2 + 1, .node) :: (R.length + 2, .node) ::
        (R.length + 1, .src) :: (0, .tgt) :: R := by
  refine ⟨lay (U.repUnit j .nil (leaves 1)) ++ lay (leaves 1), ?_, ?_⟩
  · rw [List.length_append, lay_repUnit_length]; simp [leaves, U.rep, lay]
  · simp only [repeated, enclose, U.repUnit, lay, List.nil_append, List.length_cons]

/-- **B(j)'s sibling code covers into its node code.** -/
theorem sibling_ccov (j : ℕ) :
    ∃ g, CCov (siblingCode j) (lay (repeated 0 j)) g := by
  obtain ⟨R, hR, he⟩ := lay_repeated j
  rw [he]
  refine ⟨fun i => if i = 0 then 0 else i + 1, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [siblingCode_size] at hi; simp only [List.length_cons]; split_ifs <;> omega
  · intro i k hik hk; split_ifs <;> omega
  · intro i hi k hk h
    rw [siblingCode_size] at hi hk
    rw [siblingCode_first hi hk] at h
    obtain ⟨h1, h2⟩ := h
    rcases h2 with rfl | h2
    · exact ⟨le_rfl, by omega⟩
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · refine ⟨by split_ifs <;> omega, ?_⟩
        simp only [if_true, sp_cons_zero]; split_ifs <;> omega
      · refine ⟨by split_ifs <;> omega, ?_⟩
        simp only [one_ne_zero, if_false, show (1 : ℕ) + 1 = 0 + 1 + 1 from rfl,
          sp_cons_succ, sp_cons_zero]
        split_ifs <;> omega
  · intro i hi k hk h
    rw [siblingCode_size] at hi hk
    rw [siblingCode_second hi hk] at h
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩

theorem sibling_covers_node (j : ℕ) : CodeCovers (siblingCode j) (nodeCode (repeated 0 j)) := by
  obtain ⟨g, hg⟩ := sibling_ccov j
  exact hg.codeCovers

theorem repeated_ne_nil (j : ℕ) : repeated 0 j ≠ .nil := by
  simp [repeated, enclose]

/-- The B(j) value is at most the node-code value. -/
theorem sibling_value_le_node {rows : Rows} (hR : presents (· ≤ 2) false rows) (j : ℕ) :
    RnLimitRowCode.value j ≤ Proofs.N61.canonicalValue 2 (nodeCode (repeated 0 j)) :=
  value_le_of_codeCovers' hR (siblingCode_pattern j) (nodeCode_pattern (repeated_ne_nil j))
    (sibling_covers_node j)

/-! ### The serial family -/

open LogicUnity.CrossRepo.RnCompositionalSource (units snocUnit source unitKids)
open LogicUnity.CrossRepo.RnCompositionalCode (serialCode serialCode_size serialCode_first
  serialCode_second serialCode_pattern)

/-- One serial unit block: root, pair source, pair target. -/
def blk : Lay := [(2, .node), (1, .src), (0, .tgt)]

/-- `k` serial blocks. -/
def Bl : ℕ → Lay
  | 0 => []
  | k + 1 => Bl k ++ blk

theorem blk_wf : WF blk := (WF.nil.pairs).node

theorem Bl_wf : ∀ k, WF (Bl k)
  | 0 => WF.nil
  | k + 1 => (Bl_wf k).append blk_wf

theorem Bl_length : ∀ k, (Bl k).length = 3 * k
  | 0 => rfl
  | k + 1 => by simp [Bl, Bl_length k, blk]; ring

theorem Bl_entry : ∀ k i, i < 3 * k →
    sp (Bl k) i = 2 - i % 3 ∧
      kd (Bl k) i = (if i % 3 = 1 then .src else if i % 3 = 2 then .tgt else .node)
  | 0, i, h => by omega
  | k + 1, i, h => by
    rcases Nat.lt_or_ge i (3 * k) with h1 | h1
    · have hl : i < (Bl k).length := by rw [Bl_length]; exact h1
      simp only [Bl, sp_append_left hl, kd_append_left hl]
      exact Bl_entry k i h1
    · have hl : (Bl k).length ≤ i := by rw [Bl_length]; exact h1
      simp only [Bl, sp_append_right hl, kd_append_right hl, Bl_length]
      have h3 : i % 3 = i - 3 * k := by omega
      rcases (show i - 3 * k = 0 ∨ i - 3 * k = 1 ∨ i - 3 * k = 2 by omega) with h2 | h2 | h2
      all_goals rw [h3, h2]; exact ⟨rfl, rfl⟩

/-- The leaf tail. -/
def tail (n : ℕ) : Lay := List.replicate n (0, .node)

theorem tail_wf (n : ℕ) : WF (tail n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp only [tail, List.length_replicate] at hi ⊢
    simp [sp, hi]
  · intro i j hij hj hjl
    simp only [tail, List.length_replicate] at hjl
    have hi : i < n := by omega
    simp only [tail, sp] at hj ⊢; simp at hj ⊢; omega
  · intro i hi hs
    simp only [tail, List.length_replicate] at hi
    simp [tail, kd, hi] at hs

theorem serial_layout_ccov (k n : ℕ) :
    CCov (serialCode k n) (Bl k ++ tail n) id := by
  have hlen : (Bl k).length = 3 * k := Bl_length k
  have entry : ∀ i < 3 * k + n,
      sp (Bl k ++ tail n) i = (if i < 3 * k then 2 - i % 3 else 0) ∧
      kd (Bl k ++ tail n) i = (if i < 3 * k then
        (if i % 3 = 1 then .src else if i % 3 = 2 then .tgt else .node) else .node) := by
    intro i hi
    rcases Nat.lt_or_ge i (3 * k) with h1 | h1
    · rw [sp_append_left (by omega), kd_append_left (by omega), if_pos h1, if_pos h1]
      exact Bl_entry k i h1
    · rw [sp_append_right (by omega), kd_append_right (by omega), if_neg (by omega),
        if_neg (by omega)]
      simp [tail, sp, kd, show i - (Bl k).length < n by omega]
  refine ⟨?_, fun i j h _ => h, ?_, ?_⟩
  · intro i hi; rw [serialCode_size] at hi
    simp only [id, List.length_append, hlen, tail, List.length_replicate]; omega
  · intro i hi j hj h
    rw [serialCode_size] at hi hj
    rw [serialCode_first hi hj] at h
    obtain ⟨hs, -⟩ := entry i hi
    refine ⟨h.1, ?_⟩
    simp only [id, hs]
    unfold RnCompositionalCode.first at h
    split_ifs <;> omega
  · intro i hi j hj h
    rw [serialCode_size] at hi hj
    rw [serialCode_second hi hj] at h
    obtain ⟨-, hk⟩ := entry i hi
    unfold RnCompositionalCode.second at h
    rcases h with rfl | ⟨h1, h2, h3, h4⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, by simp only [id]; omega⟩
      simp only [id, hk, if_pos (show i < 3 * k by omega), if_pos h2]

/-- The node map of one wrapper: a new root above a layout whose own root reaches all. -/
theorem LCov.wrap {a : ℕ} {A X : Lay} {g : ℕ → ℕ} (c : LCov ((a, .node) :: A) X g) :
    LCov ((a, .node) :: A) ((X.length, .node) :: X)
      (fun i => if i = 0 then 0 else g i + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; have := c.lt i hi; simp only [List.length_cons]; split_ifs <;> omega
  · intro i j hij hj
    have := c.mono i j hij hj
    split_ifs <;> omega
  · intro i j hj hij hji
    have gj := c.lt j hj
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [if_true, sp_cons_zero]; split_ifs <;> omega
    · have := c.r1 i j hj hij hji
      simp only [if_neg hi.ne', if_neg (show j ≠ 0 by omega), sp_cons_succ]
      omega
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · simp only [if_neg hi0.ne', kd_cons_succ]; exact c.kind i hi
  · intro i hi hs
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp at hs
    · simp only [if_neg hi0.ne', if_neg (show i + 1 ≠ 0 by omega), c.succ i hi hs]

theorem blk_cov_unitKids : ∃ g, LCov blk (lay unitKids) g :=
  ⟨_, (LCov.pair (LCov.nil [(0, .node)] id)).node⟩

theorem blk_cov_wrap : ∀ m : ℕ, ∃ g, LCov blk (lay (RnUnitWrapping.wrap m unitKids)) g
  | 0 => blk_cov_unitKids
  | m + 1 => by
    obtain ⟨g, hg⟩ := blk_cov_wrap m
    exact ⟨_, LCov.wrap (A := [(1, .src), (0, .tgt)]) hg⟩

theorem Bl_cov_units : ∀ ms : List ℕ, ∃ g, LCov (Bl ms.length) (lay (units ms)) g
  | [] => ⟨id, LCov.nil _ _⟩
  | m :: ms => by
    obtain ⟨g, hg⟩ := Bl_cov_units ms
    obtain ⟨h, hh⟩ := blk_cov_wrap m
    exact ⟨_, LCov.append (Bl_wf _) hg (LCov.wrap (A := [(1, .src), (0, .tgt)]) hh)⟩

theorem lay_rep (x : U) : ∀ n : ℕ, lay (U.rep n x .nil) = lay x ++ tail n
  | 0 => by simp [U.rep, tail]
  | n + 1 => by
    simp only [U.rep, lay, lay_rep x n, tail, List.replicate_succ', List.append_assoc]
    rfl

/-- **The serial code covers into the node code** of every serial source. -/
theorem serial_covers_node (ms : List ℕ) (n : ℕ) :
    CodeCovers (serialCode ms.length n) (nodeCode (source ms n)) := by
  obtain ⟨g, hg⟩ := Bl_cov_units ms
  have hc := (serial_layout_ccov ms.length n).comp
    (LCov.append (Bl_wf _) hg (LCov.refl (tail n)))
  unfold nodeCode source
  rw [lay_rep]
  exact hc.codeCovers

theorem source_ne_nil {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) : source ms n ≠ .nil := by
  intro h
  have := congrArg (fun x => (lay x).length) h
  simp only [source, lay_rep, List.length_append, lay] at this
  obtain ⟨m, ms', rfl⟩ := List.exists_cons_of_ne_nil hms
  simp [units, snocUnit, lay] at this

/-- The serial value is at most the node-code value. -/
theorem serial_value_le_node {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) :
    RnCompositionalCode.value ms.length n ≤
      Proofs.N61.canonicalValue 2 (nodeCode (source ms n)) :=
  value_le_of_codeCovers' hR
    (serialCode_pattern (by have := List.length_pos_iff.mpr hms; omega))
    (nodeCode_pattern (source_ne_nil hms n)) (serial_covers_node ms n)

/-! ### The shared-root family -/

open LogicUnity.CrossRepo.RnCrossBlockSource (rootedSource)
open LogicUnity.CrossRepo.RnSharedRootCode (sharedCode sharedCode_size sharedCode_first
  sharedCode_second sharedCode_pattern)

/-- One common root over `k` serial blocks, then the leaf tail. -/
def SH (k n : ℕ) : Lay := ((Bl k).length, .node) :: Bl k ++ tail n

theorem shared_layout_ccov (k n : ℕ) : CCov (sharedCode k n) (SH k n) id := by
  have hlen : (Bl k).length = 3 * k := Bl_length k
  have entry : ∀ i < 3 * k + 1 + n,
      sp (SH k n) i = (if i = 0 then 3 * k else if i ≤ 3 * k then 2 - (i - 1) % 3 else 0) ∧
      kd (SH k n) i = (if i = 0 then .node else if i ≤ 3 * k then
        (if (i - 1) % 3 = 1 then .src else if (i - 1) % 3 = 2 then .tgt else .node)
        else .node) := by
    intro i hi
    rcases i with _ | i
    · simp [SH, sp, kd, hlen]
    · simp only [SH, List.cons_append, sp_cons_succ, kd_cons_succ, Nat.add_one_ne_zero,
        if_false, Nat.add_sub_cancel]
      rcases Nat.lt_or_ge i (3 * k) with h1 | h1
      · rw [sp_append_left (by omega), kd_append_left (by omega), if_pos (by omega),
          if_pos (by omega)]
        exact Bl_entry k i h1
      · rw [sp_append_right (by omega), kd_append_right (by omega), if_neg (by omega),
          if_neg (by omega)]
        simp [tail, sp, kd, show i - (Bl k).length < n by omega]
  refine ⟨?_, fun i j h _ => h, ?_, ?_⟩
  · intro i hi; rw [sharedCode_size] at hi
    simp only [id, SH, List.cons_append, List.length_cons, List.length_append, hlen, tail,
      List.length_replicate]; omega
  · intro i hi j hj h
    rw [sharedCode_size] at hi hj
    rw [sharedCode_first hi hj] at h
    obtain ⟨hs, -⟩ := entry i hi
    refine ⟨h.1, ?_⟩
    simp only [id, hs]
    unfold RnSharedRootCode.first at h
    split_ifs <;> omega
  · intro i hi j hj h
    rw [sharedCode_size] at hi hj
    rw [sharedCode_second hi hj] at h
    obtain ⟨-, hk⟩ := entry i hi
    unfold RnSharedRootCode.second at h
    rcases h with rfl | ⟨h2, h3, h4⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, by simp only [id]; omega⟩
      simp only [id, hk, if_neg (show i ≠ 0 by omega), if_pos (show i ≤ 3 * k by omega),
        if_pos (show (i - 1) % 3 = 1 by omega)]

theorem lay_rooted (ms : List ℕ) (n : ℕ) :
    lay (rootedSource ms n) = ((lay (units ms)).length, .node) :: lay (units ms) ++ tail n := by
  rw [rootedSource, lay_rep]; rfl

/-- **The shared-root code covers into the node code** of every rooted source. -/
theorem shared_covers_node (ms : List ℕ) (n : ℕ) :
    CodeCovers (sharedCode ms.length n) (nodeCode (rootedSource ms n)) := by
  obtain ⟨g, hg⟩ := Bl_cov_units ms
  have hc := (shared_layout_ccov ms.length n).comp
    (LCov.append (Bl_wf _).node hg.node (LCov.refl (tail n)))
  unfold nodeCode
  rw [lay_rooted]
  exact hc.codeCovers

/-! ### The whole V/W/B key family, and the A-R1053 encoder -/

open LogicUnity.CrossRepo.RnSharedRootBoundary (Key code code_pattern)

/-- **Every V/W/B key code covers into the node code of its source.** -/
theorem key_covers_node (p : Key) :
    CodeCovers (code p) (nodeCode (RnSharedRootBoundary.source p)) := by
  cases p with
  | serial k n =>
    have := serial_covers_node (List.replicate (k + 1) 0) n
    rwa [List.length_replicate] at this
  | rooted k n =>
    have := shared_covers_node (List.replicate (k + 2) 0) n
    rwa [List.length_replicate] at this
  | iteration j => exact sibling_covers_node (j + 1)

theorem key_source_ne_nil (p : Key) : RnSharedRootBoundary.source p ≠ .nil := by
  intro h
  have := congrArg (fun x => (lay x).length) h
  cases p with
  | serial k n =>
    simp only [RnSharedRootBoundary.source, source, lay_rep, List.length_append,
      List.replicate_succ, units, snocUnit, lay] at this
    simp at this
  | rooted k n =>
    simp only [RnSharedRootBoundary.source, lay_rooted] at this
    simp [lay] at this
  | iteration j => exact repeated_ne_nil (j + 1) h

/-- **Old values are at most node-code values** on the whole V/W/B family. -/
theorem key_value_le_node {rows : Rows} (hR : presents (· ≤ 2) false rows) (p : Key) :
    RnSharedRootBoundary.value p ≤
      Proofs.N61.canonicalValue 2 (nodeCode (RnSharedRootBoundary.source p)) :=
  value_le_of_codeCovers' hR (code_pattern p) (nodeCode_pattern (key_source_ne_nil p))
    (key_covers_node p)

/-- **Bonus: the A-R1053 encoder value is at most the node-code value** on the serial
keys (where A-R1055 proved the encoder keeps the V value). -/
theorem encoder_le_node_serial (k n : ℕ) :
    ∃ h, (RnEncoderUnitForest.encoder 2 (RnSharedRootBoundary.source (.serial k n)) h : Ord) ≤
      Proofs.N61.canonicalValue 2 (nodeCode (RnSharedRootBoundary.source (.serial k n))) := by
  obtain ⟨h, he⟩ := RnIndexCalibration.encoder_extends_serial k n
  refine ⟨h, ?_⟩
  rw [he]
  exact key_value_le_node RnWilken313.presents_rows (.serial k n)

end LogicUnity.CrossRepo.RnNodeEncoderCompare

#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.node_map_count
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.sibling_covers_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.sibling_value_le_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.serial_covers_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.serial_value_le_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.shared_covers_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.key_covers_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.key_value_le_node
#print axioms LogicUnity.CrossRepo.RnNodeEncoderCompare.encoder_le_node_serial
