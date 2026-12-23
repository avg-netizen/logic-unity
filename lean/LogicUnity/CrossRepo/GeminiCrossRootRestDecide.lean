import LogicUnity.CrossRepo.RoadCrossRootLeafRest

/-!
# CROSS-ROOT: Deciding `RestK` clause by clause and reducing `decOrdR`

We analyze `RestK P := Raw.case P = .limit ∧ Covered13 P ∧ (ChainIn P ∨ SelfClosing P ∨ ReadIn P)`
and `OrdR P := JointInput (fun P => WideK P ∨ RestK P) P`.

* Section 1: `CompositeInput P` is decidable on every valid ranked tape (`decCompositeInput`).
* Section 2: Length lower bounds and finite complete enumerators for `Src` and normalized `SegE`.
* Section 3: Unconditional decidability of `SelfClosing`, `Chained`, `∃ n, goodBase U n = true`,
  `GenBase`, `ChainIn`, and `ReadIn`.
* Section 4: Unconditional decidability of 13 of the 17 clauses of `Covered13` (`SelfClosing`,
  `InnerC`, `EpsC`, `IndexClosing`, `ReaderClosing`, `ExprClosing`, `InnerG`, `InnerW`, `EpsG`,
  `FixG`, `SameG`, `WordG`, `AllW`).
* Section 5: Reduction of `TwiceClosing` to `ClosingG`, reduction of `RestK` and `OrdR` to the
  three `(m, k, t)`-existential clauses `(ClosingG, ExprG, IndexG)`, and an explicit ordinal bound
  on `m` from `goodBase U n₀ = true`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootRestDecide

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open RawFrozenSuffixCopy RawIsolatedProduct
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: `CompositeInput` is decidable on valid ranked tapes -/

/-- Leaf test matching the base constructors of `CompositeInput`. -/
def compLeaf (P : Pat) : Bool :=
  recognized epsStep P ||
  (endpointQ (tapeFuel P.length) P).isSome ||
  pureOK P ||
  (decide (P = stem ++ P.drop 3) &&
    (Compose.Tm.expo (pathQ (rowsFuel (P.drop 3).length)) ((P.drop 3).length + 1) (P.drop 3)).isSome)

theorem compLeaf_iff {P : Pat} :
    compLeaf P = true ↔
      recognized epsStep P = true ∨
      (∃ n, Reaches (family epsStep n) P) ∨
      (Valid P ∧ RawNodeProjection.Pure P) ∨
      (∃ U x, P = stem ++ U ∧ Assembled U x) := by
  unfold compLeaf
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, pathK, pureOK_iff, pathQ_eq,
    expo_iff]
  constructor
  · rintro (((h | h) | h) | ⟨e, x, a⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨P.drop 3, x, e, a⟩))
  · rintro (h | h | h | ⟨U, x, rfl, a⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr ⟨rfl, x, a⟩

theorem covered_to_cls {P : Pat} (h : Covered epsStep P) : Cls compLeaf P := by
  obtain ⟨a, ha⟩ := h
  induction a generalizing P with
  | mixed Q =>
    simp only [Recipe.replay] at ha
    split at ha
    next r =>
      obtain rfl := Option.some.inj ha
      exact .leaf (mixed_translated epsilon_jump r).1 (compLeaf_iff.mpr (.inl r))
    next => cases ha
  | path n ys =>
    have r : Reaches (family epsStep n) P := walk_reach ha
    exact .leaf (reached_translated epsilon_jump r).1 (compLeaf_iff.mpr (.inr (.inl ⟨n, r⟩)))
  | add u v ihu ihv =>
    simp only [Recipe.replay, Option.bind_eq_some_iff] at ha
    obtain ⟨U, hu, V, hv, hcond⟩ := ha
    split at hcond
    next c =>
      obtain ⟨hs, hi⟩ := Bool.and_eq_true_iff.mp c
      obtain rfl := Option.some.inj hcond
      have cu := ihu hu
      have cv := ihv hv
      have cv' : Cls compLeaf (base ++ V.drop 2) := by rwa [peel cv.valid]
      exact .add cu cv' ((stableOK_iff cu.valid).mp hs) (isolatedOK_iff.mp hi)
    next => cases hcond
  | times v ihv =>
    simp only [Recipe.replay, Option.bind_eq_some_iff] at ha
    obtain ⟨V, hv, hcond⟩ := ha
    split at hcond
    next c =>
      obtain ⟨hs, hl⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨hs, hi⟩ := Bool.and_eq_true_iff.mp hs
      obtain rfl := Option.some.inj hcond
      have cv := ihv hv
      have cv' : Cls compLeaf (base ++ V.drop 2) := by rwa [peel cv.valid]
      exact .times cv' (by rw [peel cv.valid]; exact (stableOK_iff cv.valid).mp hs)
        (isolatedOK_iff.mp hi) (of_decide_eq_true hl)
    next => cases hcond
  | back Q v ihv =>
    simp only [Recipe.replay, Option.bind_eq_some_iff] at ha
    obtain ⟨V, hv, hcond⟩ := ha
    split at hcond
    next c =>
      obtain ⟨hs, hu⟩ := Bool.and_eq_true_iff.mp c
      obtain rfl := Option.some.inj hcond
      exact .back (ihv hv) (valid_iff_syntax.mpr hs) (of_decide_eq_true hu)
    next => cases hcond

theorem compositeInput_iff_cls {P : Pat} : CompositeInput P ↔ Cls compLeaf P := by
  constructor
  · intro h
    induction h with
    | old c => exact covered_to_cls c
    | pure v q => exact .leaf v (compLeaf_iff.mpr (.inr (.inr (.inl ⟨v, q⟩))))
    | block p =>
      exact .leaf p.block.root.valid (compLeaf_iff.mpr (.inr (.inr (.inr ⟨_, _, rfl, p⟩))))
    | add _ _ s d iu iv => exact .add iu iv s d
    | times _ s d l iu => exact .times iu s d l
    | back _ v w iq => exact .back iq v w
  · intro h
    induction h with
    | leaf v hl =>
      rcases compLeaf_iff.mp hl with r | ⟨n, r⟩ | ⟨_, q⟩ | ⟨U, x, rfl, a⟩
      · exact .old (.mixed r)
      · exact .old (.path r)
      · exact .pure v q
      · exact .block a
    | add _ _ s d iu iv => exact .add iu iv s d
    | times _ s d l iu => exact .times iu s d l
    | back _ v w iq => exact .back iq v w

/-- **`CompositeInput` is decidable on every valid ranked tape.** -/
def decCompositeInput {P : Pat} (v : Valid P) (r : Ranked P) : Decidable (CompositeInput P) :=
  @decidable_of_iff _ _ compositeInput_iff_cls.symm (decCls compLeaf v r)

/-! ## Section 2: Length lower bounds and finite complete enumerators -/

theorem epsStep_pos (j : ℕ) : 0 < (epsStep j).length := by
  simp [epsStep]

theorem inscribe_len_ge (P Q : Pat) (T : ℕ → Pat) (j : ℕ) :
    P.length + Q.length + (T j).length ≤ (inscribe (atBlock P) Q T j).length := by
  obtain ⟨M, _, hM⟩ := inscribe_rows P Q T j
  rw [hM]
  simp only [List.length_append, relabel_len]
  omega

theorem gStep_len_ge (p q : Src) (j : ℕ) :
    (p.im4 epsStep).length + (q.im4 epsStep).length + 1 ≤ (gStep p q j).length := by
  have h1 := inscribe_len_ge (p.im4 epsStep) (q.im4 epsStep) epsStep j
  have h2 := epsStep_pos j
  unfold gStep
  omega

theorem placed_len_ge (L : ℕ → Pat) (X : Pat) (j : ℕ) :
    (L j).length + X.length ≤ (Product.placed L X j).length := by
  unfold Product.placed
  simp only [List.length_append, relabel_len]
  omega

theorem withReader_len_ge (V : Pat) (j : ℕ) :
    V.length + 1 ≤ (Product.withReader (atBlock V) epsStep j).length := by
  unfold Product.withReader Product.attach atBlock extendBy
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 := epsStep_pos j
  have h2 := placed_len_ge (arityPair j (j + (epsStep j).length)) V
    (j + (epsStep j).length + (pairAt j (j + (epsStep j).length)).length)
  omega

theorem closeAt_len (U S : Pat) : (closeAt U S).length = U.length + S.length + 1 := by
  unfold closeAt
  simp only [List.length_append, List.length_cons, List.length_nil]

theorem pb_len_ge : ∀ m : ℕ, m + 1 ≤ (pb epsStep m).length
  | 0 => by
    have h := pb_len epsStep 0
    omega
  | m + 1 => by
    rw [pb_succ epsilon_jump]
    rw [List.length_append]
    have h1 := pb_len_ge m
    have h2 : 0 < (movePosition epsStep (slot (pb epsStep m))).length :=
      epsilon_jump.toSegment.movePosition.pos (slot_gt (pb_len epsStep m))
    omega

theorem seqB_len_ge_pb (V : Pat) (m k : ℕ) : (pb epsStep m).length ≤ (seqB epsStep V m k).length := by
  unfold seqB Product.sequence
  rw [List.length_append]
  exact Nat.le_add_right _ _

theorem seqB_len_ge_m (V : Pat) (m k : ℕ) : m + 1 ≤ (seqB epsStep V m k).length :=
  (pb_len_ge m).trans (seqB_len_ge_pb V m k)

theorem seqB_len_ge_k {V : Pat} {a : O} (hV : Block V a) (m : ℕ) :
    ∀ k, k ≤ (seqB epsStep V m k).length
  | 0 => Nat.zero_le _
  | k + 1 => by
    rw [seqB_succ epsilon_jump hV m k, List.length_append]
    have h1 := seqB_len_ge_k hV m k
    have h2 := withReader_len_ge V (slot (seqB epsStep V m k))
    omega

theorem seqB_len_ge_V {V : Pat} {a : O} (hV : Block V a) (m k : ℕ) (hk : 0 < k) :
    V.length + 1 ≤ (seqB epsStep V m k).length := by
  cases k with
  | zero => cases hk
  | succ k =>
    rw [seqB_succ epsilon_jump hV m k, List.length_append]
    have h2 := withReader_len_ge V (slot (seqB epsStep V m k))
    omega

/-- Tree size of a `Src` term. -/
def srcSize : Src → ℕ
  | .seed => 1
  | .mv p q => srcSize p + srcSize q + 1

theorem srcSize_le_im4 : ∀ s : Src, srcSize s ≤ (s.im4 epsStep).length
  | .seed => by decide
  | .mv p q => by
    simp only [srcSize, Src.im4, img, List.length_append]
    have hp := srcSize_le_im4 p
    have hq := srcSize_le_im4 q
    have hi := inscribe_len_ge (p.im4 epsStep) (q.im4 epsStep) epsStep
      (slot (seqB epsStep (p.im4 epsStep) (p.lv4.getD 0) (p.mv q).ht4))
    have he := epsStep_pos (slot (seqB epsStep (p.im4 epsStep) (p.lv4.getD 0) (p.mv q).ht4))
    omega

/-- All `Src` terms of tree size at most `L`. -/
def srcsBySize : ℕ → List Src
  | 0 => []
  | L + 1 =>
    let prev := srcsBySize L
    .seed :: prev ++ prev.flatMap fun p => prev.map fun q => .mv p q

theorem mem_srcsBySize : ∀ {L : ℕ} {s : Src}, srcSize s ≤ L → s ∈ srcsBySize L
  | 0, .seed, h => by simp [srcSize] at h
  | 0, .mv p q, h => by simp [srcSize] at h
  | L + 1, .seed, _ => by simp [srcsBySize]
  | L + 1, .mv p q, h => by
    simp only [srcSize] at h
    have hp : srcSize p ≤ L := by omega
    have hq : srcSize q ≤ L := by omega
    simp only [srcsBySize, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inr ⟨p, mem_srcsBySize hp, q, mem_srcsBySize hq, rfl⟩

/-- Normalize `SegE` by collapsing `.rep a 0 ↦ a` (preserving both `den` and `ht`). -/
def segNorm {ι : Type} : SegE ι → SegE ι
  | .atom i => .atom i
  | .cat a b => .cat (segNorm a) (segNorm b)
  | .rep a 0 => segNorm a
  | .rep a (m + 1) => .rep (segNorm a) (m + 1)
  | .cap a => .cap (segNorm a)

theorem segNorm_den {ι : Type} (A : ι → ℕ → Pat) : ∀ e : SegE ι, (segNorm e).den A = e.den A
  | .atom _ => rfl
  | .cat a b => by simp only [segNorm, SegE.den, segNorm_den A a, segNorm_den A b]
  | .rep a 0 => by simp only [segNorm, SegE.den, many, segNorm_den A a]
  | .rep a (m + 1) => by simp only [segNorm, SegE.den, segNorm_den A a]
  | .cap a => by simp only [segNorm, SegE.den, segNorm_den A a]

theorem segNorm_ht {ι : Type} : ∀ e : SegE ι, (segNorm e).ht = e.ht
  | .atom _ => rfl
  | .cat a b => by simp only [segNorm, SegE.ht, segNorm_ht a, segNorm_ht b]
  | .rep a 0 => by simp only [segNorm, SegE.ht, segNorm_ht a]
  | .rep a (m + 1) => by simp only [segNorm, SegE.ht, segNorm_ht a]
  | .cap a => by simp only [segNorm, SegE.ht, segNorm_ht a]

/-- `segIsNorm` holds when no `.rep _ 0` constructor appears. -/
def segIsNorm {ι : Type} : SegE ι → Prop
  | .atom _ => True
  | .cat a b => segIsNorm a ∧ segIsNorm b
  | .rep _ 0 => False
  | .rep a (_ + 1) => segIsNorm a
  | .cap a => segIsNorm a

theorem segNorm_isNorm {ι : Type} : ∀ e : SegE ι, segIsNorm (segNorm e)
  | .atom _ => trivial
  | .cat a b => ⟨segNorm_isNorm a, segNorm_isNorm b⟩
  | .rep a 0 => segNorm_isNorm a
  | .rep a (_ + 1) => segNorm_isNorm a
  | .cap a => segNorm_isNorm a

/-- Size of a `SegE` expression (bounded by denotation length when normalized). -/
def segSz {ι : Type} : SegE ι → ℕ
  | .atom _ => 1
  | .cat a b => segSz a + segSz b
  | .rep a m => segSz a * (m + 1)
  | .cap a => segSz a + 1

theorem many_len_ge {S : ℕ → Pat} {k : ℕ} (hS : ∀ j, k ≤ (S j).length) :
    ∀ m j, k * (m + 1) ≤ (many S m j).length
  | 0, j => by simpa [many] using hS j
  | m + 1, j => by
    simp only [many, two, List.length_append]
    have h1 := many_len_ge hS m j
    have h2 := hS (j + (many S m j).length)
    have : k * (m + 1 + 1) = k * (m + 1) + k := by ring
    omega

theorem capStep_len_eq (S : ℕ → Pat) (j : ℕ) : (capStep S j).length = (S j).length + 1 := by
  unfold capStep
  simp only [List.length_append, List.length_cons, List.length_nil]

theorem segSz_le_den {ι : Type} {A : ι → ℕ → Pat} (hA : ∀ i j, 1 ≤ (A i j).length) :
    ∀ (e : SegE ι) (j : ℕ), segSz e ≤ (e.den A j).length
  | .atom i, j => hA i j
  | .cat a b, j => by
    simp only [segSz, SegE.den, two, List.length_append]
    have ha := segSz_le_den hA a j
    have hb := segSz_le_den hA b (j + (a.den A j).length)
    omega
  | .rep a m, j => by
    simp only [segSz, SegE.den]
    exact many_len_ge (segSz_le_den hA a) m j
  | .cap a, j => by
    simp only [segSz, SegE.den, capStep_len_eq]
    have ha := segSz_le_den hA a j
    omega

theorem segSz_pos {ι : Type} : ∀ e : SegE ι, 1 ≤ segSz e
  | .atom _ => le_rfl
  | .cat a b => by simp only [segSz]; have := segSz_pos a; omega
  | .rep a m => by
    simp only [segSz]
    have ha := segSz_pos a
    exact Nat.le_trans ha (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
  | .cap a => by simp only [segSz]; have := segSz_pos a; omega

/-- Finite enumerator of all normalized `SegE ι` with atoms in `atoms` and `segSz ≤ L`. -/
def segBySz {ι : Type} (atoms : List ι) : ℕ → List (SegE ι)
  | 0 => []
  | L + 1 =>
    let prev := segBySz atoms L
    atoms.map .atom ++
    prev ++
    (prev.flatMap fun a => prev.map fun b => .cat a b) ++
    (prev.flatMap fun a => (List.range L).map fun m => .rep a (m + 1)) ++
    prev.map .cap

/-- Predicate that all atoms occurring in `e` belong to `atoms`. -/
def segAtomsIn {ι : Type} (atoms : List ι) : SegE ι → Prop
  | .atom i => i ∈ atoms
  | .cat a b => segAtomsIn atoms a ∧ segAtomsIn atoms b
  | .rep a _ => segAtomsIn atoms a
  | .cap a => segAtomsIn atoms a

theorem mem_segBySz_complete {ι : Type} {atoms : List ι} :
    ∀ {L : ℕ} {e : SegE ι}, segIsNorm e → segAtomsIn atoms e → segSz e ≤ L → e ∈ segBySz atoms L
  | 0, e, _, _, h => by have := segSz_pos e; omega
  | L + 1, .atom i, _, hi, _ => by
    simp only [segBySz, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl ⟨i, hi, rfl⟩)))
  | L + 1, .cat a b, ⟨na, nb⟩, ⟨ha, hb⟩, h => by
    simp only [segSz] at h
    have hpa := segSz_pos a
    have hpb := segSz_pos b
    have la : segSz a ≤ L := by omega
    have lb : segSz b ≤ L := by omega
    simp only [segBySz, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inl (.inl (.inr ⟨a, mem_segBySz_complete na ha la, b, mem_segBySz_complete nb hb lb, rfl⟩))
  | L + 1, .rep _ 0, hn, _, _ => hn.elim
  | L + 1, .rep a (m + 1), na, ha, h => by
    simp only [segSz] at h
    have hpa := segSz_pos a
    have la : segSz a ≤ L := by
      have : segSz a * 2 ≤ segSz a * (m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hm : m < L := by
      have : 1 * (m + 2) ≤ segSz a * (m + 1 + 1) := Nat.mul_le_mul hpa le_rfl
      omega
    simp only [segBySz, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨a, mem_segBySz_complete na ha la, m, hm, rfl⟩)
  | L + 1, .cap a, na, ha, h => by
    simp only [segSz] at h
    have la : segSz a ≤ L := by omega
    simp only [segBySz, List.mem_append, List.mem_map]
    exact .inr ⟨a, mem_segBySz_complete na ha la, rfl⟩

/-- Normalize `SegE (Option Src)` by also replacing `.atom (some s)` with `.atom (some (ltr s))`. -/
def segNormOpt : SegE (Option Src) → SegE (Option Src)
  | .atom none => .atom none
  | .atom (some s) => .atom (some (ltr s))
  | .cat a b => .cat (segNormOpt a) (segNormOpt b)
  | .rep a 0 => segNormOpt a
  | .rep a (m + 1) => .rep (segNormOpt a) (m + 1)
  | .cap a => .cap (segNormOpt a)

theorem ltr_idem (s : Src) : ltr (ltr s) = ltr s := by
  unfold ltr
  split_ifs <;> rfl

theorem LX_ltr (s : Src) : LX (ltr s) = LX s := by
  simp only [LX, ltr_idem]

theorem segNormOpt_den (L : ℕ → Pat) :
    ∀ e : SegE (Option Src), (segNormOpt e).den (advAtoms L LX) = e.den (advAtoms L LX)
  | .atom none => rfl
  | .atom (some s) => by
    funext j
    simp only [segNormOpt, SegE.den, advAtoms, LX_ltr]
  | .cat a b => by simp only [segNormOpt, SegE.den, segNormOpt_den L a, segNormOpt_den L b]
  | .rep a 0 => by simp only [segNormOpt, SegE.den, many, segNormOpt_den L a]
  | .rep a (m + 1) => by simp only [segNormOpt, SegE.den, segNormOpt_den L a]
  | .cap a => by simp only [segNormOpt, SegE.den, segNormOpt_den L a]

theorem segNormOpt_isNorm : ∀ e : SegE (Option Src), segIsNorm (segNormOpt e)
  | .atom none => trivial
  | .atom (some _) => trivial
  | .cat a b => ⟨segNormOpt_isNorm a, segNormOpt_isNorm b⟩
  | .rep a 0 => segNormOpt_isNorm a
  | .rep a (_ + 1) => segNormOpt_isNorm a
  | .cap a => segNormOpt_isNorm a

theorem segNormOpt_atomsIn {L : ℕ → Pat} {N : ℕ} :
    ∀ (e : SegE (Option Src)) (j : ℕ), ((segNormOpt e).den (advAtoms L LX) j).length ≤ N →
      segAtomsIn (none :: (srcsBySize N).map some) (segNormOpt e)
  | .atom none, _, _ => by simp [segNormOpt, segAtomsIn]
  | .atom (some s), j, h => by
    simp only [segNormOpt, segAtomsIn, List.mem_cons, List.mem_map]
    right
    refine ⟨ltr s, mem_srcsBySize ?_, rfl⟩
    have h1 := srcSize_le_im4 (ltr s)
    have h2 := placed_len_ge L (LX (ltr s)) j
    simp only [segNormOpt, SegE.den, advAtoms] at h
    rw [LX_ltr, LX] at h2
    rw [LX_ltr, LX] at h
    omega
  | .cat a b, j, h => by
    simp only [segNormOpt, SegE.den, two, List.length_append] at h
    exact ⟨segNormOpt_atomsIn (L := L) a j (by omega),
      segNormOpt_atomsIn (L := L) b (j + ((segNormOpt a).den (advAtoms L LX) j).length) (by omega)⟩
  | .rep a 0, j, h => segNormOpt_atomsIn (L := L) a j h
  | .rep a (m + 1), j, h => by
    simp only [segNormOpt, SegE.den, many, two, List.length_append] at h
    exact segNormOpt_atomsIn (L := L) a (j + (many ((segNormOpt a).den (advAtoms L LX)) m j).length) (by omega)
  | .cap a, j, h => by
    simp only [segNormOpt, SegE.den, capStep_len_eq] at h
    exact segNormOpt_atomsIn (L := L) a j (by omega)

/-! ## Section 3: Unconditional decidability of `SelfClosing`, `Chained`, `goodBase`, `GenBase`, `ChainIn`, `ReadIn` -/

theorem selfClosing_iff (P : Pat) :
    SelfClosing P ↔ ∃ m < P.length,
      P = stem ++ closeAt (pb epsStep m) (movePosition epsStep (slot (pb epsStep m))) := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    simp only [List.length_append, closeAt_len]
    have h := pb_len_ge m
    omega
  · rintro ⟨m, _, h⟩
    exact ⟨m, h⟩

/-- **`SelfClosing` is unconditionally decidable.** -/
def decSelfClosing : DecidablePred SelfClosing := fun P =>
  decidable_of_iff _ (selfClosing_iff P).symm

theorem chained_iff (U : Pat) :
    Chained U ↔
      (∃ m < U.length, U = pb epsStep m) ∨
      (∃ s ∈ srcsBySize U.length, ∃ m < U.length, ∃ k < U.length + 1,
        0 < k ∧ s.lv4.isSome = true ∧ U = gBase s m k) := by
  constructor
  · rintro ⟨s, m, k, hs, rfl⟩
    cases k with
    | zero =>
      left
      refine ⟨m, ?_, by rw [gBase, seqB_zero]⟩
      have h := seqB_len_ge_m (s.im4 epsStep) m 0
      rw [gBase]
      omega
    | succ k =>
      right
      obtain ⟨hV, _⟩ := src_base hs
      have h1 := seqB_len_ge_V hV m (k + 1) (Nat.succ_pos k)
      have h2 := srcSize_le_im4 s
      have h3 := seqB_len_ge_m (s.im4 epsStep) m (k + 1)
      have h4 := seqB_len_ge_k hV m (k + 1)
      exact ⟨s, mem_srcsBySize (by change srcSize s ≤ (seqB epsStep (s.im4 epsStep) m (k + 1)).length; omega),
        m, by change m < (seqB epsStep (s.im4 epsStep) m (k + 1)).length; omega,
        k + 1, by change k + 1 < (seqB epsStep (s.im4 epsStep) m (k + 1)).length + 1; omega,
        Nat.succ_pos k, hs, rfl⟩
  · rintro (⟨m, _, rfl⟩ | ⟨s, _, m, _, k, _, _, hs, rfl⟩)
    · exact ⟨.seed, m, 0, rfl, by rw [gBase, seqB_zero]⟩
    · exact ⟨s, m, k, hs, rfl⟩

/-- **`Chained` is unconditionally decidable.** -/
def decChained : DecidablePred Chained := fun U =>
  decidable_of_iff _ (chained_iff U).symm

theorem exists_goodBase_iff (U : Pat) :
    (∃ n, goodBase U n = true) ↔
      recognized epsStep (stem ++ U) = true ∨
      (∃ s ∈ srcsBySize U.length, s.lv4.isSome = true ∧ U = s.im4 epsStep) ∨
      Chained U := by
  constructor
  · rintro ⟨n, h⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl h
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      obtain ⟨ls, h2⟩ := Bool.and_eq_true_iff.mp hc
      rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
      · right; left
        have e : U = (Src.ofNat c.unpair.1 c.unpair.1).im4 epsStep := of_decide_eq_true h2
        refine ⟨Src.ofNat c.unpair.1 c.unpair.1, mem_srcsBySize ?_, ls, e⟩
        rw [e]; exact srcSize_le_im4 _
      · right; right
        exact ⟨_, _, _, ls, of_decide_eq_true h2⟩
  · rintro (h | ⟨s, _, hs, rfl⟩ | ⟨s, m, k, hs, rfl⟩)
    · exact ⟨0, by unfold goodBase; rw [h]; rfl⟩
    · let c := Nat.pair s.code (Nat.pair 0 0)
      refine ⟨c + 1, ?_⟩
      unfold goodBase
      rw [Bool.or_eq_true]; right
      rw [List.any_eq_true]
      refine ⟨c, List.mem_range.mpr (Nat.lt_succ_self c), ?_⟩
      simp only [c, Nat.unpair_pair, Src.ofNat_code s _ le_rfl, hs, Bool.true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      exact .inl trivial
    · let c := Nat.pair s.code (Nat.pair m k)
      refine ⟨c + 1, ?_⟩
      unfold goodBase
      rw [Bool.or_eq_true]; right
      rw [List.any_eq_true]
      refine ⟨c, List.mem_range.mpr (Nat.lt_succ_self c), ?_⟩
      simp only [c, Nat.unpair_pair, Src.ofNat_code s _ le_rfl, hs, Bool.true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      exact .inr rfl

/-- **`∃ n, goodBase U n = true` is unconditionally decidable.** -/
def decGoodBase : DecidablePred (fun U => ∃ n, goodBase U n = true) := fun U =>
  @decidable_of_iff _ _ (exists_goodBase_iff U).symm (by
    haveI := decChained U
    infer_instance)

/-! ### Decidability of `GenBase` via `readG (rowsFuel U.length)` -/

mutual
/-- Replace every leaf/small-block budget inside a `Syn` tree with `N`. -/
def synRebudget (N : ℕ) : Syn → Syn
  | .leaf U _ => .leaf U N
  | .src p => .src p
  | .eps o U e => .eps o (synRebudget N U) (wrdRebudget N e)
  | .stub U => .stub (synRebudget N U)
  | .step i o U p q e =>
      .step i o (synRebudget N U) (synRebudget N p) (synRebudget N q) (wrdRebudget N e)

def wrdRebudget (N : ℕ) : Wrd → Wrd
  | .one => .one
  | .put X => .put (synRebudget N X)
  | .sm X _ => .sm X N
  | .cat a b => .cat (wrdRebudget N a) (wrdRebudget N b)
  | .rep a m => .rep (wrdRebudget N a) m
  | .cap a => .cap (wrdRebudget N a)
end

mutual
theorem synRebudget_rows (N : ℕ) : ∀ s : Syn, (synRebudget N s).rows = s.rows
  | .leaf _ _ => rfl
  | .src _ => rfl
  | .eps o U e => by
    simp only [synRebudget, Syn.rows, synRebudget_rows N U, wrdRebudget_den N e]
  | .stub U => by
    simp only [synRebudget, Syn.rows, synRebudget_rows N U]
  | .step i o U p q e => by
    simp only [synRebudget, Syn.rows, synRebudget_rows N U, synRebudget_rows N p,
      synRebudget_rows N q, wrdRebudget_den N e]

theorem wrdRebudget_den (N : ℕ) : ∀ e : Wrd, (wrdRebudget N e).den = e.den
  | .one => rfl
  | .put X => by
    funext L j
    simp only [wrdRebudget, Wrd.den, synRebudget_rows N X]
  | .sm _ _ => rfl
  | .cat a b => by
    funext L j
    simp only [wrdRebudget, Wrd.den, wrdRebudget_den N a, wrdRebudget_den N b]
  | .rep a m => by
    funext L j
    simp only [wrdRebudget, Wrd.den, wrdRebudget_den N a]
  | .cap a => by
    funext L j
    simp only [wrdRebudget, Wrd.den, wrdRebudget_den N a]
end

mutual
theorem synRebudget_at (N : ℕ) : ∀ s : Syn, (synRebudget N s).At N
  | .leaf _ _ => le_rfl
  | .src _ => trivial
  | .eps _ U e => ⟨synRebudget_at N U, wrdRebudget_at N e⟩
  | .stub U => synRebudget_at N U
  | .step _ _ U p q e =>
      ⟨synRebudget_at N U, synRebudget_at N p, synRebudget_at N q, wrdRebudget_at N e⟩

theorem wrdRebudget_at (N : ℕ) : ∀ e : Wrd, (wrdRebudget N e).At N
  | .one => trivial
  | .put X => synRebudget_at N X
  | .sm _ _ => le_rfl
  | .cat a b => ⟨wrdRebudget_at N a, wrdRebudget_at N b⟩
  | .rep a _ => wrdRebudget_at N a
  | .cap a => wrdRebudget_at N a
end

theorem wrd_den_ge_base (L : ℕ → Pat) :
    ∀ (e : Wrd) (j : ℕ), ∃ k, (L k).length ≤ (e.den L j).length
  | .one, j => ⟨j, le_rfl⟩
  | .put X, j => ⟨j, by simp only [Wrd.den]; have := placed_len_ge L X.rows j; omega⟩
  | .sm X _, j => ⟨j, by simp only [Wrd.den]; have := placed_len_ge L X j; omega⟩
  | .cat a _, j => by
    obtain ⟨k, hk⟩ := wrd_den_ge_base L a j
    exact ⟨k, by simp only [Wrd.den, two, List.length_append]; omega⟩
  | .rep a m, j => by
    induction m with
    | zero => exact wrd_den_ge_base L a j
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, by simp only [Wrd.den, many, two, List.length_append] at hk ⊢; omega⟩
  | .cap a, j => by
    obtain ⟨k, hk⟩ := wrd_den_ge_base L a j
    exact ⟨k, by simp only [Wrd.den, capStep_len_eq]; omega⟩

mutual
theorem synRebudget_desc {M : ℕ} :
    ∀ (s : Syn) {D : Gen.Desc}, s.rows.length ≤ M → s.desc = some D →
      (synRebudget (rowsFuel M) s).desc = some D
  | .leaf U n, D, hlen, hdesc => leafG_enough hlen hdesc
  | .src _, _, _, hdesc => hdesc
  | .eps o U e, D, hlen, hdesc => by
    simp only [Syn.rows] at hlen
    have hlong := opRows_long o U.rows (e.den epsStep (slot U.rows))
    simp only [Syn.desc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdesc
    obtain ⟨DU, hDU, c, hc, d, hd, rfl⟩ := hdesc
    simp only [synRebudget, Syn.desc, synRebudget_desc (M := M) U (by omega) hDU, Option.bind_some,
      wrdRebudget_inc (M := M) e (L := epsStep) (j := slot U.rows) (by omega) hc, hd, Option.map_some]
  | .stub U, D, hlen, hdesc => by
    simp only [Syn.rows, innRows, closeAt_len, List.length_append, List.length_cons,
      List.length_nil] at hlen
    simp only [Syn.desc, Option.map_eq_some_iff] at hdesc
    obtain ⟨DU, hDU, rfl⟩ := hdesc
    simp only [synRebudget, Syn.desc, synRebudget_desc (M := M) U (by omega) hDU, Option.map_some]
  | .step i o U p q e, D, hlen, hdesc => by
    simp only [Syn.rows] at hlen
    set L := inscribe (atBlock p.rows) q.rows (lifted epsStep i)
    have hlong := opRows_long o U.rows (e.den L (slot U.rows))
    obtain ⟨k, hk⟩ := wrd_den_ge_base L e (slot U.rows)
    have hin := inscribe_len_ge p.rows q.rows (lifted epsStep i) k
    have hin' : p.rows.length + q.rows.length + (lifted epsStep i k).length ≤ (L k).length := hin
    simp only [Syn.desc, Option.bind_eq_some_iff] at hdesc
    obtain ⟨DU, hDU, u, ⟨Dp, hDp, hpu⟩, v, ⟨Dq, hDq, hqv⟩, c, hc, d, hd, hfin⟩ := hdesc
    simp only [synRebudget, Syn.desc,
      synRebudget_desc (M := M) U (by omega) hDU,
      synRebudget_desc (M := M) p (by omega) hDp,
      synRebudget_desc (M := M) q (by omega) hDq,
      wrdRebudget_inc (M := M) e (L := L) (j := slot U.rows) (by omega) hc,
      Option.bind_some, hpu, hqv, hd, hfin]

theorem wrdRebudget_inc {M : ℕ} :
    ∀ (e : Wrd) {L : ℕ → Pat} {j : ℕ} {c : Cnf}, (e.den L j).length ≤ M → e.inc = some c →
      (wrdRebudget (rowsFuel M) e).inc = some c
  | .one, _, _, _, _, hinc => hinc
  | .put X, L, j, c, hlen, hinc => by
    simp only [Wrd.den] at hlen
    have hp := placed_len_ge L X.rows j
    simp only [Wrd.inc, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hinc
    obtain ⟨w, ⟨DX, hDX, hXw⟩, rfl⟩ := hinc
    simp only [wrdRebudget, Wrd.inc, synRebudget_desc (M := M) X (by omega) hDX, Option.bind_some, hXw,
      Option.map_some]
  | .sm X n, L, j, c, hlen, hinc => by
    simp only [Wrd.den] at hlen
    have hp := placed_len_ge L X j
    simp only [Wrd.inc, Option.map_eq_some_iff] at hinc
    obtain ⟨f, hf, rfl⟩ := hinc
    simp only [wrdRebudget, Wrd.inc, smallG_enough (L := M) (by omega) hf, Option.map_some]
  | .cat a b, L, j, c, hlen, hinc => by
    simp only [Wrd.den, two, List.length_append] at hlen
    simp only [Wrd.inc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hinc
    obtain ⟨ca, hca, cb, hcb, rfl⟩ := hinc
    simp only [wrdRebudget, Wrd.inc,
      wrdRebudget_inc (M := M) a (L := L) (j := j) (by omega) hca,
      wrdRebudget_inc (M := M) b (L := L) (j := j + (a.den L j).length) (by omega) hcb,
      Option.bind_some, Option.map_some]
  | .rep a m, L, j, c, hlen, hinc => by
    have hge : ∀ k, (a.den L j).length ≤ (many (a.den L) k j).length := by
      intro k; induction k with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [many, two, List.length_append]
        omega
    have hgem := hge m
    simp only [Wrd.den] at hlen
    simp only [Wrd.inc, Option.map_eq_some_iff] at hinc
    obtain ⟨ca, hca, rfl⟩ := hinc
    simp only [wrdRebudget, Wrd.inc, wrdRebudget_inc (M := M) a (L := L) (j := j) (by omega) hca,
      Option.map_some]
  | .cap a, L, j, c, hlen, hinc => by
    simp only [Wrd.den, capStep_len_eq] at hlen
    simp only [Wrd.inc, Option.map_eq_some_iff] at hinc
    obtain ⟨ca, hca, rfl⟩ := hinc
    simp only [wrdRebudget, Wrd.inc, wrdRebudget_inc (M := M) a (L := L) (j := j) (by omega) hca,
      Option.map_some]
end

theorem genBase_iff (U : Pat) :
    GenBase U ↔ (readG (rowsFuel U.length) (U.length + 1) U).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨D, (readG_iff (rowsFuel s.rows.length) s.rows D).mpr ?_⟩
    exact ⟨synRebudget (rowsFuel s.rows.length) s, synRebudget_at _ s,
      synRebudget_rows _ s, synRebudget_desc s le_rfl hD⟩
  · rintro ⟨D, hD⟩
    obtain ⟨s, _, rfl, hs⟩ := (readG_iff (rowsFuel U.length) U D).mp hD
    exact ⟨s, rfl, by rw [hs]; rfl⟩

/-- **`GenBase` is unconditionally decidable.** -/
def decGenBase : DecidablePred GenBase := fun U =>
  decidable_of_iff _ (genBase_iff U).symm

/-! ### Decidability of `ChainIn` and `ReadIn` -/

theorem advAtoms_pos (p q : Src) (o : Option Src) (j : ℕ) :
    1 ≤ (advAtoms (gStep p q) LX o j).length := by
  cases o with
  | none =>
    simp only [advAtoms]
    have h := gStep_len_ge p q j
    omega
  | some s =>
    simp only [advAtoms]
    have h1 := placed_len_ge (gStep p q) (LX s) j
    have h2 := gStep_len_ge p q j
    omega

theorem segE_gStep_len_ge (p q : Src) (j : ℕ) :
    ∀ e : SegE (Option Src), (p.im4 epsStep).length + (q.im4 epsStep).length + 1 ≤
      (e.den (advAtoms (gStep p q) LX) j).length
  | .atom none => by
    simp only [SegE.den, advAtoms]
    exact gStep_len_ge p q j
  | .atom (some s) => by
    simp only [SegE.den, advAtoms]
    have h1 := placed_len_ge (gStep p q) (LX s) j
    have h2 := gStep_len_ge p q j
    omega
  | .cat a b => by
    simp only [SegE.den, two, List.length_append]
    have ha := segE_gStep_len_ge p q j a
    omega
  | .rep a m => by
    simp only [SegE.den]
    induction m with
    | zero => exact segE_gStep_len_ge p q j a
    | succ m ih =>
      simp only [many, two, List.length_append]
      omega
  | .cap a => by
    simp only [SegE.den, capStep_len_eq]
    have ha := segE_gStep_len_ge p q j a
    omega

theorem segE_unit_gStep_len_ge (p q : Src) (j : ℕ) :
    ∀ e : SegE Unit, (p.im4 epsStep).length + (q.im4 epsStep).length + 1 ≤
      (e.den (fun _ => gStep p q) j).length
  | .atom _ => gStep_len_ge p q j
  | .cat a _ => by
    simp only [SegE.den, two, List.length_append]
    have ha := segE_unit_gStep_len_ge p q j a
    omega
  | .rep a m => by
    simp only [SegE.den]
    induction m with
    | zero => exact segE_unit_gStep_len_ge p q j a
    | succ m ih =>
      simp only [many, two, List.length_append]
      omega
  | .cap a => by
    simp only [SegE.den, capStep_len_eq]
    have ha := segE_unit_gStep_len_ge p q j a
    omega

theorem chainIn_iff (P : Pat) :
    ChainIn P ↔
      (Chained (baseOf P) ∧
        (∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
          ∃ e ∈ segBySz (none :: (srcsBySize P.length).map some) P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))))) ∨
      (Chained (baseOf P) ∧
        (∃ e ∈ segBySz [()] P.length,
          P = stem ++ closeAt (baseOf P) (e.den (fun _ => epsStep) (slot (baseOf P))))) ∨
      (Chained (baseOf P).dropLast ∧ P = stem ++ innRows (baseOf P).dropLast) ∨
      (∃ m < P.length, Chained ((P.drop 3).take m) ∧
        ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = stem ++ innGRows ((P.drop 3).take m) p q) := by
  constructor
  · rintro ⟨U, V, hU, hr, rfl⟩
    cases hr with
    | step p q e lp lq =>
      left
      have hb : baseOf (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))) = U :=
        baseOf_close U _
      rw [hb]
      refine ⟨hU, p, mem_srcsBySize ?_, q, mem_srcsBySize ?_, segNormOpt e, ?_, lp, lq, ?_⟩
      · have h1 := srcSize_le_im4 p
        have h2 := segE_gStep_len_ge p q (slot U) e
        simp only [List.length_append, closeAt_len]
        omega
      · have h1 := srcSize_le_im4 q
        have h2 := segE_gStep_len_ge p q (slot U) e
        simp only [List.length_append, closeAt_len]
        omega
      · have hden : (segNormOpt e).den (advAtoms (gStep p q) LX) (slot U) =
            e.den (advAtoms (gStep p q) LX) (slot U) :=
          congrFun (segNormOpt_den (gStep p q) e) (slot U)
        have hle : ((segNormOpt e).den (advAtoms (gStep p q) LX) (slot U)).length ≤
            (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))).length := by
          rw [hden]; simp only [List.length_append, closeAt_len]; omega
        refine mem_segBySz_complete (segNormOpt_isNorm e) (segNormOpt_atomsIn e (slot U) hle) ?_
        exact (segSz_le_den (advAtoms_pos p q) (segNormOpt e) (slot U)).trans hle
      · rw [segNormOpt_den]
    | eps e =>
      right; left
      have hb : baseOf (stem ++ closeAt U (e.den (fun _ => epsStep) (slot U))) = U :=
        baseOf_close U _
      rw [hb]
      refine ⟨hU, segNorm e, ?_, ?_⟩
      · have hden : (segNorm e).den (fun _ => epsStep) (slot U) =
            e.den (fun _ => epsStep) (slot U) :=
          congrFun (segNorm_den (fun _ => epsStep) e) (slot U)
        have hle : ((segNorm e).den (fun _ => epsStep) (slot U)).length ≤
            (stem ++ closeAt U (e.den (fun _ => epsStep) (slot U))).length := by
          rw [hden]; simp only [List.length_append, closeAt_len]; omega
        have hat : ∀ f : SegE Unit, segAtomsIn [()] f := by
          intro f; induction f with
          | atom u => cases u; simp [segAtomsIn]
          | cat _ _ iha ihb => exact ⟨iha, ihb⟩
          | rep _ _ ih => exact ih
          | cap _ ih => exact ih
        refine mem_segBySz_complete (segNorm_isNorm e) (hat _) ?_
        exact (segSz_le_den (fun _ j => epsStep_pos j) (segNorm e) (slot U)).trans hle
      · rw [segNorm_den]
    | epsInner =>
      right; right; left
      have hb : (baseOf (stem ++ innRows U)).dropLast = U := by
        unfold innRows
        rw [baseOf_close, List.dropLast_concat]
      rw [hb]
      exact ⟨hU, rfl⟩
    | inner p q lp lq =>
      right; right; right
      have hdrop : ((stem ++ innGRows U p q).drop 3).take U.length = U := by
        have h3 : (stem ++ innGRows U p q).drop 3 = innGRows U p q := rfl
        rw [h3, innGRows, closeAt]
        simp only [List.append_assoc]
        rw [List.take_left']
        rfl
      refine ⟨U.length, ?_, ?_, p, mem_srcsBySize ?_, q, mem_srcsBySize ?_, lp, lq, ?_⟩
      · simp only [innGRows, List.length_append, closeAt_len]
        omega
      · rwa [hdrop]
      · have h1 := srcSize_le_im4 p
        have h2 := gStep_len_ge p q (slot U)
        simp only [innGRows, List.length_append, closeAt_len]
        omega
      · have h1 := srcSize_le_im4 q
        have h2 := gStep_len_ge p q (slot U)
        simp only [innGRows, List.length_append, closeAt_len]
        omega
      · rw [hdrop]
  · rintro (⟨hU, p, _, q, _, e, _, lp, lq, hP⟩ | ⟨hU, e, _, hP⟩ | ⟨hU, hP⟩ |
      ⟨m, _, hU, p, _, q, _, lp, lq, hP⟩)
    · exact ⟨baseOf P, _, hU, .step p q e lp lq, hP⟩
    · exact ⟨baseOf P, _, hU, .eps e, hP⟩
    · exact ⟨(baseOf P).dropLast, _, hU, .epsInner, hP⟩
    · exact ⟨(P.drop 3).take m, _, hU, .inner p q lp lq, hP⟩

/-- **`ChainIn` is unconditionally decidable.** -/
def decChainIn : DecidablePred ChainIn := fun P =>
  @decidable_of_iff _ _ (chainIn_iff P).symm (by
    haveI := decChained (baseOf P)
    haveI := decChained (baseOf P).dropLast
    haveI : ∀ m, Decidable (Chained ((P.drop 3).take m)) := fun m => decChained _
    infer_instance)

theorem readIn_iff (P : Pat) :
    ReadIn P ↔
      (GenBase (baseOf P) ∨ Chained (baseOf P)) ∧
      ∃ p ∈ srcsBySize P.length, p.lv4.isSome = true ∧
        P = stem ++ closeAt (baseOf P)
          (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (baseOf P))) := by
  constructor
  · rintro ⟨U, p, hU, lp, rfl⟩
    have hb : baseOf (stem ++ closeAt U (Product.withReader (atBlock (p.im4 epsStep)) epsStep (slot U))) = U :=
      baseOf_close U _
    rw [hb]
    refine ⟨hU, p, mem_srcsBySize ?_, lp, rfl⟩
    have h1 := srcSize_le_im4 p
    have h2 := withReader_len_ge (p.im4 epsStep) (slot U)
    simp only [List.length_append, closeAt_len]
    omega
  · rintro ⟨hU, p, _, lp, hP⟩
    exact ⟨baseOf P, p, hU, lp, hP⟩

/-- **`ReadIn` is unconditionally decidable.** -/
def decReadIn : DecidablePred ReadIn := fun P =>
  @decidable_of_iff _ _ (readIn_iff P).symm (by
    haveI := decGenBase (baseOf P)
    haveI := decChained (baseOf P)
    infer_instance)

/-! ## Section 4: Unconditional decidability of 12 further clauses of `Covered13`

Together with `decSelfClosing` (Section 3), this unconditionally decides **13 of the 17** clauses
of `Covered13`:
- All 6 non-`TreeIn` syntactic/twin clauses: `SelfClosing`, `InnerC`, `EpsC`, `IndexClosing`,
  `ReaderClosing`, `ExprClosing`.
- All 7 `TreeIn`-subsumed clauses: `InnerG`, `InnerW`, `EpsG`, `FixG`, `SameG`, `WordG`, `AllW`.
-/

theorem segAtomsIn_unit : ∀ e : SegE Unit, segAtomsIn [()] e
  | .atom () => by simp [segAtomsIn]
  | .cat a b => ⟨segAtomsIn_unit a, segAtomsIn_unit b⟩
  | .rep a _ => segAtomsIn_unit a
  | .cap a => segAtomsIn_unit a

/-! ### 4.1 Code-bound helpers for `firstSome`-based twin predicates -/

def pairBound (A B : ℕ) : ℕ := (A + B + 1) * (A + B + 1)

theorem pair_lt_pairBound {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    Nat.pair a b < pairBound A B := by
  unfold Nat.pair pairBound
  split_ifs <;> nlinarith

def listMaxBy {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  l.foldl (fun acc x => max acc (f x)) 0

theorem le_listMaxBy_aux {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => le_rfl
  | x :: xs, init => (le_max_left init (f x)).trans (le_listMaxBy_aux f xs _)

theorem le_listMaxBy {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ listMaxBy f l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listMaxBy, List.foldl]
    rcases List.mem_cons.mp h with rfl | h'
    · exact (le_max_right 0 (f x)).trans (le_listMaxBy_aux f ys _)
    · have ih := le_listMaxBy f h'
      have mono : ∀ (l : List α) (a b : ℕ), a ≤ b →
          l.foldl (fun acc z => max acc (f z)) a ≤ l.foldl (fun acc z => max acc (f z)) b := by
        intro l
        induction l with
        | nil => intro _ _ hab; exact hab
        | cons z zs ihz => intro a b hab; exact ihz _ _ (max_le_max_right (f z) hab)
      exact ih.trans (mono ys 0 (max 0 (f y)) (Nat.zero_le _))

def maxSrcCode (L : ℕ) : ℕ := listMaxBy Src.code (srcsBySize L)
def maxSegCode (L : ℕ) : ℕ := listMaxBy segCode (segBySz [()] L)

def goodBaseFuel (U : Pat) : ℕ :=
  pairBound (maxSrcCode U.length) (pairBound U.length U.length)

theorem goodBase_fuel_spec {U : Pat} {f : ℕ} (h : goodBase U f = true) :
    goodBase U (goodBaseFuel U) = true := by
  have hiff := (exists_goodBase_iff U).mp ⟨f, h⟩
  rcases hiff with hrec | ⟨s, hs, lvs, heq⟩ | hch
  · unfold goodBase
    rw [hrec]
    rfl
  · unfold goodBase
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ?_))
    let c := Nat.pair s.code 0
    have hc : c < goodBaseFuel U :=
      pair_lt_pairBound (le_listMaxBy Src.code hs) (Nat.zero_le _)
    refine ⟨c, List.mem_range.mpr hc, ?_⟩
    simp only [c, Nat.unpair_pair, Src.ofNat_code s _ le_rfl, lvs, heq, decide_true, Bool.true_or,
      Bool.and_self]
  · have hch' := (chained_iff U).mp hch
    rcases hch' with ⟨m, hm, heq⟩ | ⟨s, hs, m, hm, k, hk, _, lvs, heq⟩
    · unfold goodBase
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ?_))
      have hseed : Src.seed ∈ srcsBySize U.length := by
        refine mem_srcsBySize ?_
        have hpb := pb_len_ge m
        have : U.length = (pb epsStep m).length := congrArg List.length heq
        simp only [srcSize]
        omega
      let c := Nat.pair Src.seed.code (Nat.pair m 0)
      have hc : c < goodBaseFuel U :=
        pair_lt_pairBound (le_listMaxBy Src.code hseed)
          (pair_lt_pairBound (Nat.le_of_lt hm) (Nat.zero_le _)).le
      refine ⟨c, List.mem_range.mpr hc, ?_⟩
      simp only [c, Nat.unpair_pair, Src.ofNat_code Src.seed _ le_rfl, seqB_zero, heq,
        decide_true, Bool.or_true]
      rfl
    · unfold goodBase
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ?_))
      let c := Nat.pair s.code (Nat.pair m k)
      have hc : c < goodBaseFuel U :=
        pair_lt_pairBound (le_listMaxBy Src.code hs)
          (pair_lt_pairBound (Nat.le_of_lt hm) (Nat.lt_succ_iff.mp hk)).le
      refine ⟨c, List.mem_range.mpr hc, ?_⟩
      simp only [c, Nat.unpair_pair, Src.ofNat_code s _ le_rfl, lvs, heq, gBase, decide_true,
        Bool.or_true, Bool.and_self]

/-- Generic `firstSome` fuel-collapse lemma: if whenever `f c = some Q` there is a code `c₀ < B`
with `f c₀` returning `some`, then `∃ n, firstSome f n = some Q ↔ firstSome f B = some Q`. -/
theorem firstSome_exists_iff {α : Type} {f : ℕ → Option α} {B : ℕ} {Q : α}
    (hB : ∀ c, f c = some Q → ∃ c₀ < B, (f c₀).isSome = true) :
    (∃ n, firstSome f n = some Q) ↔ firstSome f B = some Q := by
  constructor
  · rintro ⟨n, hn⟩
    rcases le_total n B with hle | hle
    · exact firstSome_mono hle hn
    · obtain ⟨c, hc⟩ := firstSome_some hn
      obtain ⟨c₀, hc₀, hsome⟩ := hB c hc
      have hhit : (firstSome f B).isSome = true := firstSome_hits hsome hc₀
      obtain ⟨Q', hQ'⟩ := Option.isSome_iff_exists.mp hhit
      have heq := firstSome_mono hle hQ'
      rw [hn] at heq
      cases Option.some.inj heq
      exact hQ'
  · intro h
    exact ⟨B, h⟩

/-! ### 4.2 `InnerC` and `EpsC` -/

theorem innerC_iff (P : Pat) :
    InnerC P ↔
      (∃ m ≤ (baseOf P).dropLast.length, P = innerTape (gBase .seed m 0)) ∨
      (∃ p ∈ srcsBySize (baseOf P).dropLast.length,
        ∃ m ≤ (baseOf P).dropLast.length,
        ∃ k ≤ (baseOf P).dropLast.length,
        ∃ mp, p.lv4 = some mp ∧ mp ≤ m ∧ P = innerTape (gBase p m k)) := by
  constructor
  · rintro ⟨p, mp, m, k, hp, hle, rfl⟩
    have hb : (baseOf (innerTape (gBase p m k))).dropLast = gBase p m k := inner_base _
    rw [hb]
    cases k with
    | zero =>
      left
      refine ⟨m, ?_, ?_⟩
      · have h1 := pb_len_ge m
        simp only [gBase, seqB_zero]
        omega
      · simp only [gBase, seqB_zero]
    | succ k' =>
      right
      obtain ⟨hV, _⟩ := src_base (by rw [hp]; rfl)
      have hlen : srcSize p ≤ (gBase p m (k' + 1)).length ∧
          m ≤ (gBase p m (k' + 1)).length ∧ k' + 1 ≤ (gBase p m (k' + 1)).length := by
        have h1 := seqB_len_ge_pb (p.im4 epsStep) m (k' + 1)
        have h2 := pb_len_ge m
        have h3 := seqB_len_ge_k hV m (k' + 1)
        have h4 := seqB_len_ge_V hV m (k' + 1) (Nat.succ_pos k')
        have h5 := srcSize_le_im4 p
        simp only [gBase]
        omega
      exact ⟨p, mem_srcsBySize hlen.1, m, hlen.2.1, k' + 1, hlen.2.2, mp, hp, hle, rfl⟩
  · rintro (⟨m, _, hP⟩ | ⟨p, _, m, _, k, _, mp, hp, hle, hP⟩)
    · exact ⟨.seed, 0, m, 0, rfl, Nat.zero_le m, hP⟩
    · exact ⟨p, mp, m, k, hp, hle, hP⟩

/-- **`InnerC` is unconditionally decidable.** -/
def decInnerC : DecidablePred InnerC := fun P =>
  @decidable_of_iff _ _ (innerC_iff P).symm (by
    haveI : ∀ p : Src, ∀ m : ℕ, Decidable (∃ mp, p.lv4 = some mp ∧ mp ≤ m) := fun p m =>
      match h : p.lv4 with
      | none => isFalse (by rintro ⟨mp, hmp, _⟩; cases hmp)
      | some mp =>
        if hle : mp ≤ m then isTrue ⟨mp, rfl, hle⟩
        else isFalse (by rintro ⟨mp', hmp', hle'⟩; cases Option.some.inj hmp'; exact hle hle')
    infer_instance)

theorem epsC_iff (P : Pat) :
    EpsC P ↔
      ∃ e ∈ segBySz [()] P.length,
        (∃ m ≤ (baseOf P).length,
          P = stem ++ closeAt (gBase .seed m 0) (e.den (fun _ => epsStep) (slot (gBase .seed m 0)))) ∨
        (∃ p ∈ srcsBySize (baseOf P).length,
          ∃ m ≤ (baseOf P).length,
          ∃ k ≤ (baseOf P).length,
          ∃ mp, p.lv4 = some mp ∧ mp ≤ m ∧
            P = stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k)))) := by
  constructor
  · rintro ⟨p, mp, m, k, e, hp, hle, rfl⟩
    have hb : baseOf (stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k)))) =
        gBase p m k := baseOf_close _ _
    let e' := segNorm e
    have hden : e'.den (fun _ => epsStep) (slot (gBase p m k)) =
        e.den (fun _ => epsStep) (slot (gBase p m k)) := congrFun (segNorm_den _ e) _
    have hsz : segSz e' ≤ (stem ++ closeAt (gBase p m k) (e.den (fun _ => epsStep) (slot (gBase p m k)))).length := by
      have h1 := segSz_le_den (fun (_ : Unit) j => epsStep_pos j) e' (slot (gBase p m k))
      rw [hden] at h1
      simp only [List.length_append, closeAt_len]
      omega
    have he' : e' ∈ segBySz [()] _ :=
      mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit e') hsz
    refine ⟨e', he', ?_⟩
    rw [hb]
    cases k with
    | zero =>
      left
      refine ⟨m, ?_, ?_⟩
      · have h1 := pb_len_ge m
        simp only [gBase, seqB_zero]
        omega
      · simp only [gBase, seqB_zero] at hden ⊢
        rw [hden]
    | succ k' =>
      right
      obtain ⟨hV, _⟩ := src_base (by rw [hp]; rfl)
      have hlen : srcSize p ≤ (gBase p m (k' + 1)).length ∧
          m ≤ (gBase p m (k' + 1)).length ∧ k' + 1 ≤ (gBase p m (k' + 1)).length := by
        have h1 := seqB_len_ge_pb (p.im4 epsStep) m (k' + 1)
        have h2 := pb_len_ge m
        have h3 := seqB_len_ge_k hV m (k' + 1)
        have h4 := seqB_len_ge_V hV m (k' + 1) (Nat.succ_pos k')
        have h5 := srcSize_le_im4 p
        simp only [gBase]
        omega
      exact ⟨p, mem_srcsBySize hlen.1, m, hlen.2.1, k' + 1, hlen.2.2, mp, hp, hle, by rw [hden]⟩
  · rintro ⟨e, _, ⟨m, _, hP⟩ | ⟨p, _, m, _, k, _, mp, hp, hle, hP⟩⟩
    · exact ⟨.seed, 0, m, 0, e, rfl, Nat.zero_le m, hP⟩
    · exact ⟨p, mp, m, k, e, hp, hle, hP⟩

/-- **`EpsC` is unconditionally decidable.** -/
def decEpsC : DecidablePred EpsC := fun P =>
  @decidable_of_iff _ _ (epsC_iff P).symm (by
    haveI : ∀ p : Src, ∀ m : ℕ, Decidable (∃ mp, p.lv4 = some mp ∧ mp ≤ m) := fun p m =>
      match h : p.lv4 with
      | none => isFalse (by rintro ⟨mp, hmp, _⟩; cases hmp)
      | some mp =>
        if hle : mp ≤ m then isTrue ⟨mp, rfl, hle⟩
        else isFalse (by rintro ⟨mp', hmp', hle'⟩; cases Option.some.inj hmp'; exact hle hle')
    infer_instance)

/-! ### 4.3 `IndexClosing`, `ReaderClosing`, and `ExprClosing` -/

def indexFuel (P : Pat) : ℕ :=
  let s := maxSrcCode P.length
  pairBound s (pairBound s (pairBound s (goodBaseFuel (baseOf P))))

theorem indexTry_valid_ranked {P Q : Pat} {p q r : Src} {f : ℕ}
    (h : indexTry P p q r f = some Q) : Valid Q ∧ Ranked Q := by
  unfold indexTry at h
  split_ifs at h with cond
  obtain ⟨lp, lq, lr, gb, _⟩ := cond
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  obtain ⟨hX, _⟩ := src_base lr
  obtain ⟨z, hU, eU, lU⟩ := goodBase_sound gb
  have pos : (0 : O) < r.term.rank (fun a => ε_ a) := by
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp lr
    exact (zero_lt_one.trans strong).trans_le
      ((zr_mono epsilon_jump (Nat.zero_le m)).trans (Src.spec4 epsilon_jump _ m hm).2.1)
  obtain ⟨_, c2⟩ := index_any (linked_level hV hW epsilon_jump) hU eU lU hX pos
  rw [← Option.some.inj h]
  exact ⟨c2.root.valid, ⟨_, c2.rank⟩⟩

theorem indexTwin_exists_iff (P Q : Pat) :
    (∃ n, indexTwin P n = some Q) ↔ indexTwin P (indexFuel P) = some Q := by
  refine firstSome_exists_iff fun c hc => ?_
  let p := Src.ofNat c.unpair.1 c.unpair.1
  let q := Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1
  let r := Src.ofNat c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1
  let f := c.unpair.2.unpair.2.unpair.2
  have hc' : indexTry P p q r f = some Q := hc
  unfold indexTry at hc'
  split_ifs at hc' with cond
  obtain ⟨lp, lq, lr, gb, eP⟩ := cond
  have hp : p ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 p
    have h2 := gStep_len_ge p q (slot (baseOf P))
    have h3 := placed_len_ge (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))
    have hlen : P.length = (stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  have hq : q ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 q
    have h2 := gStep_len_ge p q (slot (baseOf P))
    have h3 := placed_len_ge (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))
    have hlen : P.length = (stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  have hr : r ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 r
    have h2 := placed_len_ge (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))
    have hlen : P.length = (stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  let f₀ := goodBaseFuel (baseOf P)
  let c₀ := Nat.pair p.code (Nat.pair q.code (Nat.pair r.code f₀))
  have hc₀ : c₀ < indexFuel P :=
    pair_lt_pairBound (le_listMaxBy Src.code hp)
      (pair_lt_pairBound (le_listMaxBy Src.code hq)
        (pair_lt_pairBound (le_listMaxBy Src.code hr) le_rfl).le).le
  refine ⟨c₀, hc₀, ?_⟩
  simp only [c₀, Nat.unpair_pair, Src.ofNat_code p _ le_rfl, Src.ofNat_code q _ le_rfl,
    Src.ofNat_code r _ le_rfl]
  unfold indexTry
  rw [if_pos ⟨lp, lq, lr, goodBase_fuel_spec gb, eP⟩]
  rfl

/-- **`IndexClosing` is unconditionally decidable.** -/
def decIndexClosing : DecidablePred IndexClosing := fun P =>
  match h : indexTwin P (indexFuel P) with
  | none => isFalse (by
      rintro ⟨n, Q, hn, _⟩
      have hQ := (indexTwin_exists_iff P Q).mp ⟨n, hn⟩
      rw [h] at hQ
      cases hQ)
  | some Q =>
    have hvr : Valid Q ∧ Ranked Q := by
      obtain ⟨c, hc⟩ := firstSome_some h
      exact indexTry_valid_ranked hc
    match decCompositeInput hvr.1 hvr.2 with
    | isTrue hC => isTrue ⟨indexFuel P, Q, h, hC⟩
    | isFalse hC => isFalse (by
        rintro ⟨n, Q', hn, hC'⟩
        have hQ' := (indexTwin_exists_iff P Q').mp ⟨n, hn⟩
        rw [h] at hQ'
        cases Option.some.inj hQ'
        exact hC hC')

def readFuel (P : Pat) : ℕ :=
  pairBound (maxSrcCode P.length) (goodBaseFuel (baseOf P))

theorem readTry_valid_ranked {P Q : Pat} {p : Src} {f : ℕ}
    (h : readTry P p f = some Q) : Valid Q ∧ Ranked Q := by
  unfold readTry at h
  split_ifs at h with cond
  obtain ⟨lp, gb, _⟩ := cond
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨z, hU, eU, lU⟩ := goodBase_sound gb
  have c2 := reader_twin hV.position epsilon_jump hU eU lU
  rw [← Option.some.inj h]
  exact ⟨c2.root.valid, ⟨_, c2.rank⟩⟩

theorem readTwin_exists_iff (P Q : Pat) :
    (∃ n, readTwin P n = some Q) ↔ readTwin P (readFuel P) = some Q := by
  refine firstSome_exists_iff fun c hc => ?_
  let p := Src.ofNat c.unpair.1 c.unpair.1
  let f := c.unpair.2
  have hc' : readTry P p f = some Q := hc
  unfold readTry at hc'
  split_ifs at hc' with cond
  obtain ⟨lp, gb, eP⟩ := cond
  have hp : p ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 p
    have h2 := withReader_len_ge (Src.im4 epsStep p) (slot (baseOf P))
    have hlen : P.length = (stem ++ closeAt (baseOf P) (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  let f₀ := goodBaseFuel (baseOf P)
  let c₀ := Nat.pair p.code f₀
  have hc₀ : c₀ < readFuel P :=
    pair_lt_pairBound (le_listMaxBy Src.code hp) le_rfl
  refine ⟨c₀, hc₀, ?_⟩
  simp only [c₀, Nat.unpair_pair, Src.ofNat_code p _ le_rfl]
  unfold readTry
  rw [if_pos ⟨lp, goodBase_fuel_spec gb, eP⟩]
  rfl

/-- **`ReaderClosing` is unconditionally decidable.** -/
def decReaderClosing : DecidablePred ReaderClosing := fun P =>
  match h : readTwin P (readFuel P) with
  | none => isFalse (by
      rintro ⟨n, Q, hn, _⟩
      have hQ := (readTwin_exists_iff P Q).mp ⟨n, hn⟩
      rw [h] at hQ
      cases hQ)
  | some Q =>
    have hvr : Valid Q ∧ Ranked Q := by
      obtain ⟨c, hc⟩ := firstSome_some h
      exact readTry_valid_ranked hc
    match decCompositeInput hvr.1 hvr.2 with
    | isTrue hC => isTrue ⟨readFuel P, Q, h, hC⟩
    | isFalse hC => isFalse (by
        rintro ⟨n, Q', hn, hC'⟩
        have hQ' := (readTwin_exists_iff P Q').mp ⟨n, hn⟩
        rw [h] at hQ'
        cases Option.some.inj hQ'
        exact hC hC')

def exprFuel (P : Pat) : ℕ :=
  let s := maxSrcCode P.length
  pairBound s (pairBound s (pairBound (goodBaseFuel (baseOf P)) (maxSegCode P.length)))

theorem exprTry_valid_ranked {P Q : Pat} {p q : Src} {fu : ℕ} {e : SegE Unit}
    (h : exprTry P p q fu e = some Q) : Valid Q ∧ Ranked Q := by
  unfold exprTry at h
  split_ifs at h with cond
  obtain ⟨lp, lq, gb, _⟩ := cond
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  obtain ⟨z, hU, eU, lU⟩ := goodBase_sound gb
  obtain ⟨_, c2⟩ := expr_twin (linked_level hV hW epsilon_jump) e hU eU lU
  rw [← Option.some.inj h]
  exact ⟨c2.root.valid, ⟨_, c2.rank⟩⟩

theorem exprTwin_exists_iff (P Q : Pat) :
    (∃ n, exprTwin P n = some Q) ↔ exprTwin P (exprFuel P) = some Q := by
  refine firstSome_exists_iff fun c hc => ?_
  let p := Src.ofNat c.unpair.1 c.unpair.1
  let q := Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1
  let fu := c.unpair.2.unpair.2.unpair.1
  let e := SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2.unpair.2 c.unpair.2.unpair.2.unpair.2
  have hc' : exprTry P p q fu e = some Q := hc
  unfold exprTry at hc'
  split_ifs at hc' with cond
  obtain ⟨lp, lq, gb, eP⟩ := cond
  let e' := segNorm e
  have hden : e'.den (fun _ => gStep p q) (slot (baseOf P)) =
      e.den (fun _ => gStep p q) (slot (baseOf P)) := congrFun (segNorm_den _ e) _
  have hp : p ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 p
    have h2 := segE_unit_gStep_len_ge p q (slot (baseOf P)) e
    have hlen : P.length = (stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  have hq : q ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 q
    have h2 := segE_unit_gStep_len_ge p q (slot (baseOf P)) e
    have hlen : P.length = (stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  have he' : e' ∈ segBySz [()] P.length := by
    refine mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit e') ?_
    have h1 := segSz_le_den (A := fun (_ : Unit) => gStep p q) (fun _ j => by
      have := gStep_len_ge p q j
      omega) e' (slot (baseOf P))
    rw [hden] at h1
    have hlen : P.length = (stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [List.length_append, closeAt_len] at hlen
    omega
  let fu₀ := goodBaseFuel (baseOf P)
  let c₀ := Nat.pair p.code (Nat.pair q.code (Nat.pair fu₀ (segCode e')))
  have hc₀ : c₀ < exprFuel P :=
    pair_lt_pairBound (le_listMaxBy Src.code hp)
      (pair_lt_pairBound (le_listMaxBy Src.code hq)
        (pair_lt_pairBound le_rfl (le_listMaxBy segCode he')).le).le
  refine ⟨c₀, hc₀, ?_⟩
  simp only [c₀, Nat.unpair_pair, Src.ofNat_code p _ le_rfl, Src.ofNat_code q _ le_rfl,
    segCode_spec e' _ le_rfl]
  unfold exprTry
  rw [if_pos ⟨lp, lq, goodBase_fuel_spec gb, by rw [hden]; exact eP⟩]
  rfl

/-- **`ExprClosing` is unconditionally decidable.** -/
def decExprClosing : DecidablePred ExprClosing := fun P =>
  match h : exprTwin P (exprFuel P) with
  | none => isFalse (by
      rintro ⟨n, Q, hn, _⟩
      have hQ := (exprTwin_exists_iff P Q).mp ⟨n, hn⟩
      rw [h] at hQ
      cases hQ)
  | some Q =>
    have hvr : Valid Q ∧ Ranked Q := by
      obtain ⟨c, hc⟩ := firstSome_some h
      exact exprTry_valid_ranked hc
    match decCompositeInput hvr.1 hvr.2 with
    | isTrue hC => isTrue ⟨exprFuel P, Q, h, hC⟩
    | isFalse hC => isFalse (by
        rintro ⟨n, Q', hn, hC'⟩
        have hQ' := (exprTwin_exists_iff P Q').mp ⟨n, hn⟩
        rw [h] at hQ'
        cases Option.some.inj hQ'
        exact hC hC')

/-! ### 4.4 The 7 `TreeIn`-subsumed clauses: `InnerG`, `InnerW`, `EpsG`, `FixG`, `SameG`, `WordG`, `AllW` -/

theorem innerG_iff (P : Pat) :
    InnerG P ↔
      P = innerTape (baseOf P).dropLast ∧
      (describe (epsStep 5) (stem ++ (baseOf P).dropLast)).isSome = true := by
  constructor
  · rintro ⟨U, w, rfl, hw⟩
    rw [inner_base U]
    exact ⟨rfl, by rw [hw]; rfl⟩
  · rintro ⟨hP, hsome⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨(baseOf P).dropLast, w, hP, hw⟩

/-- **`InnerG` is unconditionally decidable.** -/
def decInnerG : DecidablePred InnerG := fun P =>
  @decidable_of_iff _ _ (innerG_iff P).symm (by infer_instance)

theorem innerW_iff (P : Pat) :
    InnerW P ↔
      ∃ m ≤ P.length,
        ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = innerTapeG ((P.drop 3).take m) p q ∧
          recognized epsStep (stem ++ (P.drop 3).take m) = true := by
  constructor
  · rintro ⟨U, p, q, lp, lq, rfl, hrec⟩
    have htake : ((innerTapeG U p q).drop 3).take U.length = U := inner_take U p q
    refine ⟨U.length, ?_, p, mem_srcsBySize ?_, q, mem_srcsBySize ?_, lp, lq, ?_, ?_⟩
    · simp only [innerTapeG, List.length_append, closeAt_len]
      omega
    · have h1 := srcSize_le_im4 p
      have h2 := gStep_len_ge p q (slot U)
      simp only [innerTapeG, List.length_append, closeAt_len]
      omega
    · have h1 := srcSize_le_im4 q
      have h2 := gStep_len_ge p q (slot U)
      simp only [innerTapeG, List.length_append, closeAt_len]
      omega
    · rw [htake]
    · rw [htake]; exact hrec
  · rintro ⟨m, _, p, _, q, _, lp, lq, hP, hrec⟩
    exact ⟨(P.drop 3).take m, p, q, lp, lq, hP, hrec⟩

/-- **`InnerW` is unconditionally decidable.** -/
def decInnerW : DecidablePred InnerW := fun P =>
  @decidable_of_iff _ _ (innerW_iff P).symm (by infer_instance)

theorem epsG_iff (P : Pat) :
    EpsG P ↔
      (describe (epsStep 5) (stem ++ baseOf P)).isSome = true ∧
      ∃ e ∈ segBySz [()] P.length,
        P = stem ++ closeAt (baseOf P) (e.den (fun _ => epsStep) (slot (baseOf P))) := by
  constructor
  · rintro ⟨U, e, w, rfl, hw⟩
    have hb : baseOf (stem ++ closeAt U (e.den (fun _ => epsStep) (slot U))) = U := baseOf_close U _
    rw [hb]
    refine ⟨by rw [hw]; rfl, segNorm e, ?_, ?_⟩
    · refine mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit _) ?_
      have h1 := segSz_le_den (fun (_ : Unit) j => epsStep_pos j) (segNorm e) (slot U)
      rw [congrFun (segNorm_den _ e) _] at h1
      simp only [List.length_append, closeAt_len]
      omega
    · rw [congrFun (segNorm_den _ e) _]
  · rintro ⟨hsome, e, _, hP⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨baseOf P, e, w, hP, hw⟩

/-- **`EpsG` is unconditionally decidable.** -/
def decEpsG : DecidablePred EpsG := fun P =>
  @decidable_of_iff _ _ (epsG_iff P).symm (by infer_instance)

theorem fixG_iff (P : Pat) :
    FixG P ↔
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length, ∃ e ∈ segBySz [()] P.length,
        p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
        P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
        (describe (epsStep 5) (stem ++ baseOf P)).any (fun w => fixedTest w p q) = true := by
  constructor
  · rintro ⟨U, p, q, e, w, lp, lq, rfl, hw, hft⟩
    have hb : baseOf (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) = U := baseOf_close U _
    rw [hb]
    refine ⟨p, mem_srcsBySize ?_, q, mem_srcsBySize ?_, segNorm e, ?_, lp, lq, ?_, ?_⟩
    · have h1 := srcSize_le_im4 p
      have h2 := segE_unit_gStep_len_ge p q (slot U) e
      simp only [List.length_append, closeAt_len]
      omega
    · have h1 := srcSize_le_im4 q
      have h2 := segE_unit_gStep_len_ge p q (slot U) e
      simp only [List.length_append, closeAt_len]
      omega
    · refine mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit _) ?_
      have h1 := segSz_le_den (A := fun (_ : Unit) => gStep p q) (fun _ j => by
        have := gStep_len_ge p q j
        omega) (segNorm e) (slot U)
      rw [congrFun (segNorm_den _ e) _] at h1
      simp only [List.length_append, closeAt_len]
      omega
    · rw [congrFun (segNorm_den _ e) _]
    · rw [hw]; exact hft
  · rintro ⟨p, _, q, _, e, _, lp, lq, hP, hany⟩
    cases hw : describe (epsStep 5) (stem ++ baseOf P) with
    | none => rw [hw] at hany; cases hany
    | some w =>
      rw [hw] at hany
      exact ⟨baseOf P, p, q, e, w, lp, lq, hP, hw, hany⟩

/-- **`FixG` is unconditionally decidable.** -/
def decFixG : DecidablePred FixG := fun P =>
  @decidable_of_iff _ _ (fixG_iff P).symm (by infer_instance)

theorem sameG_iff (P : Pat) :
    SameG P ↔
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length, ∃ e ∈ segBySz [()] P.length,
        p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
        P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
        (match describe (epsStep 5) (stem ++ baseOf P) with
         | some (.move 0 u v _) =>
           decide (cmpExpr u (form p.term) = .eq) && decide (cmpExpr v (form q.term) = .eq)
         | _ => false) = true := by
  constructor
  · rintro ⟨U, p, q, e, u, v, s, lp, lq, rfl, hw, cu, cv⟩
    have hb : baseOf (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) = U := baseOf_close U _
    rw [hb]
    refine ⟨p, mem_srcsBySize ?_, q, mem_srcsBySize ?_, segNorm e, ?_, lp, lq, ?_, ?_⟩
    · have h1 := srcSize_le_im4 p
      have h2 := segE_unit_gStep_len_ge p q (slot U) e
      simp only [List.length_append, closeAt_len]
      omega
    · have h1 := srcSize_le_im4 q
      have h2 := segE_unit_gStep_len_ge p q (slot U) e
      simp only [List.length_append, closeAt_len]
      omega
    · refine mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit _) ?_
      have h1 := segSz_le_den (A := fun (_ : Unit) => gStep p q) (fun _ j => by
        have := gStep_len_ge p q j
        omega) (segNorm e) (slot U)
      rw [congrFun (segNorm_den _ e) _] at h1
      simp only [List.length_append, closeAt_len]
      omega
    · rw [congrFun (segNorm_den _ e) _]
    · rw [hw]
      simp only [cu, cv, decide_true, Bool.and_self]
  · rintro ⟨p, _, q, _, e, _, lp, lq, hP, hm⟩
    cases hw : describe (epsStep 5) (stem ++ baseOf P) with
    | none => rw [hw] at hm; cases hm
    | some expr =>
      cases expr with
      | seed => rw [hw] at hm; cases hm
      | move st u v s =>
        cases st with
        | zero =>
          rw [hw] at hm
          obtain ⟨cu, cv⟩ := Bool.and_eq_true_iff.mp hm
          exact ⟨baseOf P, p, q, e, u, v, s, lp, lq, hP, hw,
            of_decide_eq_true cu, of_decide_eq_true cv⟩
        | succ _ => rw [hw] at hm; cases hm

/-- **`SameG` is unconditionally decidable.** -/
def decSameG : DecidablePred SameG := fun P =>
  @decidable_of_iff _ _ (sameG_iff P).symm (by infer_instance)

theorem wordG_iff (P : Pat) :
    WordG P ↔
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
        ∃ e ∈ segBySz (none :: (srcsBySize P.length).map some) P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))) ∧
          (match describe (epsStep 5) (stem ++ baseOf P) with
           | some (.move 0 u v _) =>
             decide (cmpExpr u (form p.term) = .eq) && decide (cmpExpr v (form q.term) = .eq)
           | _ => false) = true := by
  constructor
  · rintro ⟨U, p, q, e, u, v, s, lp, lq, rfl, hw, cu, cv⟩
    have hb : baseOf (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))) = U :=
      baseOf_close U _
    rw [hb]
    have hplen : srcSize p + srcSize q ≤
        (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))).length := by
      have h1 := segE_gStep_len_ge p q (slot U) e
      have h2 := srcSize_le_im4 p
      have h3 := srcSize_le_im4 q
      simp only [List.length_append, closeAt_len]
      omega
    let L := (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))).length
    let e' := segNormOpt e
    have hden : e'.den (advAtoms (gStep p q) LX) (slot U) =
        e.den (advAtoms (gStep p q) LX) (slot U) := congrFun (segNormOpt_den (gStep p q) e) _
    have he' : e' ∈ segBySz (none :: (srcsBySize L).map some) L := by
      refine mem_segBySz_complete (segNormOpt_isNorm e) ?_ ?_
      · refine segNormOpt_atomsIn (L := gStep p q) e (slot U) ?_
        rw [hden]
        simp only [L, List.length_append, closeAt_len]
        omega
      · have h1 := segSz_le_den (A := advAtoms (gStep p q) LX)
          (fun a j => advAtoms_pos p q a j) e' (slot U)
        rw [hden] at h1
        simp only [L, List.length_append, closeAt_len]
        omega
    refine ⟨p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega), e', he', lp, lq,
      by rw [hden], ?_⟩
    rw [hw]
    simp only [cu, cv, decide_true, Bool.and_self]
  · rintro ⟨p, _, q, _, e, _, lp, lq, hP, hm⟩
    cases hw : describe (epsStep 5) (stem ++ baseOf P) with
    | none => rw [hw] at hm; cases hm
    | some expr =>
      cases expr with
      | seed => rw [hw] at hm; cases hm
      | move st u v s =>
        cases st with
        | zero =>
          rw [hw] at hm
          obtain ⟨cu, cv⟩ := Bool.and_eq_true_iff.mp hm
          exact ⟨baseOf P, p, q, e, u, v, s, lp, lq, hP, hw,
            of_decide_eq_true cu, of_decide_eq_true cv⟩
        | succ _ => rw [hw] at hm; cases hm

/-- **`WordG` is unconditionally decidable.** -/
def decWordG : DecidablePred WordG := fun P =>
  @decidable_of_iff _ _ (wordG_iff P).symm (by infer_instance)

theorem allW_iff (P : Pat) :
    AllW P ↔
      recognized epsStep (stem ++ baseOf P) = true ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
        ∃ e ∈ segBySz (none :: (srcsBySize P.length).map some) P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))) := by
  constructor
  · rintro ⟨U, p, q, e, lp, lq, rfl, hrec⟩
    have hb : baseOf (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))) = U :=
      baseOf_close U _
    rw [hb]
    have hplen : srcSize p + srcSize q ≤
        (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))).length := by
      have h1 := segE_gStep_len_ge p q (slot U) e
      have h2 := srcSize_le_im4 p
      have h3 := srcSize_le_im4 q
      simp only [List.length_append, closeAt_len]
      omega
    let L := (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))).length
    let e' := segNormOpt e
    have hden : e'.den (advAtoms (gStep p q) LX) (slot U) =
        e.den (advAtoms (gStep p q) LX) (slot U) := congrFun (segNormOpt_den (gStep p q) e) _
    have he' : e' ∈ segBySz (none :: (srcsBySize L).map some) L := by
      refine mem_segBySz_complete (segNormOpt_isNorm e) ?_ ?_
      · refine segNormOpt_atomsIn (L := gStep p q) e (slot U) ?_
        rw [hden]
        simp only [L, List.length_append, closeAt_len]
        omega
      · have h1 := segSz_le_den (A := advAtoms (gStep p q) LX)
          (fun a j => advAtoms_pos p q a j) e' (slot U)
        rw [hden] at h1
        simp only [L, List.length_append, closeAt_len]
        omega
    exact ⟨hrec, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega), e', he', lp, lq,
      by rw [hden]⟩
  · rintro ⟨hrec, p, _, q, _, e, _, lp, lq, hP⟩
    exact ⟨baseOf P, p, q, e, lp, lq, hP, hrec⟩

/-- **`AllW` is unconditionally decidable.** -/
def decAllW : DecidablePred AllW := fun P =>
  @decidable_of_iff _ _ (allW_iff P).symm (by infer_instance)

/-! ## Section 5: Exact reduction of `RestK` and `OrdR` to `(ClosingG, ExprG, IndexG)` -/

/-! ### 5.1 Reduction of `TwiceClosing` to `ClosingG` -/

def twiceFuel (P : Pat) : ℕ :=
  let s := maxSrcCode P.length
  pairBound s (pairBound s (goodBaseFuel (baseOf P)))

theorem twiceTwin_exists_iff (P Q : Pat) :
    (∃ n, twiceTwin P n = some Q) ↔ twiceTwin P (twiceFuel P) = some Q := by
  refine firstSome_exists_iff fun c hc => ?_
  let p := Src.ofNat c.unpair.1 c.unpair.1
  let q := Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1
  let fu := c.unpair.2.unpair.2
  have hc' : twiceTry P p q fu = some Q := hc
  unfold twiceTry at hc'
  split_ifs at hc' with cond
  obtain ⟨lp, lq, gb, eP⟩ := cond
  have hp : p ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 p
    have h2 := gStep_len_ge p q (slot (baseOf P))
    have hlen : P.length = (stem ++ closeAt (baseOf P) (two (gStep p q) (gStep p q) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [two, List.length_append, closeAt_len] at hlen
    omega
  have hq : q ∈ srcsBySize P.length := by
    refine mem_srcsBySize ?_
    have h1 := srcSize_le_im4 q
    have h2 := gStep_len_ge p q (slot (baseOf P))
    have hlen : P.length = (stem ++ closeAt (baseOf P) (two (gStep p q) (gStep p q) (slot (baseOf P)))).length := congrArg List.length eP
    simp only [two, List.length_append, closeAt_len] at hlen
    omega
  let fu₀ := goodBaseFuel (baseOf P)
  let c₀ := Nat.pair p.code (Nat.pair q.code fu₀)
  have hc₀ : c₀ < twiceFuel P :=
    pair_lt_pairBound (le_listMaxBy Src.code hp)
      (pair_lt_pairBound (le_listMaxBy Src.code hq) le_rfl).le
  refine ⟨c₀, hc₀, ?_⟩
  simp only [c₀, Nat.unpair_pair, Src.ofNat_code p _ le_rfl, Src.ofNat_code q _ le_rfl]
  unfold twiceTry
  rw [if_pos ⟨lp, lq, goodBase_fuel_spec gb, eP⟩]
  rfl

/-- **`TwiceClosing` is decidable given a decision procedure for `ClosingG`.** -/
def decTwiceClosing (dC : DecidablePred ClosingG) : DecidablePred TwiceClosing := fun P =>
  match h : twiceTwin P (twiceFuel P) with
  | none => isFalse (by
      rintro ⟨n, Q, hn, _⟩
      have hQ := (twiceTwin_exists_iff P Q).mp ⟨n, hn⟩
      rw [h] at hQ
      cases hQ)
  | some Q =>
    match dC Q with
    | isTrue hCG => isTrue ⟨twiceFuel P, Q, h, hCG⟩
    | isFalse hCG => isFalse (by
        rintro ⟨n, Q', hn, hCG'⟩
        have hQ' := (twiceTwin_exists_iff P Q').mp ⟨n, hn⟩
        rw [h] at hQ'
        cases Option.some.inj hQ'
        exact hCG hCG')

/-! ### 5.2 Exact reduction of `Covered13`, `RestK`, and `OrdR` -/

/-- **`Covered13` reduces completely to `(ClosingG, ExprG, IndexG)`.** -/
def decCovered13_of (dC : DecidablePred ClosingG) (dE : DecidablePred ExprG)
    (dI : DecidablePred IndexG) : DecidablePred Covered13 := fun P => by
  unfold Covered13 Covered12 Covered11 Covered10 Covered9 Covered8 Covered7 Covered6
    Covered5 Covered4 Covered3
  haveI := dC P
  haveI := dE P
  haveI := dI P
  haveI := decSelfClosing P
  haveI := decIndexClosing P
  haveI := decReaderClosing P
  haveI := decTwiceClosing dC P
  haveI := decExprClosing P
  haveI := decSameG P
  haveI := decWordG P
  haveI := decEpsG P
  haveI := decInnerG P
  haveI := decEpsC P
  haveI := decInnerC P
  haveI := decFixG P
  haveI := decAllW P
  haveI := decInnerW P
  infer_instance

/-- **`RestK` reduces completely to `(ClosingG, ExprG, IndexG)`.** -/
def decRestK_of (dC : DecidablePred ClosingG) (dE : DecidablePred ExprG)
    (dI : DecidablePred IndexG) : DecidablePred RestK := fun P => by
  unfold RestK
  haveI := decCovered13_of dC dE dI P
  haveI := decChainIn P
  haveI := decSelfClosing P
  haveI := decReadIn P
  infer_instance

/-- **`OrdR` on valid ranked tapes reduces completely to `(ClosingG, ExprG, IndexG)`.** -/
def decOrdR_of (dC : DecidablePred ClosingG) (dE : DecidablePred ExprG)
    (dI : DecidablePred IndexG) {P : Pat} (v : Valid P) (r : Ranked P) :
    Decidable (OrdR P) :=
  decOrdR (decRestK_of dC dE dI) v r

/-! ### 5.3 Structural simplification: the 7 `TreeIn` clauses drop out of `OrdR` -/

/-- The 10 non-`TreeIn` clauses of `Covered13`. -/
def CoveredCore (P : Pat) : Prop :=
  (ClosingG P ∨ SelfClosing P ∨ IndexClosing P ∨ ReaderClosing P) ∨
  TwiceClosing P ∨ ExprClosing P ∨ ExprG P ∨ IndexG P ∨ EpsC P ∨ InnerC P

/-- The trimmed residue dropping all 7 `TreeIn`-subsumed clauses (`InnerG`, `InnerW`, `EpsG`,
`FixG`, `SameG`, `WordG`, `AllW`). -/
def RestCore (P : Pat) : Prop :=
  Raw.case P = .limit ∧ CoveredCore P ∧ (ChainIn P ∨ SelfClosing P ∨ ReadIn P)

theorem coveredCore_to_covered13 {P : Pat} (h : CoveredCore P) : Covered13 P := by
  rcases h with h3 | h4 | h5 | h6 | h7 | h10e | h10i
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h3)))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h4)))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h5))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h6)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h7))))))
  · exact .inl (.inl (.inl (.inr (.inr (.inr (.inl h10e))))))
  · exact .inl (.inl (.inl (.inr (.inr (.inr (.inr h10i))))))

theorem wideK_or_restK_iff_core (P : Pat) :
    (WideK P ∨ RestK P) ↔ (WideK P ∨ RestCore P) := by
  have rec' : ∀ {U : Pat}, recognized epsStep (stem ++ U) = true → GenBase U :=
    fun h => (SymBase.mixed h).gen
  have des : ∀ {U : Pat} {w : Expr}, describe (epsStep 5) (stem ++ U) = some w → GenBase U :=
    fun h => rec' (Option.isSome_iff_exists.mpr ⟨_, h⟩)
  constructor
  · rintro (hW | ⟨hlim, hC, hR⟩)
    · exact .inl hW
    · rcases hC with h12 | ⟨U, p, q, lp, lq, e, r⟩
      swap; · exact .inl (.inl ((rec' r).row (.inner p q lp lq) e))
      rcases h12 with h11 | ⟨U, p, q, w, lp, lq, e, r⟩
      swap; · exact .inl (.inl ((rec' r).row (.step p q w lp lq) e))
      rcases h11 with h10 | ⟨U, p, q, w, _, lp, lq, e, r, _⟩
      swap; · exact .inl (.inl ((des r).row (.word w lp lq) e))
      rcases h10 with h9 | ⟨U, w, _, e, r⟩ | ⟨U, _, e, r⟩ | hEpsC | hInnerC
      · rcases h9 with h8 | ⟨U, p, q, w, _, _, _, lp, lq, e, r, _⟩
        swap; · exact .inl (.inl ((des r).row (.step p q w lp lq) e))
        rcases h8 with h7 | ⟨U, p, q, w, _, _, _, lp, lq, e, r, _⟩
        swap; · exact .inl (.inl ((des r).row (.word w lp lq) e))
        rcases h7 with h6 | hIndexG
        swap; · exact .inr ⟨hlim, .inr (.inr (.inr (.inr (.inl hIndexG)))), hR⟩
        rcases h6 with h5 | hExprG
        swap; · exact .inr ⟨hlim, .inr (.inr (.inr (.inl hExprG))), hR⟩
        rcases h5 with h4 | hExprC
        swap; · exact .inr ⟨hlim, .inr (.inr (.inl hExprC)), hR⟩
        rcases h4 with h3 | hTwice
        swap; · exact .inr ⟨hlim, .inr (.inl hTwice), hR⟩
        exact .inr ⟨hlim, .inl h3, hR⟩
      · exact .inl (.inl ((des r).row (.eps w) e))
      · exact .inl (.inl ((des r).row .epsInner e))
      · exact .inr ⟨hlim, .inr (.inr (.inr (.inr (.inr (.inl hEpsC))))), hR⟩
      · exact .inr ⟨hlim, .inr (.inr (.inr (.inr (.inr (.inr hInnerC))))), hR⟩
  · rintro (hW | ⟨hlim, hC, hR⟩)
    · exact .inl hW
    · exact .inr ⟨hlim, coveredCore_to_covered13 hC, hR⟩

/-- **`OrdR` is unchanged when dropping the 7 `TreeIn` clauses from `RestK`.** -/
theorem ordR_iff_core (P : Pat) :
    OrdR P ↔ RoadCrossRoot.Joint.JointInput (fun Q => WideK Q ∨ RestCore Q) P :=
  ⟨fun h => h.mono fun Q hQ => (wideK_or_restK_iff_core Q).mp hQ,
   fun h => h.mono fun Q hQ => (wideK_or_restK_iff_core Q).mpr hQ⟩

/-! ### 5.4 Rank-level bound on `m` in `ClosingG`, `ExprG`, and `IndexG` -/

/-- Any witness `(m, k)` for the shared rank side-condition of `ClosingG`, `ExprG`, and `IndexG`
has `m` bounded by `max M (p.lv4.getD 0)` whenever the base rank `z` lies below `zr εF M`;
moreover, in the `lvOK` branch both `m` and `k` are uniquely determined (`k = 0`, `p.lv4 = some m`). -/
theorem level_m_bound {p q : Src} {m k M : ℕ} {z zB : O}
    (lp : p.lv4.isSome = true)
    (rzB : HasRankRaw (stem ++ gBase p m k) zB)
    (hzM : z < zr εF M)
    (hlo : zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z)) :
    (m < M) ∨ (k = 0 ∧ p.lv4 = some m) := by
  rcases hlo with hle | ⟨hlv, _⟩
  · left
    obtain ⟨hV, _⟩ := src_base lp
    have hB : Block (gBase p m k) (rB εF (p.term.rank (fun a => ε_ a)) m k) :=
      seqB_block epsilon_jump hV m k
    have heq : zB = rB εF (p.term.rank (fun a => ε_ a)) m k :=
      hasRankRaw_unique rzB hB.rank
    have hge : zr εF (m + 1) ≤ zB := by
      rw [heq]
      exact rB_ge epsilon_jump _ m k
    have hlt : zr εF (m + 1) < zr εF M := lt_of_le_of_lt (hge.trans hle) hzM
    by_contra hnot
    have hMm : M ≤ m + 1 := by omega
    exact not_lt.mpr (zr_mono epsilon_jump hMm) hlt
  · right
    have hsp := lvOK_spec hlv
    exact ⟨hsp.1, hsp.2.1⟩

end LogicUnity.CrossRepo.GeminiCrossRootRestDecide

#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decCompositeInput
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decSelfClosing
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decChained
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decGoodBase
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decGenBase
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decChainIn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decReadIn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decInnerC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decEpsC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decIndexClosing
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decReaderClosing
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decExprClosing
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decInnerG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decInnerW
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decEpsG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decFixG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decSameG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decWordG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decAllW
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decTwiceClosing
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decCovered13_of
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decRestK_of
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decOrdR_of
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.ordR_iff_core
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide.level_m_bound
