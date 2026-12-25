import LogicUnity.CrossRepo.RoadCrossRootOrdETest
import LogicUnity.CrossRepo.RoadCrossRootLimitEntriesCalls

/-!
# CROSS-ROOT: A call that leads out of `OrdE`

Resolves `HANDOVER.md` §8(b) (part of blocked Row 1 / Queue target `CROSS-ROOT`):
proves in Lean that call 0 of the 24-row `OrdW` limit tape `stem ++ Entry.insU`,
namely `stem ++ Entry.insV`, does not belong to `OrdE`.

Architecture:
* `list_cls` and `to_leafA` follow `limit-entries/scratch/DraftOut.lean`: any table
  `(rb, rw')` of `no` answers self-confirmed by one step of `(stepB, stepW)` is sound
  against `In L`.
* The 8 blocks `b0..b7` in `eight` share a common 21-row prefix (and longer shared
  prefixes up to 25 rows among `b0..b4`). By factoring `one_step` through prefix
  sharing and splitting `b0` into small ranges of `i`, every `decide +kernel` check
  covers at most ~85 pairs and compiles well within memory limits.
* `insV_out` and `call_leads_out` conclude `¬ OrdE (stem ++ Entry.insV)` and exhibit
  the witness pair `(stem ++ Entry.insU, stem ++ Entry.insV)`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootOrdECallOut

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back
  (Pre Five preB preB_iff next5 next5_iff Sits askP askP_eq)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour
  (In Law cat lap BlkE OrdE)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour.Obj
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (tall tall_child)

variable {U V W A X T P : Pat} {x : O} {j k : ℕ} {L : Pat → Prop} {lf : Pat → Bool}

/-- Every `no` answer of two tables `(rb, rw')` is sound if one step of the test confirms it. -/
theorem list_cls (iff : ∀ U, lf U = true ↔ L U)
    (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF)
    {rb : Pat → Ans3} {rw' : Pat → Pat → Ans3}
    (hb : ∀ U, rb U = some false → stepB rb rw' lf U = some false)
    (hw : ∀ A V, rw' A V = some false → stepW rb rw' A V = some false)
    {o : OutsideFour.Obj} (h : In L o) :
    match o with
    | bl U => rb U ≠ some false
    | wo T => ∀ A, 0 < A.length → rw' A (T (slot A)) ≠ some false := by
  have b0 : ∀ {U}, In L (bl U) → rb U = some false →
      lf U = false ∧ (∀ i < U.length, cutT rb rw' U i = some false) ∧
        fiveT rb U = some false := by
    intro U b h
    obtain ⟨x, b, _⟩ := b.low ok
    replace h := hb _ h
    rw [stepB, if_pos (preB_iff.mpr (.of b))] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a, h⟩ := Ans3.or_no h
    exact ⟨Bool.eq_false_iff.mpr e, fun c l => anyT_no a c l, h⟩
  have w0 : ∀ {A V}, rw' A V = some false →
      V ≠ [BOGainMultiplication.stub (slot A)] ∧
      partT rb 0 A V = some false ∧ partT rb 1 A V = some false ∧
      ifT (isCap (slot A) V) (rw' A V.dropLast) = some false ∧
      ifT (isLap (slot A) V) (rw' A V.dropLast.dropLast) = some false ∧
      ∀ i < V.length, catT rw' A V i = some false := by
    intro A V h
    replace h := hw _ _ h
    rw [stepW] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a, h⟩ := Ans3.or_no h
    obtain ⟨b, h⟩ := Ans3.or_no h
    obtain ⟨c, h⟩ := Ans3.or_no h
    obtain ⟨d, h⟩ := Ans3.or_no h
    exact ⟨e, a, b, c, d, fun c l => anyT_no h c l⟩
  have part : ∀ (p : ℕ) {V A}, 0 < V.length → (rb V ≠ some false) →
      partT rb p A (relabel p (slot A - 4) V) ≠ some false := by
    intro p V A l iv h
    rw [OrdETest.slot_len] at h
    have q := ifT_no h ⟨by rw [← List.length_pos_iff]; simpa [relabel] using l,
      by rw [RoadCrossRoot.Compose.Tm.unlayer_relabel]⟩
    rw [RoadCrossRoot.Compose.Tm.unlayer_relabel] at q
    exact iv q
  induction h with
  | leaf h =>
    intro e
    have := (b0 (.leaf h) e).1
    rw [(iff _).mpr h] at this; cases this
  | @app U T u t l iu iw =>
    intro e
    have p := word_pos ok t (slot_gt l)
    have h := (b0 (.app u t l) e).2.1 U.length (by rw [List.length_append]; omega)
    have h := ifT_no h l
    rw [List.take_left, List.drop_left] at h
    rcases andT_no h with h | h
    · exact iw U l h
    · exact iu h
  | back s w iw =>
    intro e
    have h := (b0 (.back s w) e).2.2
    unfold fiveT at h
    rw [next5_iff.mpr ⟨s.isM, s.step⟩] at h
    exact iw h
  | self =>
    intro A l e
    exact (w0 e).1 rfl
  | mul v l iv =>
    intro A _ e
    exact part 0 l iv (w0 e).2.1
  | pow v l iv =>
    intro A _ e
    exact part 1 l iv (w0 e).2.2.1
  | @cat T T' t t' i1 i2 =>
    intro A l e
    have p := word_pos ok t (slot_gt l)
    have p' := word_pos ok t' (j := slot A + (T (slot A)).length) (by have := slot_gt l; omega)
    have h := (w0 e).2.2.2.2.2 (T (slot A)).length (by unfold cat; rw [List.length_append]; omega)
    have h := ifT_no h p
    unfold cat at h
    rw [List.take_left, List.drop_left] at h
    rcases andT_no h with h | h
    · exact i1 A l h
    · rw [← slot_add] at h
      exact i2 _ (by rw [List.length_append]; omega) h
  | @cap T t it =>
    intro A l e
    have p := word_pos ok t (slot_gt l)
    have q : (OutsideFour.cap T (slot A)).dropLast = T (slot A) := by simp [OutsideFour.cap]
    have h := ifT_no (w0 e).2.2.2.1 ⟨by rw [q]; exact List.length_pos_iff.mp p, by rw [q]; rfl⟩
    rw [q] at h
    exact it A l h
  | @lap T t it =>
    intro A l e
    have p := word_pos ok t (slot_gt l)
    have q : (lap T (slot A)).dropLast.dropLast = T (slot A) := by simp [lap]
    have h := ifT_no (w0 e).2.2.2.2.1 ⟨by rw [q]; exact List.length_pos_iff.mp p, by rw [q]; rfl⟩
    rw [q] at h
    exact it A l h

/-- The leaves of `OrdA` suffice as leaves of `BlkE`. -/
theorem to_leafA {o : OutsideFour.Obj} (h : In Wide.BlkA o) : In Wide.LeafA o := by
  induction h with
  | @leaf U h =>
    rcases Nat.eq_zero_or_pos U.length with e | e
    · obtain rfl := List.length_eq_zero_iff.mp e
      exact .leaf (.inl (leafCB_iff.mp (by decide +kernel)))
    · exact OutsideFour.of_blkG h e
  | app _ _ l u t => exact .app u t l
  | back s _ w => exact .back s w
  | self => exact .self
  | mul _ l v => exact .mul v l
  | pow _ l v => exact .pow v l
  | cat _ _ t t' => exact .cat t t'
  | cap _ t => exact .cap t
  | lap _ t => exact .lap t

def lfA (U : Pat) : Bool := Wide.leafBF U || Count.wideKB U

theorem lfA_iff (U : Pat) : lfA U = true ↔ Wide.LeafA U := by
  rw [← Wide.leafAB_iff]; unfold lfA Wide.leafAB; rw [Count.wideKB_eq]

/-! ## The eight blocks reached from `insV` by rule 5 -/

def pfx21 : Pat :=
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),
   ([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),
   ([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),
   ([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),
   ([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2)]

def pfx22 : Pat := pfx21 ++ [([11,20,21,24,25,26],3)]
def pfx24 : Pat := pfx22 ++ [([24,25,26,27],1),([24,25,26,27,28],2)]
def pfx25 : Pat := pfx24 ++ [([24,25,26,27,28,29],3)]

def blk0 : Pat := pfx25 ++ [([0,1,2,28,29,30],3)]
def blk1 : Pat := pfx25 ++ [([11,20,21,28,29,30],3)]
def blk2 : Pat := pfx25 ++ [([24,25,26,28,29,30],3)]
def blk3 : Pat := pfx25 ++ [([27,28,29,30],1)]
def blk4 : Pat := pfx25 ++ [([24,25,26,27,28,29,30],3)]
def blk5 : Pat := pfx24 ++ [([26,27,28,29],1)]
def blk6 : Pat := pfx22 ++ [([11,20,21,24,25,26,27],3)]
def blk7 : Pat := pfx21 ++ [([21,24,25,26],1)]

def eight : List Pat := [blk0, blk1, blk2, blk3, blk4, blk5, blk6, blk7]

def noB (U : Pat) : Ans3 := if U ∈ eight then some false else some true

/-- No beginning of one of the eight blocks ends with a word after `A`, except at three places. -/
def noW (A V : Pat) : Ans3 :=
  if (A ≠ [] ∧ V ≠ []) ∧ (A.length, V.length) ∉ [(1,1),(5,1),(5,2)] ∧
      ∃ U ∈ eight, (A ++ V).isPrefixOf U = true then
    some false
  else some true

private lemma stepB_blk0 : stepB noB noW (fun _ => false) blk0 = some false := by decide +kernel
private lemma stepB_blk1 : stepB noB noW (fun _ => false) blk1 = some false := by decide +kernel
private lemma stepB_blk2 : stepB noB noW (fun _ => false) blk2 = some false := by decide +kernel
private lemma stepB_blk3 : stepB noB noW (fun _ => false) blk3 = some false := by decide +kernel
private lemma stepB_blk4 : stepB noB noW (fun _ => false) blk4 = some false := by decide +kernel
private lemma stepB_blk5 : stepB noB noW (fun _ => false) blk5 = some false := by decide +kernel
private lemma stepB_blk6 : stepB noB noW (fun _ => false) blk6 = some false := by decide +kernel
private lemma stepB_blk7 : stepB noB noW (fun _ => false) blk7 = some false := by decide +kernel

private lemma lfA_blk0 : lfA blk0 = false := by decide +kernel
private lemma lfA_blk1 : lfA blk1 = false := by decide +kernel
private lemma lfA_blk2 : lfA blk2 = false := by decide +kernel
private lemma lfA_blk3 : lfA blk3 = false := by decide +kernel
private lemma lfA_blk4 : lfA blk4 = false := by decide +kernel
private lemma lfA_blk5 : lfA blk5 = false := by decide +kernel
private lemma lfA_blk6 : lfA blk6 = false := by decide +kernel
private lemma lfA_blk7 : lfA blk7 = false := by decide +kernel

theorem noB_step : ∀ U ∈ eight, stepB noB noW lfA U = some false := by
  intro U m
  have h0 : stepB noB noW (fun _ => false) U = some false := by
    simp only [eight, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stepB_blk0
    · exact stepB_blk1
    · exact stepB_blk2
    · exact stepB_blk3
    · exact stepB_blk4
    · exact stepB_blk5
    · exact stepB_blk6
    · exact stepB_blk7
  have l0 : lfA U = false := by
    simp only [eight, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lfA_blk0
    · exact lfA_blk1
    · exact lfA_blk2
    · exact lfA_blk3
    · exact lfA_blk4
    · exact lfA_blk5
    · exact lfA_blk6
    · exact lfA_blk7
  unfold stepB at h0 ⊢
  rwa [l0]

/-- The cases of `stepW` without the split in two. -/
def oneW (A V : Pat) : Bool :=
  decide (V ≠ [BOGainMultiplication.stub (slot A)] ∧
    partT noB 0 A V = some false ∧
    partT noB 1 A V = some false ∧
    ifT (isCap (slot A) V) (noW A V.dropLast) = some false ∧
    ifT (isLap (slot A) V) (noW A V.dropLast.dropLast) = some false)

private lemma slice_eq_of_take_eq {U W : Pat} {k i n : ℕ}
    (h : U.take k = W.take k) (hin : i + n ≤ k) :
    U.take i = W.take i ∧ (U.drop i).take n = (W.drop i).take n := by
  have h1 : U.take i = W.take i := by
    have := congrArg (List.take i) h
    simpa [List.take_take, Nat.min_eq_left (by omega : i ≤ k)] using this
  have h2 : U.take (i + n) = W.take (i + n) := by
    have := congrArg (List.take (i + n)) h
    simpa [List.take_take, Nat.min_eq_left hin] using this
  refine ⟨h1, ?_⟩
  have := congrArg (List.drop i) h2
  simpa [List.drop_take] using this

/-! ### Split kernel checks for `oneW` on `blk0` and the 7 non-shared tails -/

private lemma oneW_blk0_a :
    ∀ i < 5, ∀ n < 26, (i ≠ 0 ∧ n ≠ 0 ∧ i + n ≤ blk0.length) ∧
      (i, n) ∉ [(1,1),(5,1),(5,2)] → oneW (blk0.take i) ((blk0.drop i).take n) = true := by
  decide +kernel

private lemma oneW_blk0_b :
    ∀ i < 10, ∀ n < 26, (5 ≤ i ∧ n ≠ 0 ∧ i + n ≤ blk0.length) ∧
      (i, n) ∉ [(1,1),(5,1),(5,2)] → oneW (blk0.take i) ((blk0.drop i).take n) = true := by
  decide +kernel

private lemma oneW_blk0_c :
    ∀ i < 17, ∀ n < 26, (10 ≤ i ∧ n ≠ 0 ∧ i + n ≤ blk0.length) ∧
      (i, n) ∉ [(1,1),(5,1),(5,2)] → oneW (blk0.take i) ((blk0.drop i).take n) = true := by
  decide +kernel

private lemma oneW_blk0_d :
    ∀ i < 26, ∀ n < 26, (17 ≤ i ∧ n ≠ 0 ∧ i + n ≤ blk0.length) ∧
      (i, n) ∉ [(1,1),(5,1),(5,2)] → oneW (blk0.take i) ((blk0.drop i).take n) = true := by
  decide +kernel

private lemma oneW_blk0 :
    ∀ i < 26, ∀ n < 26, (i ≠ 0 ∧ n ≠ 0 ∧ i + n ≤ blk0.length) ∧
      (i, n) ∉ [(1,1),(5,1),(5,2)] → oneW (blk0.take i) ((blk0.drop i).take n) = true := by
  intro i hi n hn h
  by_cases h5 : i < 5
  · exact oneW_blk0_a i h5 n hn h
  · by_cases h10 : i < 10
    · exact oneW_blk0_b i h10 n hn ⟨⟨by omega, h.1.2.1, h.1.2.2⟩, h.2⟩
    · by_cases h17 : i < 17
      · exact oneW_blk0_c i h17 n hn ⟨⟨by omega, h.1.2.1, h.1.2.2⟩, h.2⟩
      · exact oneW_blk0_d i hi n hn ⟨⟨by omega, h.1.2.1, h.1.2.2⟩, h.2⟩

private lemma oneW_blk1_end :
    ∀ i < 26, i ≠ 0 → oneW (blk1.take i) ((blk1.drop i).take (26 - i)) = true := by
  decide +kernel

private lemma oneW_blk2_end :
    ∀ i < 26, i ≠ 0 → oneW (blk2.take i) ((blk2.drop i).take (26 - i)) = true := by
  decide +kernel

private lemma oneW_blk3_end :
    ∀ i < 26, i ≠ 0 → oneW (blk3.take i) ((blk3.drop i).take (26 - i)) = true := by
  decide +kernel

private lemma oneW_blk4_end :
    ∀ i < 26, i ≠ 0 → oneW (blk4.take i) ((blk4.drop i).take (26 - i)) = true := by
  decide +kernel

private lemma oneW_blk5_end :
    ∀ i < 25, i ≠ 0 → oneW (blk5.take i) ((blk5.drop i).take (25 - i)) = true := by
  decide +kernel

private lemma oneW_blk6_end :
    ∀ i < 23, i ≠ 0 → oneW (blk6.take i) ((blk6.drop i).take (23 - i)) = true := by
  decide +kernel

private lemma oneW_blk7_end :
    ∀ i < 22, i ≠ 0 → oneW (blk7.take i) ((blk7.drop i).take (22 - i)) = true := by
  decide +kernel

private lemma blk1_take25 : blk1.take 25 = blk0.take 25 := by decide
private lemma blk2_take25 : blk2.take 25 = blk0.take 25 := by decide
private lemma blk3_take25 : blk3.take 25 = blk0.take 25 := by decide
private lemma blk4_take25 : blk4.take 25 = blk0.take 25 := by decide
private lemma blk5_take24 : blk5.take 24 = blk0.take 24 := by decide
private lemma blk6_take22 : blk6.take 22 = blk0.take 22 := by decide
private lemma blk7_take21 : blk7.take 21 = blk0.take 21 := by decide

theorem one_step :
    ∀ U ∈ eight, ∀ i < 26, ∀ n < 26, (i ≠ 0 ∧ n ≠ 0 ∧ i + n ≤ U.length) ∧
      (i, n) ∉ [(1,1),(5,1),(5,2)] → oneW (U.take i) ((U.drop i).take n) = true := by
  intro U m i hi n hn h
  have hl0 : blk0.length = 26 := by decide
  simp only [eight, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact oneW_blk0 i hi n hn h
  · by_cases hle : i + n ≤ 25
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk1_take25 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk1.length = 26 := by decide
      have heq : n = 26 - i := by omega
      subst heq; exact oneW_blk1_end i hi h.1.1
  · by_cases hle : i + n ≤ 25
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk2_take25 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk2.length = 26 := by decide
      have heq : n = 26 - i := by omega
      subst heq; exact oneW_blk2_end i hi h.1.1
  · by_cases hle : i + n ≤ 25
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk3_take25 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk3.length = 26 := by decide
      have heq : n = 26 - i := by omega
      subst heq; exact oneW_blk3_end i hi h.1.1
  · by_cases hle : i + n ≤ 25
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk4_take25 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk4.length = 26 := by decide
      have heq : n = 26 - i := by omega
      subst heq; exact oneW_blk4_end i hi h.1.1
  · by_cases hle : i + n ≤ 24
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk5_take24 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk5.length = 25 := by decide
      have heq : n = 25 - i := by omega
      subst heq; exact oneW_blk5_end i (by omega) h.1.1
  · by_cases hle : i + n ≤ 22
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk6_take22 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk6.length = 23 := by decide
      have heq : n = 23 - i := by omega
      subst heq; exact oneW_blk6_end i (by omega) h.1.1
  · by_cases hle : i + n ≤ 21
    · obtain ⟨h1, h2⟩ := slice_eq_of_take_eq blk7_take21 hle
      rw [h1, h2]
      exact oneW_blk0 i hi n hn ⟨⟨h.1.1, h.1.2.1, by omega⟩, h.2⟩
    · have hl : blk7.length = 22 := by decide
      have heq : n = 22 - i := by omega
      subst heq; exact oneW_blk7_end i (by omega) h.1.1

theorem anyT_false {f : ℕ → Ans3} : ∀ n, (∀ i < n, f i = some false) → anyT f n = some false
  | 0, _ => rfl
  | n + 1, h => by
    unfold anyT
    rw [anyT_false n fun i l => h i (by omega), h n (by omega)]; rfl

/-- Of two neighbours at most one is one of the three places. -/
theorem noW_step (h : noW A V = some false) (o : oneW A V = true) :
    stepW noB noW A V = some false := by
  obtain ⟨a, b, c, d, e⟩ := of_decide_eq_true o
  unfold noW at h
  split at h
  swap; · cases h
  next q =>
  obtain ⟨⟨na, nv⟩, _, U, m, p⟩ := q
  have pa := List.length_pos_iff.mpr na
  have p := List.isPrefixOf_iff_prefix.mp p
  have t : anyT (OrdETest.catT noW A V) V.length = some false := by
    refine anyT_false _ fun i l => ?_
    unfold OrdETest.catT ifT
    split
    swap; · rfl
    next i0 =>
    have tl : (V.take i).length = i := by rw [List.length_take]; omega
    have dl : (V.drop i).length = V.length - i := by rw [List.length_drop]
    have n1 : V.take i ≠ [] := by rw [← List.length_pos_iff]; omega
    have n2 : V.drop i ≠ [] := by rw [← List.length_pos_iff]; omega
    have p1 : (A ++ V.take i) <+: U := by
      refine List.IsPrefix.trans ?_ p
      rw [List.prefix_append_right_inj]; exact List.take_prefix ..
    by_cases x : (A.length, (V.take i).length) ∈ [(1,1),(5,1),(5,2)]
    · have w : noW (A ++ V.take i) (V.drop i) = some false := by
        have hnot : ((A ++ V.take i).length, (V.drop i).length) ∉ [(1,1),(5,1),(5,2)] := by
          rw [List.length_append, tl, dl]
          rw [tl] at x
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at x ⊢
          omega
        have hpfx : ((A ++ V.take i) ++ V.drop i).isPrefixOf U = true := by
          rw [List.append_assoc, List.take_append_drop]
          exact List.isPrefixOf_iff_prefix.mpr p
        unfold noW
        rw [if_pos ⟨⟨by simp [na], n2⟩, hnot, U, m, hpfx⟩]
      rw [w]
      unfold andT noW
      split <;> rfl
    · have w : noW A (V.take i) = some false := by
        unfold noW
        rw [if_pos ⟨⟨na, n1⟩, x, U, m, List.isPrefixOf_iff_prefix.mpr p1⟩]
      rw [w]; rfl
  unfold stepW
  rw [if_neg a, b, c, d, e, t]
  rfl

theorem eight_len : ∀ U ∈ eight, U.length ≤ 26 := by decide

theorem eight_out (m : U ∈ eight) : ¬ BlkE U := fun h => by
  refine list_cls (lf := lfA) (rb := noB) (rw' := noW) lfA_iff
    (fun U h => Wide.BlkA.block (.leaf h)) (fun U e => ?_) (fun A V e => ?_)
    (to_leafA h) (if_pos m)
  · unfold noB at e
    split at e
    · exact noB_step U ‹_›
    · cases e
  · have e' := e
    unfold noW at e'
    split at e'
    swap; · cases e'
    next c =>
    obtain ⟨⟨a, v⟩, out, U, m, p⟩ := c
    obtain ⟨R, rfl⟩ := List.isPrefixOf_iff_prefix.mp p
    have l := eight_len _ m
    have pv := List.length_pos_iff.mpr v
    have pa := List.length_pos_iff.mpr a
    simp only [List.length_append] at l
    have s := one_step _ m A.length (by omega) V.length (by omega)
      ⟨⟨by omega, by omega, by simp only [List.length_append]; omega⟩, out⟩
    have t1 : (A ++ V ++ R).take A.length = A := by rw [List.append_assoc, List.take_left]
    have t2 : ((A ++ V ++ R).drop A.length).take V.length = V := by
      rw [List.append_assoc, List.drop_left, List.take_left]
    rw [t1, t2] at s
    exact noW_step e s

/-! ## The call that leads out of `OrdE` -/

def leafQ (P : Pat) : Ans3 :=
  if Tool.leafKR Tool.reader P = true then some true
  else if P = stem ++ P.drop 3 then (if P.drop 3 ∈ eight then some false else none)
  else some false

theorem leafQ_right (k : ℕ) (P : Pat) (b : Bool) (h : (fun _ => leafQ) k P = some b) :
    leafX P = b := by
  change leafQ P = some b at h
  unfold leafQ at h
  split at h
  next c => cases h; exact leafX_iff.mpr (.inl c)
  next c =>
  have key : (¬ ∃ U, P = stem ++ U ∧ BlkE U) → leafX P = false :=
    fun n => Bool.eq_false_iff.mpr fun q => (leafX_iff.mp q).elim c n
  split at h
  next e =>
    split at h
    next m =>
      cases h
      refine key fun ⟨U, q, b⟩ => ?_
      subst q
      exact eight_out m b
    next => cases h
  next e =>
    cases h
    exact key fun ⟨U, q, _⟩ => e (by subst q; rfl)

/-- **Call 0 of the tape over `insU` is not in `OrdE`.** -/
theorem insV_out : ¬ OrdE (stem ++ Entry.insV) := fun c =>
  askB_cls (clsX_iff.mpr c) 12
    (askP_eq leafQ_right 12 _ _
      (by decide +kernel : askP (fun _ => leafQ) 12 (stem ++ Entry.insV) = some false))

/-- **A call leads out of `OrdE`**, from a tape of `OrdW` (which lies in `OrdA`, `OrdB`, `OrdJ`, and `OrdE`). -/
theorem call_leads_out :
    ∃ P Q, P.length = 24 ∧ Wide.OrdW P ∧ OrdE P ∧ Raw.case P = .limit ∧
      rawStep P 0 = some Q ∧ Valid Q ∧ (∃ x, HasRankRaw Q x ∧ x < height εF) ∧ ¬ OrdE Q := by
  obtain ⟨l, w, c, e, v, r⟩ := Entry.insT_spec
  exact ⟨_, _, l, w, OutsideFour.toE (Wide.OrdW.toA w), c, e, v, r, insV_out⟩

end LogicUnity.CrossRepo.GeminiCrossRootOrdECallOut

#print axioms LogicUnity.CrossRepo.GeminiCrossRootOrdECallOut.list_cls
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOrdECallOut.eight_out
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOrdECallOut.insV_out
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOrdECallOut.call_leads_out
