import LogicUnity.CrossRepo.RoadCrossRootBackBlocksCls
import LogicUnity.CrossRepo.RoadCrossRootOutsideFour
/-!
# CROSS-ROOT: a test for the blocks with closing rows after words of steps

Two searches with one budget: `blk k U` for blocks, `wrd k A V` for words `V` after the rows `A`.
A word is tried as one row, as a product, as a power, cut in two at every place, and as a word with one or two closing rows.

* **`tst_in`**: a yes is right. **`tst_cls`**: a no is right.
* **`blk_halts`**: the search ends if the tape over `U` has a rank. The measure: the height of the calls of the whole tape, then the length of the part.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (tall tall_child)
namespace OrdETest
open Back (Pre Five preB preB_iff next5 next5_iff Sits)
open OutsideFour (In Law cat lap BlkE OrdE)
open OutsideFour.Obj
variable {U V W A X T P : Pat} {x : O} {j k : ℕ} {L : Pat → Prop} {lf : Pat → Bool}

/-! ## The two searches -/

def andT (a : Ans3) (b : Unit → Ans3) : Ans3 := a.bind fun x => if x = true then b () else some false
theorem andT_yes {a : Ans3} {b : Unit → Ans3} (h : andT a b = some true) : a = some true ∧ b () = some true := by
  rcases a with _|_|_
  · cases h
  · cases h
  · exact ⟨rfl,h⟩
theorem andT_no {a : Ans3} {b : Unit → Ans3} (h : andT a b = some false) : a = some false ∨ b () = some false := by
  rcases a with _|_|_
  · cases h
  · exact .inl rfl
  · exact .inr h
theorem andT_done {a : Ans3} {b : Unit → Ans3} (h : a.isSome = true) (k : (b ()).isSome = true) : (andT a b).isSome = true := by
  rcases a with _|_|_
  · cases h
  · rfl
  · exact k
theorem andT_grow {a a' : Ans3} {b b' : Unit → Ans3} (h : Grow a a') (k : Grow (b ()) (b' ())) : Grow (andT a b) (andT a' b') := by
  intro q e
  rcases a with _|_|_
  · cases e
  · rw [h _ rfl]; exact e
  · rw [h _ rfl]; exact k _ e

def ifT (c : Prop) [Decidable c] (a : Ans3) : Ans3 := if c then a else some false
theorem ifT_yes {c : Prop} [Decidable c] {a : Ans3} (h : ifT c a = some true) : c ∧ a = some true := by
  unfold ifT at h; split at h
  · exact ⟨‹_›,h⟩
  · cases h
theorem ifT_no {c : Prop} [Decidable c] {a : Ans3} (h : ifT c a = some false) (t : c) : a = some false := by rwa [ifT,if_pos t] at h
theorem ifT_grow {c : Prop} [Decidable c] {a a' : Ans3} (h : Grow a a') : Grow (ifT c a) (ifT c a') := by
  unfold ifT; split
  · exact h
  · exact fun _ e => e
theorem ifT_done {c : Prop} [Decidable c] {a : Ans3} (h : c → a.isSome = true) : (ifT c a).isSome = true := by
  unfold ifT; split
  · exact h ‹_›
  · rfl

/-- A closing row at the end. -/
def isCap (j : ℕ) (V : Pat) : Prop := V.dropLast ≠ [] ∧ V = V.dropLast ++ [nodeRow j (j + V.dropLast.length)]
/-- Two closing rows at the end, the second over the first. -/
def isLap (j : ℕ) (V : Pat) : Prop := V.dropLast.dropLast ≠ [] ∧
  V = V.dropLast.dropLast ++ [nodeRow j (j + V.dropLast.dropLast.length)] ++ [nodeRow (j + V.dropLast.dropLast.length) (j + V.dropLast.dropLast.length + 1)]
instance : Decidable (isCap j V) := by unfold isCap; infer_instance
instance : Decidable (isLap j V) := by unfold isLap; infer_instance

section
variable (rb : Pat → Ans3) (rw' : Pat → Pat → Ans3)

def partT (p : ℕ) (A V : Pat) : Ans3 := ifT (V ≠ [] ∧ V = relabel p A.length (unlayer p A.length V)) (rb (unlayer p A.length V))
def catT (A V : Pat) (i : ℕ) : Ans3 := ifT (0 < i) (andT (rw' A (V.take i)) fun _ => rw' (A ++ V.take i) (V.drop i))
def stepW (A V : Pat) : Ans3 :=
  if V = [BOGainMultiplication.stub (slot A)] then some true else
    (partT rb 0 A V).or fun _ => (partT rb 1 A V).or fun _ => (ifT (isCap (slot A) V) (rw' A V.dropLast)).or fun _ =>
      (ifT (isLap (slot A) V) (rw' A V.dropLast.dropLast)).or fun _ => anyT (catT rw' A V) V.length

def cutT (U : Pat) (i : ℕ) : Ans3 := ifT (0 < i) (andT (rw' (U.take i) (U.drop i)) fun _ => rb (U.take i))
def fiveT (U : Pat) : Ans3 := match next5 U with
  | none => some false
  | some W => rb W
def stepB (lf : Pat → Bool) (U : Pat) : Ans3 :=
  if preB U = true then if lf U = true then some true else (anyT (cutT rb rw' U) U.length).or fun _ => fiveT rb U else some false
end

/-- Both searches to a given depth, over the leaves `lf`. -/
def tst (lf : Pat → Bool) : ℕ → (Pat → Ans3) × (Pat → Pat → Ans3)
  | 0 => (fun _ => none,fun _ _ => none)
  | k+1 => (stepB (tst lf k).1 (tst lf k).2 lf,stepW (tst lf k).1 (tst lf k).2)
def blk (lf : Pat → Bool) (k : ℕ) (U : Pat) : Ans3 := (tst lf k).1 U
def wrd (lf : Pat → Bool) (k : ℕ) (A V : Pat) : Ans3 := (tst lf k).2 A V

theorem blk_step (k : ℕ) (U : Pat) : blk lf (k+1) U = stepB (blk lf k) (wrd lf k) lf U := rfl
theorem wrd_step (k : ℕ) (A V : Pat) : wrd lf (k+1) A V = stepW (blk lf k) (wrd lf k) A V := rfl

theorem step_grow {rb rb' : Pat → Ans3} {rw rw' : Pat → Pat → Ans3} (b : ∀ U, Grow (rb U) (rb' U)) (w : ∀ A V, Grow (rw A V) (rw' A V)) :
    (∀ U, Grow (stepB rb rw lf U) (stepB rb' rw' lf U)) ∧ ∀ A V, Grow (stepW rb rw A V) (stepW rb' rw' A V) := by
  constructor
  · intro U
    unfold stepB
    split
    · split
      · exact fun _ h => h
      · refine .or (anyT_grow (fun i => ifT_grow (andT_grow (w _ _) (b _))) _) ?_
        unfold fiveT
        split
        · exact fun _ h => h
        · exact b _
    · exact fun _ h => h
  · intro A V
    unfold stepW
    split
    · exact fun _ h => h
    · exact .or (ifT_grow (b _)) (.or (ifT_grow (b _)) (.or (ifT_grow (w _ _)) (.or (ifT_grow (w _ _))
        (anyT_grow (fun i => ifT_grow (andT_grow (w _ _) (w _ _))) _))))

theorem tst_succ : ∀ k, (∀ U, Grow (blk lf k U) (blk lf (k+1) U)) ∧ ∀ A V, Grow (wrd lf k A V) (wrd lf (k+1) A V)
  | 0 => ⟨fun _ _ h => (by cases h),fun _ _ _ h => (by cases h)⟩
  | k+1 => step_grow (tst_succ k).1 (tst_succ k).2

theorem blk_mono (l : j ≤ k) (U : Pat) : Grow (blk lf j U) (blk lf k U) := by
  induction l with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => (tst_succ _).1 _ _ (ih _ h)
theorem wrd_mono (l : j ≤ k) (A V : Pat) : Grow (wrd lf j A V) (wrd lf k A V) := by
  induction l with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => (tst_succ _).2 _ _ _ (ih _ h)

/-! ## A yes is right -/

theorem slot_len (A : Pat) : slot A - 4 = A.length := by rw [slot_eq]; omega

theorem tst_in (iff : ∀ U, lf U = true ↔ L U) : ∀ k, (∀ {U}, blk lf k U = some true → In L (bl U)) ∧
    ∀ {A V}, wrd lf k A V = some true → ∃ T, In L (wo T) ∧ T (slot A) = V
  | 0 => ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | k+1 => by
    obtain ⟨hb,hw⟩ := tst_in iff k
    constructor
    · intro U h
      rw [blk_step,stepB] at h
      split at h
      swap; · cases h
      next p =>
      have p := preB_iff.mp p
      split at h
      next e => exact .leaf ((iff U).mp e)
      rcases Ans3.or_yes h with h|h
      · obtain ⟨i,h⟩ := anyT_yes h
        obtain ⟨c,h⟩ := ifT_yes h
        obtain ⟨w,b⟩ := andT_yes h
        obtain ⟨T,t,e⟩ := hw w
        rcases Nat.eq_zero_or_pos (U.take i).length with z|z
        · have z' : U = [] := by
            rw [List.length_take] at z
            exact List.length_eq_zero_iff.mp (by omega)
          subst z'
          simpa using hb b
        have q := In.app (hb b) t z
        rwa [e,List.take_append_drop] at q
      · unfold fiveT at h
        split at h
        next => cases h
        next W e =>
          have f := next5_iff.mp e
          exact .back ⟨p.linked,p.valid,p.stable,f.1,f.2⟩ (hb h)
    · intro A V h
      have part : ∀ p, partT (blk lf k) p A V = some true → 0 < (unlayer p A.length V).length ∧ In L (bl (unlayer p A.length V)) ∧
          relabel p (slot A - 4) (unlayer p A.length V) = V := by
        intro p h
        obtain ⟨⟨n,e⟩,h⟩ := ifT_yes h
        exact ⟨by simpa [unlayer] using List.length_pos_iff.mpr n,hb h,by rw [slot_len]; exact e.symm⟩
      rw [wrd_step,stepW] at h
      split at h
      next e => exact ⟨_,.self,e.symm⟩
      rcases Ans3.or_yes h with h|h
      · obtain ⟨l,b,e⟩ := part 0 h
        exact ⟨_,.mul b l,e⟩
      rcases Ans3.or_yes h with h|h
      · obtain ⟨l,b,e⟩ := part 1 h
        exact ⟨_,.pow b l,e⟩
      rcases Ans3.or_yes h with h|h
      · obtain ⟨⟨_,c⟩,h⟩ := ifT_yes h
        obtain ⟨T,t,e⟩ := hw h
        exact ⟨_,.cap t,by unfold OutsideFour.cap; rw [e]; exact c.symm⟩
      rcases Ans3.or_yes h with h|h
      · obtain ⟨⟨_,c⟩,h⟩ := ifT_yes h
        obtain ⟨T,t,e⟩ := hw h
        exact ⟨_,.lap t,by unfold lap; rw [e]; exact c.symm⟩
      · obtain ⟨i,h⟩ := anyT_yes h
        obtain ⟨_,h⟩ := ifT_yes h
        obtain ⟨a,b⟩ := andT_yes h
        obtain ⟨T,t,e⟩ := hw a
        obtain ⟨T',t',e'⟩ := hw b
        refine ⟨_,.cat t t',?_⟩
        unfold cat
        rw [e,← slot_add,e',List.take_append_drop]

/-! ## A no is right -/

theorem word_pos (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) {T : ℕ → Pat} (h : In L (wo T)) (l : 4 < j) : 0 < (T j).length := by
  obtain ⟨_,_,_,s,_⟩ := h.good ok
  exact s.pos j l

theorem tst_cls (iff : ∀ U, lf U = true ↔ L U) (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) {o : OutsideFour.Obj} (h : In L o) :
    match o with
    | bl U => ∀ k, blk lf k U ≠ some false
    | wo T => ∀ k A, 0 < A.length → wrd lf k A (T (slot A)) ≠ some false := by
  have b0 : ∀ {U k}, In L (bl U) → blk lf (k+1) U = some false →
      lf U = false ∧ (∀ i < U.length, cutT (blk lf k) (wrd lf k) U i = some false) ∧ fiveT (blk lf k) U = some false := by
    intro U k b h
    obtain ⟨x,b,_⟩ := b.low ok
    rw [blk_step,stepB,if_pos (preB_iff.mpr (.of b))] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a,h⟩ := Ans3.or_no h
    exact ⟨Bool.eq_false_iff.mpr e,fun c l => anyT_no a c l,h⟩
  have w0 : ∀ {A V k}, wrd lf (k+1) A V = some false → V ≠ [BOGainMultiplication.stub (slot A)] ∧
      partT (blk lf k) 0 A V = some false ∧ partT (blk lf k) 1 A V = some false ∧
      ifT (isCap (slot A) V) (wrd lf k A V.dropLast) = some false ∧ ifT (isLap (slot A) V) (wrd lf k A V.dropLast.dropLast) = some false ∧
      ∀ i < V.length, catT (wrd lf k) A V i = some false := by
    intro A V k h
    rw [wrd_step,stepW] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a,h⟩ := Ans3.or_no h
    obtain ⟨b,h⟩ := Ans3.or_no h
    obtain ⟨c,h⟩ := Ans3.or_no h
    obtain ⟨d,h⟩ := Ans3.or_no h
    exact ⟨e,a,b,c,d,fun c l => anyT_no h c l⟩
  have part : ∀ (p : ℕ) {V A k}, 0 < V.length → (∀ k, blk lf k V ≠ some false) → partT (blk lf k) p A (relabel p (slot A - 4) V) ≠ some false := by
    intro p V A k l iv h
    rw [slot_len] at h
    have q := ifT_no h ⟨by rw [← List.length_pos_iff]; simpa [relabel] using l,by rw [Compose.Tm.unlayer_relabel]⟩
    rw [Compose.Tm.unlayer_relabel] at q
    exact iv k q
  induction h with
  | leaf h =>
    rintro (_|k) e
    · cases e
    · have := (b0 (.leaf h) e).1
      rw [(iff _).mpr h] at this; cases this
  | @app U T u t l iu iw =>
    rintro (_|k) e
    · cases e
    have p := word_pos ok t (slot_gt l)
    have h := (b0 (.app u t l) e).2.1 U.length (by rw [List.length_append]; omega)
    have h := ifT_no h l
    rw [List.take_left,List.drop_left] at h
    rcases andT_no h with h|h
    · exact iw k U l h
    · exact iu k h
  | back s w iw =>
    rintro (_|k) e
    · cases e
    have h := (b0 (.back s w) e).2.2
    unfold fiveT at h
    rw [next5_iff.mpr ⟨s.isM,s.step⟩] at h
    exact iw k h
  | self =>
    rintro (_|k) A l e
    · cases e
    exact (w0 e).1 rfl
  | mul v l iv =>
    rintro (_|k) A _ e
    · cases e
    exact part 0 l iv (w0 e).2.1
  | pow v l iv =>
    rintro (_|k) A _ e
    · cases e
    exact part 1 l iv (w0 e).2.2.1
  | @cat T T' t t' i1 i2 =>
    rintro (_|k) A l e
    · cases e
    have p := word_pos ok t (slot_gt l)
    have p' := word_pos ok t' (j:=slot A + (T (slot A)).length) (by have := slot_gt l; omega)
    have h := (w0 e).2.2.2.2.2 (T (slot A)).length (by unfold cat; rw [List.length_append]; omega)
    have h := ifT_no h p
    unfold cat at h
    rw [List.take_left,List.drop_left] at h
    rcases andT_no h with h|h
    · exact i1 k A l h
    · rw [← slot_add] at h
      exact i2 k _ (by rw [List.length_append]; omega) h
  | @cap T t it =>
    rintro (_|k) A l e
    · cases e
    have p := word_pos ok t (slot_gt l)
    have q : (OutsideFour.cap T (slot A)).dropLast = T (slot A) := by simp [OutsideFour.cap]
    have h := ifT_no (w0 e).2.2.2.1 ⟨by rw [q]; exact List.length_pos_iff.mp p,by rw [q]; rfl⟩
    rw [q] at h
    exact it k A l h
  | @lap T t it =>
    rintro (_|k) A l e
    · cases e
    have p := word_pos ok t (slot_gt l)
    have q : (lap T (slot A)).dropLast.dropLast = T (slot A) := by simp [lap]
    have h := ifT_no (w0 e).2.2.2.2.1 ⟨by rw [q]; exact List.length_pos_iff.mp p,by rw [q]; rfl⟩
    rw [q] at h
    exact it k A l h

/-! ## The search ends -/

theorem pre_left (h : Pre (A++V)) : Pre A :=
  ⟨(Linked.cat.mp h.linked).1,Count.valid_left h.valid,Count.stable_left h.valid h.stable⟩

/-- A proper beginning of a part of a tape is a part of a tape with fewer calls below it. -/
theorem sits_left (s : Sits (A++V) T) (n : V ≠ []) (vT : Valid (stem++T)) (sT : Stable (stem++T)) (h : Acc (StepR rawStep) (stem++T)) :
    ∃ T', Sits A T' ∧ Valid (stem++T') ∧ Stable (stem++T') ∧ ∃ h' : Acc (StepR rawStep) (stem++T'), tall h' < tall h := by
  have vp := List.length_pos_iff.mpr n
  obtain ⟨j,s,e⟩ := s.take A.length (by simp)
  rw [List.take_left] at s
  rw [List.length_append] at e
  have q : (stem++T).take (3+j) = stem++T.take j := by rw [List.take_append]; simp [show stem.length = 3 from rfl]
  have g := RawStablePrefixAccess.complete_proper_prefix_strict vT sT ((ranked_iff_acc vT).mpr h) (k:=3+j) (by omega)
    (by rw [List.length_append,show stem.length = 3 from rfl]; omega)
  rw [q] at g
  obtain ⟨k,l⟩ := Back.tall_strict g h
  exact ⟨_,s,Count.valid_left (B:=T.drop j) (by rwa [List.take_append_drop]),
    Count.stable_left (B:=T.drop j) (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop]),k,l⟩

def DoneB (lf : Pat → Bool) (U : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (blk lf k U).isSome = true
def DoneW (lf : Pat → Bool) (A V : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (wrd lf k A V).isSome = true
theorem upB (h : ∃ k, (blk lf k U).isSome = true) : DoneB lf U := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [blk_mono l U _ e]; rfl⟩
theorem upW (h : ∃ k, (wrd lf k A V).isSome = true) : DoneW lf A V := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [wrd_mono l A V _ e]; rfl⟩

/-- One step of the word search ends, if the parts do. -/
theorem word_done (parts : ∀ p, V = relabel p A.length (unlayer p A.length V) → DoneB lf (unlayer p A.length V))
    (left : ∀ i < V.length, DoneW lf A (V.take i)) (right : ∀ i < V.length, 0 < i → DoneW lf (A ++ V.take i) (V.drop i)) : DoneW lf A V := by
  have one : ∀ p, ∃ N, ∀ k, N ≤ k → (partT (blk lf k) p A V).isSome = true := by
    intro p
    by_cases c : V = relabel p A.length (unlayer p A.length V)
    · obtain ⟨N,h⟩ := parts p c
      exact ⟨N,fun k l => ifT_done fun _ => h k l⟩
    · exact ⟨0,fun k _ => ifT_done fun d => absurd d.2 c⟩
  have cp : ∃ N, ∀ k, N ≤ k → (ifT (isCap (slot A) V) (wrd lf k A V.dropLast)).isSome = true := by
    by_cases c : isCap (slot A) V
    · obtain ⟨N,h⟩ := left (V.length-1) (by have := List.length_pos_iff.mpr c.1; rw [List.length_dropLast] at this; omega)
      rw [← List.dropLast_eq_take] at h
      exact ⟨N,fun k l => ifT_done fun _ => h k l⟩
    · exact ⟨0,fun k _ => ifT_done fun d => absurd d c⟩
  have lp : ∃ N, ∀ k, N ≤ k → (ifT (isLap (slot A) V) (wrd lf k A V.dropLast.dropLast)).isSome = true := by
    by_cases c : isLap (slot A) V
    · have p := List.length_pos_iff.mpr c.1
      rw [List.length_dropLast,List.length_dropLast] at p
      obtain ⟨N,h⟩ := left (V.length-1-1) (by omega)
      have e : V.dropLast.dropLast = V.take (V.length-1-1) := by
        rw [List.dropLast_eq_take,List.length_dropLast,List.dropLast_eq_take,List.take_take]
        congr 1; omega
      rw [← e] at h
      exact ⟨N,fun k l => ifT_done fun _ => h k l⟩
    · exact ⟨0,fun k _ => ifT_done fun d => absurd d c⟩
  have ct : ∃ N, ∀ k, N ≤ k → ∀ i < V.length, (catT (wrd lf k) A V i).isSome = true := by
    refine all_up _ fun i l => ?_
    by_cases c : 0 < i
    · obtain ⟨N,h⟩ := left i l
      obtain ⟨M,h'⟩ := right i l c
      exact ⟨max N M,fun k l => ifT_done fun _ => andT_done (h k (by omega)) (h' k (by omega))⟩
    · exact ⟨0,fun k _ => ifT_done fun d => absurd d c⟩
  obtain ⟨N0,h0⟩ := one 0
  obtain ⟨N1,h1⟩ := one 1
  obtain ⟨N2,h2⟩ := cp
  obtain ⟨N3,h3⟩ := lp
  obtain ⟨N4,h4⟩ := ct
  refine upW ⟨max N0 (max N1 (max N2 (max N3 N4)))+1,?_⟩
  rw [wrd_step,stepW]
  split
  · rfl
  · exact Ans3.or_done (h0 _ (by omega)) (Ans3.or_done (h1 _ (by omega)) (Ans3.or_done (h2 _ (by omega))
      (Ans3.or_done (h3 _ (by omega)) (anyT_done (h4 _ (by omega))))))

/-- **Both searches end if the tape has a rank.** -/
theorem both_done : ∀ (a : O) (n : ℕ),
    (∀ (U T : Pat), Sits U T → Valid (stem++T) → Stable (stem++T) → ∀ h : Acc (StepR rawStep) (stem++T), tall h = a → U.length = n → DoneB lf U) ∧
    ∀ (A V T : Pat), 0 < A.length → Pre (A++V) → Sits (A++V) T → Valid (stem++T) → Stable (stem++T) →
      ∀ h : Acc (StepR rawStep) (stem++T), tall h = a → (A++V).length = n → DoneW lf A V := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  have words : ∀ (m : ℕ) (A V T : Pat), V.length = m → 0 < A.length → Pre (A++V) → Sits (A++V) T → Valid (stem++T) → Stable (stem++T) →
      ∀ h : Acc (StepR rawStep) (stem++T), tall h = a → (A++V).length = n → DoneW lf A V := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
    rintro A V T rfl l p s vT sT h rfl rfl
    refine word_done (fun q c => ?_) (fun i il => ?_) (fun i il i0 => ?_)
    · refine (ihn _ ?_).1 _ T (.under (p:=q) (pre_left p) ?_) vT sT h rfl rfl
      · rw [List.length_append]; simp only [unlayer,List.length_map]; omega
      · have e : layer q A (unlayer q A.length V) = A ++ V := by rw [layer,← c]
        rwa [e]
    · have e : A ++ V = (A ++ V.take i) ++ V.drop i := by rw [List.append_assoc,List.take_append_drop]
      rw [e] at p s
      obtain ⟨T',s',v',t',h',lt⟩ := sits_left s (by rw [← List.length_pos_iff,List.length_drop]; omega) vT sT h
      exact (iha _ lt _).2 _ _ T' l (pre_left p) s' v' t' h' rfl rfl
    · have e : (A ++ V.take i) ++ V.drop i = A ++ V := by rw [List.append_assoc,List.take_append_drop]
      exact ihm _ (by rw [List.length_drop]; omega) _ _ T rfl (by rw [List.length_append]; omega) (e ▸ p) (e ▸ s) vT sT h rfl (by rw [e])
  refine ⟨?_,fun A V T => words _ A V T rfl⟩
  rintro U T s vT sT h rfl rfl
  by_cases p : Pre U
  swap
  · exact upB ⟨1,by rw [blk_step,stepB,if_neg (fun h => p (preB_iff.mp h))]; rfl⟩
  have cut : ∃ N, ∀ k, N ≤ k → ∀ i < U.length, (cutT (blk lf k) (wrd lf k) U i).isSome = true := by
    refine all_up _ fun i l => ?_
    by_cases c : 0 < i
    swap
    · exact ⟨0,fun k _ => ifT_done fun d => absurd d c⟩
    have e : U.take i ++ U.drop i = U := List.take_append_drop ..
    obtain ⟨N,h1⟩ := words _ (U.take i) (U.drop i) T rfl (by rw [List.length_take]; omega) (e.symm ▸ p) (e.symm ▸ s) vT sT h rfl (by rw [e])
    obtain ⟨T',s',v',t',h',lt⟩ := sits_left (e.symm ▸ s) (by rw [← List.length_pos_iff,List.length_drop]; omega) vT sT h
    obtain ⟨M,h2⟩ := (iha _ lt _).1 _ T' s' v' t' h' rfl rfl
    exact ⟨max N M,fun k l => ifT_done fun _ => andT_done (h1 k (by omega)) (h2 k (by omega))⟩
  have five : ∃ N, ∀ k, N ≤ k → (fiveT (blk lf k) U).isSome = true := by
    unfold fiveT
    cases e : next5 U with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some W =>
      obtain ⟨T',s',f⟩ := s.five p.linked p.valid (next5_iff.mp e)
      have g : rawStep (stem++T) 0 = some (stem++T') := by simp [rawStep,f.1,f.2]
      obtain ⟨k,l⟩ := tall_child h g (.refl _)
      exact (iha _ l _).1 _ _ s' (raw_call_valid vT g) (raw_stable vT sT ⟨0,g⟩) k rfl rfl
  obtain ⟨N,h1⟩ := cut
  obtain ⟨M,h2⟩ := five
  refine upB ⟨max N M+1,?_⟩
  rw [blk_step,stepB,if_pos (preB_iff.mpr p)]
  split
  · rfl
  · exact Ans3.or_done (anyT_done (h1 _ (by omega))) (h2 _ (by omega))

/-- **The search for a block ends if the tape over it has a rank.** -/
theorem blk_halts (r : Ranked (stem++U)) : DoneB lf U := by
  by_cases p : Pre U
  · exact (both_done _ _).1 U U (.refl _) p.valid p.stable ((ranked_iff_acc p.valid).mp r) rfl rfl
  · exact upB ⟨1,by rw [blk_step,stepB,if_neg (fun h => p (preB_iff.mp h))]; rfl⟩

/-! ## The test for the class -/
open Back (askP askP_mono askP_eq askP_halts stepB_grow)
open Joint (JointInput)

theorem blkE_ok (U : Pat) (h : Wide.BlkA U) : ∃ x, Block U x ∧ x < height εF := Wide.BlkA.block h

def leafP (lf : Pat → Bool) (k : ℕ) (P : Pat) : Ans3 :=
  if Tool.leafKR Tool.reader P = true then some true else if P = stem ++ P.drop 3 then blk lf k (P.drop 3) else some false
/-- **The test for `OrdE`**, with a budget. -/
def inE : ℕ → Pat → Ans3 := askP (leafP Wide.blkAQ)

theorem leafP_grow (k : ℕ) (P : Pat) : Grow (leafP lf k P) (leafP lf (k+1) P) := by
  unfold leafP
  split
  · exact fun _ h => h
  split
  · exact (tst_succ k).1 _
  · exact fun _ h => h

noncomputable def leafX (P : Pat) : Bool := @decide (Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkE U) (Classical.propDecidable _)
theorem leafX_iff : leafX P = true ↔ Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkE U := @decide_eq_true_iff _ (Classical.propDecidable _)

theorem clsX_iff : Cls leafX P ↔ OrdE P := cls_joint fun P v => by
  rw [leafX_iff,Tool.leafKR_eq,leafK_iff v]
  simp only [or_assoc]

theorem leafP_right (k : ℕ) (P : Pat) (b : Bool) (h : leafP Wide.blkAQ k P = some b) : leafX P = b := by
  unfold leafP at h
  split at h
  next c => cases h; exact leafX_iff.mpr (.inl c)
  next c =>
  split at h
  next e =>
    cases b with
    | true => exact leafX_iff.mpr (.inr ⟨_,e,(tst_in (fun _ => Wide.blkA_iff) k).1 h⟩)
    | false =>
      refine Bool.eq_false_iff.mpr fun q => ?_
      rcases leafX_iff.mp q with q|⟨U,rfl,b⟩
      · exact c q
      · exact tst_cls (fun _ => Wide.blkA_iff) blkE_ok b k h
  next e =>
    cases h
    refine Bool.eq_false_iff.mpr fun q => ?_
    rcases leafX_iff.mp q with q|⟨U,rfl,q⟩
    · exact c q
    · exact e rfl

/-- **A yes is right**, on every tape. -/
theorem inE_yes (h : inE k P = some true) : OrdE P := clsX_iff.mp (askB_in k (askP_eq leafP_right k P _ h))
/-- **A no is right**, on every tape. -/
theorem inE_no (h : inE k P = some false) : ¬ OrdE P := fun c => askB_cls (clsX_iff.mpr c) k (askP_eq leafP_right k P _ h)
/-- **The test ends on every valid tape with a rank.** -/
theorem inE_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inE k P).isSome = true := by
  refine askP_halts leafP_grow (fun P _ r => ?_) v r
  by_cases c : Tool.leafKR Tool.reader P = true
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_pos c]; rfl⟩
  by_cases e : P = stem ++ P.drop 3
  · obtain ⟨N,h⟩ := blk_halts (lf:=Wide.blkAQ) (U:=P.drop 3) (e ▸ r)
    exact ⟨N,fun k l => by unfold leafP; rw [if_neg c,if_pos e]; exact h k l⟩
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_neg c,if_neg e]; rfl⟩

/-- **`OrdE` is decidable on valid ranked tapes.** -/
def decOrdE (v : Valid P) (r : Ranked P) : Decidable (OrdE P) :=
  have h : ∃ k, (inE k P).isSome = true := let ⟨N,h⟩ := inE_halts v r; ⟨N,h N le_rfl⟩
  match e : inE (Nat.find h) P with
  | some true => .isTrue (inE_yes e)
  | some false => .isFalse (inE_no e)
  | none => absurd (Nat.find_spec h) (by rw [e]; exact Bool.false_ne_true)

/-! ## `OrdB` lies in `OrdE` -/

theorem of_blkX (h : Back.BlkB U) : U = [] ∨ BlkE U := by
  induction h with
  | leaf h => exact .inr (.leaf (.leaf h))
  | @mul U V _ _ u v =>
    rcases u with rfl|u
    · rwa [product_nil]
    rcases v with rfl|v
    · exact .inr (by rwa [product_nil_right])
    rcases Nat.eq_zero_or_pos U.length with a|a
    · obtain rfl := List.length_eq_zero_iff.mp a
      rw [product_nil]; exact .inr v
    rcases Nat.eq_zero_or_pos V.length with b|b
    · obtain rfl := List.length_eq_zero_iff.mp b
      rw [product_nil_right]; exact .inr u
    have q := In.app u (.mul v b) a
    rw [show U ++ relabel 0 (slot U-4) V = product U V by rw [← layer_mul,layer,slot_len]] at q
    exact .inr q
  | @pow U V _ _ l u v =>
    have u := u.resolve_left l
    have a := List.length_pos_iff.mpr l
    rcases v with rfl|v
    · exact .inr (by rwa [Compose.Tm.layer_nil])
    rcases Nat.eq_zero_or_pos V.length with b|b
    · obtain rfl := List.length_eq_zero_iff.mp b
      rw [Compose.Tm.layer_nil]; exact .inr u
    have q := In.app u (.pow v b) a
    rw [show U ++ relabel 1 (slot U-4) V = layer 1 U V by rw [layer,slot_len]] at q
    exact .inr q
  | @self U _ l u => exact .inr (In.app (T:=fun j => [BOGainMultiplication.stub j]) (u.resolve_left l) .self (List.length_pos_iff.mpr l))
  | @five U W p s w iw =>
    rcases iw with rfl|iw
    · rcases eq_or_ne U [] with rfl|n
      · exact .inl rfl
      exfalso
      have b := Count.block_back p.linked p.valid p.stable s.1 s.2 Product.unit
      exact absurd (b.large (List.length_pos_iff.mpr n)) (lt_irrefl _)
    · exact .inr (.back ⟨p.linked,p.valid,p.stable,s.1,s.2⟩ iw)

theorem nil_in : BlkE [] := .leaf (Wide.blkA_iff.mp (by decide +kernel))
/-- **`OrdB` lies in `OrdE`.** -/
theorem ordB_sub (h : Back.OrdB P) : OrdE P :=
  h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,(of_blkX b).elim (fun e => e ▸ nil_in) id⟩

/-! ## A form that the kernel can run -/
def lfT (U : Pat) : Bool := Count.blkS (fun U => Wide.leafBF U || Count.wideKB U) (U.length+1) U
theorem lfT_eq : lfT = Wide.blkAQ := by
  funext U
  unfold lfT Wide.blkAQ Wide.leafAB
  rw [Count.wideKB_eq,Count.blkS_eq]
/-- `inE` with tests that do not sort. -/
def inET : ℕ → Pat → Ans3 := askP (leafP lfT)
theorem inET_eq : inET = inE := by unfold inET inE; rw [lfT_eq]
theorem yesE (h : inET k P = some true) : OrdE P := inE_yes (inET_eq ▸ h)
theorem noE (h : inET k P = some false) : ¬ OrdE P := inE_no (inET_eq ▸ h)

/-- The four tapes with four rows outside `OrdA` stay outside. -/
theorem four_outE (h : P ∈ Count.out4) : ¬ OrdE P :=
  noE (k:=5) (of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : Count.out4.all (fun P => decide (inET 5 P = some false)) = true) P h))

end OrdETest
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.tst_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.tst_cls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.blk_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.inE_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.inE_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.inE_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.ordB_sub
