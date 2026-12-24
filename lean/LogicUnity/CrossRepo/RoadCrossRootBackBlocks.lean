import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-!
# CROSS-ROOT: blocks that go back over a call by rule 5

`BlkX L`: products, powers and self-powers of the blocks of `L`, and one more operation: `U` is a block if rule 5 leads from `stem ++ U` to
`stem ++ W` and `W` is a block (`five`). The side conditions are those of `block_back` (linked rows, valid, stable). It applies inside products and powers too.

* **`BlkX.block`**: every such `U` is a block, with a rank below the height if the leaves have one.
* **`blkT`**: the search with a budget. `blkT_in`, `blkT_cls`: a finished answer is right. **`blkT_halts`**: it ends if `stem ++ U` has a rank.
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
open RawTransientClosure (nil_or_last)
open RawAffineTransient (rowAt_last)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (tall tall_child)
namespace Back
variable {U V W D T : Pat} {x y : O} {k : ℕ} {L : Pat → Prop} {lf : Pat → Bool}

/-! ## The blocks -/

/-- Rule 5 leads from the tape over `U` to the tape over `W`. -/
def Five (U W : Pat) : Prop := Raw.case (stem++U) = .M ∧ M (stem++U) = some (stem++W)

/-- What every block has, as far as it is tested. -/
structure Pre (U : Pat) : Prop where
  linked : Linked U
  valid : Valid (stem++U)
  stable : Stable (stem++U)

theorem Pre.of (h : Block U x) : Pre U := ⟨h.linked,h.root.valid,h.root.stable⟩

/-- **Products, powers and self-powers, and backwards over a call by rule 5.** -/
inductive BlkX (L : Pat → Prop) : Pat → Prop
  | leaf {U : Pat} (h : L U) : BlkX L U
  | mul {U V : Pat} (u : BlkX L U) (v : BlkX L V) : BlkX L (product U V)
  | pow {U V : Pat} (u : BlkX L U) (v : BlkX L V) (l : U ≠ []) : BlkX L (layer 1 U V)
  | self {U : Pat} (u : BlkX L U) (l : U ≠ []) : BlkX L (Calc.ready U)
  | five {U W : Pat} (p : Pre U) (s : Five U W) (w : BlkX L W) : BlkX L U

theorem BlkX.of (h : BlkG L U) : BlkX L U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ u v => exact .mul u v
  | pow _ _ l u v => exact .pow u v l
  | self _ l u => exact .self u l

/-- **Every one is a block with a rank below the height.** -/
theorem BlkX.block (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) (h : BlkX L U) : ∃ x, Block U x ∧ x < height εF := by
  induction h with
  | leaf h => exact ok _ h
  | mul _ _ u v =>
    obtain ⟨x,a,l⟩ := u
    obtain ⟨y,b,m⟩ := v
    exact ⟨_,a.mul b,height_mul l m⟩
  | pow _ _ n u v =>
    obtain ⟨x,a,l⟩ := u
    obtain ⟨y,b,m⟩ := v
    exact ⟨_,a.opow b (List.length_pos_iff.mpr n),height_opow l m⟩
  | self _ n u =>
    obtain ⟨x,a,l⟩ := u
    exact ⟨_,a.diagonal_rank (List.length_pos_iff.mpr n),height_opow l l⟩
  | five p s _ w =>
    obtain ⟨x,a,l⟩ := w
    exact ⟨x,Count.block_back p.linked p.valid p.stable s.1 s.2 a,l⟩

/-! ## The search -/

def preB (U : Pat) : Bool := U.all formOK && OmegaLinedSeeds.patternSyntax (stem++U) && stableOK (stem++U)
theorem preB_iff : preB U = true ↔ Pre U := by
  unfold preB
  rw [Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true]
  have q : (∀ r ∈ U, formOK r = true) ↔ Linked U := forall₂_congr fun _ _ => formOK_iff
  rw [q]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have b := valid_iff_syntax.mpr b
    exact ⟨a,b,(stableOK_iff b).mp c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,valid_iff_syntax.mp b⟩,(stableOK_iff b).mpr c⟩

def next5 (U : Pat) : Option Pat :=
  if Raw.case (stem++U) = .M then (M (stem++U)).bind fun Q => if Q = stem ++ Q.drop 3 then some (Q.drop 3) else none else none
theorem next5_iff : next5 U = some W ↔ Five U W := by
  unfold next5 Five
  split
  next c =>
    simp only [c,true_and,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨Q,e,h⟩
      split at h
      next q => rw [e,q]; cases h; rfl
      next => cases h
    · intro e
      exact ⟨_,e,by rw [show (stem++W).drop 3 = W from rfl,if_pos rfl]⟩
  next c => simp [c]

def selfT (rec : Pat → Ans3) (U : Pat) : Ans3 := if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then rec U.dropLast else some false
def rightT (rec : Pat → Ans3) (p : ℕ) (U : Pat) (i : ℕ) : Ans3 := if U = layer p (U.take i) (unlayer p i (U.drop i)) then rec (unlayer p i (U.drop i)) else some false
/-- The cheap conditions come first. -/
def cutT (rec : Pat → Ans3) (U : Pat) (i : ℕ) : Ans3 :=
  if (0 < i ∧ i < U.length) ∧ (U = layer 0 (U.take i) (unlayer 0 i (U.drop i)) ∨ U = layer 1 (U.take i) (unlayer 1 i (U.drop i))) then
    (rec (U.take i)).bind fun b => if b = true then (rightT rec 0 U i).or fun _ => rightT rec 1 U i else some false
  else some false
def fiveT (rec : Pat → Ans3) (U : Pat) : Ans3 :=
  match next5 U with
  | none => some false
  | some W => rec W

/-- Search for `U` among the blocks over the leaves `lf`, to a given depth. -/
def blkT (lf : Pat → Bool) : ℕ → Pat → Ans3
  | 0, _ => none
  | k+1, U => if preB U = true then
      if lf U = true then some true else
        (selfT (blkT lf k) U).or fun _ => (anyT (cutT (blkT lf k) U) U.length).or fun _ => fiveT (blkT lf k) U
    else some false

theorem blkT_succ : ∀ (k : ℕ) (U : Pat), Grow (blkT lf k U) (blkT lf (k+1) U)
  | 0, _ => fun _ h => by cases h
  | k+1, U => by
    have ih := blkT_succ k
    have r : ∀ p i, Grow (rightT (blkT lf k) p U i) (rightT (blkT lf (k+1)) p U i) := by
      intro p i
      unfold rightT
      split
      · exact ih _
      · exact fun _ h => h
    rw [blkT,blkT.eq_2 lf U (k+1)]
    split
    · split
      · exact fun _ h => h
      · refine .or ?_ (.or (anyT_grow (fun c => ?_) _) ?_)
        · unfold selfT
          split
          · exact ih _
          · exact fun _ h => h
        · unfold cutT
          split
          · intro q e
            obtain ⟨u,p,e⟩ := Option.bind_eq_some_iff.mp e
            rw [ih _ _ p]
            rcases u with _|_
            · exact e
            · rw [if_pos rfl] at e
              rw [Option.bind_some,if_pos rfl]
              exact Grow.or (s:=fun _ => rightT (blkT lf k) 1 U c) (s':=fun _ => rightT (blkT lf (k+1)) 1 U c) (r 0 c) (r 1 c) _ e
          · exact fun _ h => h
        · unfold fiveT
          split
          · exact fun _ h => h
          · exact ih _
    · exact fun _ h => h

theorem blkT_mono {j k : ℕ} (l : j ≤ k) (U : Pat) : Grow (blkT lf j U) (blkT lf k U) := by
  induction l with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => blkT_succ _ _ _ (ih _ h)

section
variable (iff : ∀ U, lf U = true ↔ L U) (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF)
include iff

/-- **A yes is right**, on every tape. -/
theorem blkT_in : ∀ (k : ℕ) {U : Pat}, blkT lf k U = some true → BlkX L U
  | 0, _, h => by cases h
  | k+1, U, h => by
    have ih := @blkT_in k
    unfold blkT at h
    split at h
    swap; · cases h
    next p =>
    have p := preB_iff.mp p
    split at h
    next e => exact .leaf ((iff U).mp e)
    rcases Ans3.or_yes h with h|h
    · unfold selfT at h
      split at h
      next c => rw [c.2]; exact .self (ih h) c.1
      next => cases h
    rcases Ans3.or_yes h with h|h
    · obtain ⟨i,h⟩ := anyT_yes h
      unfold cutT at h
      split at h
      next c =>
        obtain ⟨b,a,h⟩ := Option.bind_eq_some_iff.mp h
        rcases b with _|_
        · cases h
        have a := ih a
        have n : U.take i ≠ [] := by
          intro e
          have := congrArg List.length e
          rw [List.length_take,List.length_nil] at this; omega
        rw [if_pos rfl] at h
        rcases Ans3.or_yes h with h|h
        · unfold rightT at h
          split at h
          next e => rw [e,layer_mul]; exact .mul a (ih h)
          next => cases h
        · unfold rightT at h
          split at h
          next e => rw [e]; exact .pow a (ih h) n
          next => cases h
      next => cases h
    · unfold fiveT at h
      split at h
      next => cases h
      next W e => exact .five p (next5_iff.mp e) (ih h)

include ok
/-- **A no is right.** -/
theorem blkT_cls (h : BlkX L U) : ∀ k, blkT lf k U ≠ some false := by
  have parts : ∀ {U : Pat} {k : ℕ}, BlkX L U → blkT lf (k+1) U = some false →
      lf U = false ∧ selfT (blkT lf k) U = some false ∧ (∀ i < U.length, cutT (blkT lf k) U i = some false) ∧ fiveT (blkT lf k) U = some false := by
    intro U k b h
    obtain ⟨x,b,_⟩ := b.block ok
    rw [blkT,if_pos (preB_iff.mpr (.of b))] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a,h⟩ := Ans3.or_no h
    obtain ⟨b,h⟩ := Ans3.or_no h
    exact ⟨Bool.eq_false_iff.mpr e,a,fun c l => anyT_no b c l,h⟩
  have cut : ∀ (p : ℕ) {V W : Pat}, p = 0 ∨ p = 1 → V ≠ [] → W ≠ [] → BlkX L (layer p V W) → (∀ k, blkT lf k V ≠ some false) →
      (∀ k, blkT lf k W ≠ some false) → ∀ k, blkT lf k (layer p V W) ≠ some false := by
    rintro p V W hp v w b hv hw (_|k) e
    · cases e
    have vp := List.length_pos_iff.mpr v
    have wp := List.length_pos_iff.mpr w
    have ln := Compose.Tm.lay_len p V W
    obtain ⟨tk,dr⟩ := lay_parts p V W
    have h := (parts b e).2.2.1 V.length (by omega)
    unfold cutT at h
    rw [if_pos ⟨⟨vp,by omega⟩,by rcases hp with rfl|rfl <;> rw [tk,dr] <;> simp⟩,tk] at h
    obtain ⟨b,a,h⟩ := Option.bind_eq_some_iff.mp h
    rcases b with _|_
    · exact hv k a
    rw [if_pos rfl] at h
    obtain ⟨h0,h1⟩ := Ans3.or_no h
    rcases hp with rfl|rfl
    · unfold rightT at h0
      rw [tk,dr,if_pos rfl] at h0
      exact hw k h0
    · unfold rightT at h1
      rw [tk,dr,if_pos rfl] at h1
      exact hw k h1
  induction h with
  | leaf h =>
    rintro (_|k) e
    · cases e
    · have := (parts (.leaf h) e).1
      rw [(iff _).mpr h] at this; cases this
  | @mul V W a b u v =>
    rcases eq_or_ne V [] with rfl|hv
    · have e : product [] W = W := by
        simp only [product,liftAt,List.nil_append,List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl|hw
    · rwa [show product V [] = V by simp [product,liftAt]]
    rw [← layer_mul]; exact cut 0 (.inl rfl) hv hw (layer_mul ▸ .mul a b) u v
  | @pow V W a b l u v =>
    rcases eq_or_ne W [] with rfl|hw
    · rwa [Compose.Tm.layer_nil]
    exact cut 1 (.inr rfl) l hw (.pow a b l) u v
  | @self V a l u =>
    rintro (_|k) e
    · cases e
    have h := (parts (.self a l) e).2.1
    have q : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    unfold selfT at h
    rw [q,if_pos ⟨l,rfl⟩] at h
    exact u k h
  | five p s w iw =>
    rintro (_|k) e
    · cases e
    have h := (parts (.five p s w) e).2.2.2
    unfold fiveT at h
    rw [next5_iff.mpr s] at h
    exact iw k h
end

/-! ## Rule 5 under left factors -/

/-- **Rule 5 at a right factor is rule 5 at the whole tape**, for any valid stable left factor. No rank is used. -/
theorem five_under {p : ℕ} (v : Valid (stem++V)) (s : Stable (stem++V)) (l : Linked U) (vx : Valid (stem++U)) (f : Five U W) :
    Five (layer p V U) (layer p V W) ∧ Linked W := by
  obtain ⟨c,e⟩ := f
  rcases nil_or_last U with rfl|⟨D,t,rfl⟩
  · exact absurd c (by decide)
  rw [← List.append_assoc] at vx
  rcases Form.view (rowAt_last vx) (l t (by simp)) with hi|⟨q,lo,_,rfl⟩
  · obtain ⟨a,b⟩ := active_tags (pivot:=p) v vx hi
    obtain ⟨out,e1,e2,li⟩ := active_moves_at_cut (pivot:=p) v s vx (Linked.cat.mp l).1 hi
    rw [← List.append_assoc] at c e
    rw [e1] at e
    obtain ⟨Y,o,e⟩ := Option.map_eq_some_iff.mp e
    obtain rfl := List.append_cancel_left e
    refine ⟨⟨?_,?_⟩,li _ o⟩
    · rw [as_layer,b,← a]; exact c
    · rw [as_layer,as_layer,e2,o]; rfl
  · rw [(node_tags (pivot:=0) (U:=[]) lo (by simp)).1] at c; cases c

/-- `U` is the last part of the tape `T`, under products and powers with left factors that pass the test `Pre`. -/
inductive Sits : Pat → Pat → Prop
  | refl (U : Pat) : Sits U U
  | under {p : ℕ} {V U T : Pat} (v : Pre V) (h : Sits (layer p V U) T) : Sits U T

theorem Sits.five (h : Sits U T) : ∀ {W}, Linked U → Valid (stem++U) → Five U W → ∃ T', Sits W T' ∧ Five T T' := by
  induction h with
  | refl U => exact fun _ _ f => ⟨_,.refl _,f⟩
  | @under p V U T v h ih =>
    intro W l vx f
    obtain ⟨g,_⟩ := five_under (p:=p) v.valid v.stable l vx f
    obtain ⟨T',s,g⟩ := ih (Linked.cat.mpr ⟨v.linked,l.place _ _⟩) (by rw [as_layer]; exact lay_valid v.valid vx) g
    exact ⟨T',.under v s,g⟩

theorem Sits.take (h : Sits U T) : ∀ i, i ≤ U.length → ∃ j, Sits (U.take i) (T.take j) ∧ j + (U.length - i) = T.length := by
  induction h with
  | refl U => exact fun i l => ⟨i,.refl _,by omega⟩
  | @under p V U T v h ih =>
    intro i l
    have ln := Compose.Tm.lay_len p V U
    obtain ⟨j,s,e⟩ := ih (V.length+i) (by omega)
    have q : (layer p V U).take (V.length+i) = layer p V (U.take i) := by
      simp only [layer,relabel,List.map_take]
      rw [List.take_append]; simp
    rw [q] at s
    exact ⟨j,.under v s,by omega⟩

/-- A proper prefix of a stable ranked tape has fewer calls below it. -/
theorem tall_strict {P Q : Pat} (r : Relation.TransGen (StepR rawStep) Q P) (h : Acc (StepR rawStep) P) : ∃ k : Acc (StepR rawStep) Q, tall k < tall h := by
  induction r with
  | single e => exact ⟨h.inv e,Acc.rank_lt_of_rel h e⟩
  | tail _ e ih =>
    obtain ⟨k,l⟩ := ih (h.inv e)
    exact ⟨k,l.trans (Acc.rank_lt_of_rel h e)⟩

/-! ## The search ends -/

theorem up (h : ∃ k, (blkT lf k U).isSome = true) : ∃ N, ∀ k, N ≤ k → (blkT lf k U).isSome = true := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [blkT_mono l U _ e]; rfl⟩

/-- **The search ends if the tape over `U` has a rank.** The measure is the height of the calls of the whole tape, then the length of the part. -/
theorem blkT_halts (iff : ∀ U, lf U = true ↔ L U) (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) (r : Ranked (stem++U)) :
    ∃ N, ∀ k, N ≤ k → (blkT lf k U).isSome = true := by
  by_cases p : Pre U
  swap
  · exact up ⟨1,by rw [blkT,if_neg (fun h => p (preB_iff.mp h))]; rfl⟩
  suffices main : ∀ (a : O) (n : ℕ) (U T : Pat) (_ : Sits U T) (_ : Valid (stem++T)) (_ : Stable (stem++T)) (h : Acc (StepR rawStep) (stem++T)),
      tall h = a → U.length = n → ∃ k, (blkT lf k U).isSome = true from
    up (main _ _ U U (.refl _) p.valid p.stable ((ranked_iff_acc p.valid).mp r) rfl rfl)
  clear p r
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  rintro U T s vT sT h rfl rfl
  by_cases p : Pre U
  swap
  · exact ⟨1,by rw [blkT,if_neg (fun h => p (preB_iff.mp h))]; rfl⟩
  -- a proper prefix
  have left : ∀ i, i < U.length → ∃ N, ∀ k, N ≤ k → (blkT lf k (U.take i)).isSome = true := by
    intro i l
    obtain ⟨j,s,e⟩ := s.take i l.le
    have q : (stem++T).take (3+j) = stem++T.take j := by rw [List.take_append]; simp [show stem.length = 3 from rfl]
    have g := RawStablePrefixAccess.complete_proper_prefix_strict vT sT ((ranked_iff_acc vT).mpr h) (k:=3+j) (by omega)
      (by rw [List.length_append,show stem.length = 3 from rfl]; omega)
    rw [q] at g
    obtain ⟨k,l⟩ := tall_strict g h
    refine up (iha _ l _ _ _ s ?_ ?_ k rfl rfl)
    · exact Count.valid_left (B:=T.drop j) (by rwa [List.take_append_drop])
    · exact Count.stable_left (B:=T.drop j) (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop])
  have one : ∃ N, ∀ k, N ≤ k → (selfT (blkT lf k) U).isSome = true := by
    by_cases c : U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast
    · have pos : 0 < U.length := by
        rcases U with _|⟨_,_⟩
        · exact absurd rfl c.1
        · simp
      obtain ⟨N,q⟩ := left (U.length-1) (by omega)
      rw [← List.dropLast_eq_take] at q
      exact ⟨N,fun k l => by unfold selfT; rw [if_pos c]; exact q k l⟩
    · exact ⟨0,fun k _ => by unfold selfT; rw [if_neg c]; rfl⟩
  have two : ∃ N, ∀ k, N ≤ k → ∀ i < U.length, (cutT (blkT lf k) U i).isSome = true := by
    refine all_up _ fun i _ => ?_
    by_cases c : (0 < i ∧ i < U.length) ∧ (U = layer 0 (U.take i) (unlayer 0 i (U.drop i)) ∨ U = layer 1 (U.take i) (unlayer 1 i (U.drop i)))
    swap
    · exact ⟨0,fun k _ => by unfold cutT; rw [if_neg c]; rfl⟩
    obtain ⟨N,q⟩ := left i c.1.2
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (q N le_rfl)
    rcases b with _|_
    · exact ⟨N,fun k l => by unfold cutT; rw [if_pos c,blkT_mono l _ _ e]; rfl⟩
    obtain ⟨x,bV,_⟩ := (blkT_in iff N e).block ok
    have right : ∀ p, ∃ N, ∀ k, N ≤ k → (rightT (blkT lf k) p U i).isSome = true := by
      intro p
      by_cases d : U = layer p (U.take i) (unlayer p i (U.drop i))
      · have ln := congrArg List.length d
        rw [Compose.Tm.lay_len,List.length_take] at ln
        obtain ⟨M,q⟩ := up (ihn _ (by omega) (unlayer p i (U.drop i)) T (.under (p:=p) (.of bV) (d ▸ s)) vT sT h rfl rfl)
        exact ⟨M,fun k l => by unfold rightT; rw [if_pos d]; exact q k l⟩
      · exact ⟨0,fun k _ => by unfold rightT; rw [if_neg d]; rfl⟩
    obtain ⟨M,q0⟩ := right 0
    obtain ⟨K,q1⟩ := right 1
    refine ⟨max N (max M K),fun k l => ?_⟩
    unfold cutT
    rw [if_pos c,blkT_mono (show N ≤ k by omega) _ _ e]
    exact Ans3.or_done (s:=fun _ => rightT (blkT lf k) 1 U i) (q0 k (by omega)) (q1 k (by omega))
  have three : ∃ N, ∀ k, N ≤ k → (fiveT (blkT lf k) U).isSome = true := by
    unfold fiveT
    cases e : next5 U with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some W =>
      obtain ⟨T',s',f⟩ := s.five p.linked p.valid (next5_iff.mp e)
      have g : rawStep (stem++T) 0 = some (stem++T') := by simp [rawStep,f.1,f.2]
      obtain ⟨k,l⟩ := tall_child h g (.refl _)
      obtain ⟨N,q⟩ := up (iha _ l _ _ _ s' (raw_call_valid vT g) (raw_stable vT sT ⟨0,g⟩) k rfl rfl)
      exact ⟨N,fun k l => q k l⟩
  obtain ⟨N,a⟩ := one
  obtain ⟨M,b⟩ := two
  obtain ⟨K,c⟩ := three
  refine ⟨max N (max M K)+1,?_⟩
  rw [blkT,if_pos (preB_iff.mpr p)]
  split
  · rfl
  · exact Ans3.or_done (a _ (by omega)) (Ans3.or_done (anyT_done (b _ (by omega))) (c _ (by omega)))
end Back
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.BlkX.block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.blkT_cls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Back.blkT_halts
