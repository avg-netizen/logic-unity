import LogicUnity.CrossRepo.RoadCrossRootBackBlocksNames
/-!
# CROSS-ROOT: the entries of limit tapes that leave the class, and the class `OrdE`

`Product.advance U` is `U` with two more rows, one *ε-jump*. If `U` is a block of rank x, it is a block of rank `endHeight x`, the first epsilon number above x (`jump_least`).

* **`farP_shape`**: `farP` is `coreU` with an ε-jump and a closing row; its calls are `coreU` with 2, 4, 8, … ε-jumps, and `farQ` has two.
  **`close_calls`**: so for every block U that is not empty: call m of the closed tape has `2^(m+1)` ε-jumps after U. `entry_block`: the rank of each entry.
* `BlkY L`: the blocks of `BlkX L` with the operation `jump`: if U is a block that is not empty, so is U with one ε-jump. `OrdE`: `OrdA` with such blocks.
* **`inE_yes`**, **`inE_no`**, **`inE_halts`**: the test. A finished answer is right on every tape; it ends on every valid tape with a rank.
* `far_in`: `farQ`, its first eleven rows and `eightT` are in the class. `ordE_ranks`: there are no new ranks.

The proofs on the test are those of `RoadCrossRootBackBlocks` with one more case. Closing rows after other words than one ε-jump are not treated here.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (tall tall_child JointInput)
open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
namespace Entry
open Back
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.Lanes.AstraA6.BlockAmplification (E_suffix)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (advance_step)
variable {U V W P Q T : Pat} {x y : O} {k m n : ℕ} {L : Pat → Prop} {lf : Pat → Bool}

/-! ## One ε-jump -/

theorem drop_two (V : Pat) : (Product.advance V).dropLast.dropLast = V := by simp [Product.advance,closeAt]

/-- The first row of a block. -/
theorem first_row {t : Row×ℕ} (h : Linked (t::U)) (v : Valid (stem++t::U)) : t = nodeRow 3 4 := by
  have q : 3 < (stem++t::U).length := by simp [show stem.length = 3 from rfl]
  have r := v.rows 3 q
  have e : (stem++t::U)[3] = t := by
    rw [List.getElem_append_right (by simp [show stem.length = 3 from rfl])]; simp [show stem.length = 3 from rfl]
  rw [e] at r
  rcases Form.view r (h t (by simp)) with hi|⟨p,lo,fit,rfl⟩
  · exfalso
    obtain ⟨w,l⟩ := t
    obtain ⟨h3,len⟩ := hi
    have inc := r.increasing
    have own := r.own
    have st := r.step
    have l4 : 4 ≤ w.length := by
      simp only [StepAllowed] at st
      simp only at len; omega
    simp only [fromEnd] at own
    have a : w.length-3 < w.length := by omega
    have b : w.length-4 < w.length := by omega
    have c : w.length-2 < w.length := by omega
    rw [List.getD_eq_getElem _ _ c] at own
    have i1 : w[w.length-3] < w[w.length-2] := List.pairwise_iff_getElem.mp inc _ _ a c (by omega)
    have i2 : w[w.length-4] < w[w.length-3] := List.pairwise_iff_getElem.mp inc _ _ b a (by omega)
    have i3 := h3 _ (List.getElem_mem b)
    omega
  · obtain rfl : p = 3 := by omega
    rfl

/-- **A block that is not empty has at least the rank ω**, so `Block.advance` applies to it. -/
theorem omega_le (h : Block U x) (l : U ≠ []) : ω ≤ x := by
  obtain ⟨t,U,rfl⟩ := List.exists_cons_of_ne_nil l
  obtain rfl := first_row h.linked h.root.valid
  have w : HasRankRaw (stem++[nodeRow 3 4]) ω := by
    have := Count.rank_run (U:=[nodeRow 3 4]) (t:=.pw .z .z) (by decide +kernel)
    simpa [Wide.Tm.val] using this.rank
  rcases eq_or_ne U [] with rfl|n
  · rw [hasRankRaw_unique h.rank w]
  · refine (le_add_right le_rfl).trans (BOPath.prefix_gap h.root.valid h.root.stable h.root.free h.rank w ⟨U,by simp⟩ (by simp [show stem.length = 3 from rfl]) ?_)
    have := List.length_pos_iff.mpr n
    simp only [List.length_append,List.length_cons,List.length_nil]; omega

/-- **One ε-jump after a block that is not empty is a block.** -/
theorem _root_.LogicUnity.CrossRepo.BOPath.Above.Product.Block.jump (h : Block U x) (l : U ≠ []) : Block (Product.advance U) (endHeight x) := h.advance (omega_le h l)

/-- **The rank after one ε-jump is the first epsilon number above the rank.** -/
theorem jump_least (l : ω ≤ x) : IsLeast {e : O | x < e ∧ (ω:O)^e = e} (endHeight x) := by
  rw [end_spec l]
  exact ⟨⟨(Order.lt_succ x).trans_le (le_nfp _ _),nfp_fp (isNormal_opow one_lt_omega0) _⟩,
    fun e h => nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt h.1) h.2.le⟩
theorem end_low (o : ω ≤ x) (l : x < height εF) : endHeight x < height εF := by
  refine ((jump_least o).2 ⟨?_,omega0_opow_epsilon (x+1)⟩).trans_lt (Wide.height_index (height_add l one_low))
  exact (lt_add_one x).trans_le epsilon_jump.normal.strictMono.le_apply

/-! ## The calls of the closed tapes -/

theorem slot_big (l : U ≠ []) : 4 < slot U := by
  have := List.length_pos_iff.mpr l
  rw [slot_eq]; omega
theorem jump_iter (l : U ≠ []) : ∀ n, Product.sequence U (epsStep (slot U)) n = Product.advance^[n] U
  | 0 => by rw [sequence_zero]; rfl
  | n+1 => by
    have g := slot_big l
    rw [sequence_step,jump_iter l n,Function.iterate_succ_apply',advance_step,← jump_iter l n,sequence_slot]
    congr 1
    have e : (epsStep (slot U)).length = 2 := rfl
    rw [e]
    simp only [epsStep,liftAt,List.map_cons,List.map_nil,copy_stub g]
    simp [nodeRow,mapRow,sh,show slot U ≠ 0 by omega,show 2 < slot U by omega,show 1 < slot U by omega,show 0 < slot U by omega,show ¬ slot U+1+1 < slot U by omega]
    omega
theorem ready_iter (l : U ≠ []) : ∀ n, Product.sequence U [stub (slot U)] n = Calc.ready^[n] U
  | 0 => by rw [sequence_zero]; rfl
  | n+1 => by
    rw [sequence_step,ready_iter l n,Function.iterate_succ_apply',← ready_iter l n]
    show _ = _ ++ [stub (slot _)]
    rw [sequence_slot]
    simp only [liftAt,List.map_cons,List.map_nil,copy_stub (slot_big l)]

/-- **The calls of a closed tape** are the copies of the closed part. -/
theorem closed_calls (v : Valid (stem++(U++V))) (l : V ≠ []) (m : ℕ) :
    Raw.case (stem++closeAt U V) = .limit ∧ rawStep (stem++closeAt U V) m = some (stem++Product.sequence U V (2^(m+1))) := by
  have at' : (stem++U).length+1 = slot U := by rw [slot_eq]; simp [show stem.length = 3 from rfl]; omega
  have pos := List.length_pos_iff.mpr l
  have bd := RawReplicaSweep.valid_suffix_bounds v (List.append_assoc stem U V).symm at'
  have e := E_suffix at' (by rw [slot_eq]; omega) pos bd (slot (U++V)) (m+1)
  rw [RawTransientClosure.layout_copies] at e
  have q : stem++closeAt U V = (stem++U)++V++[nodeRow (slot U) (slot (U++V))] := by simp [closeAt]
  have c : Raw.case (stem++closeAt U V) = .limit := by
    have := (node_tags (pivot:=0) (U:=[]) (D:=U++V) (p:=slot U) (i:=slot (U++V)) (by rw [slot_eq]; omega) (by rw [slot_eq]; omega)).1
    exact this
  refine ⟨c,?_⟩
  rw [rawStep,c]
  show E _ (m+1) = _
  rw [q,e,Product.sequence,List.append_assoc]

/-- **The entries of the limit tape after one ε-jump**: call m has `2^(m+1)` ε-jumps after `U`. -/
theorem close_calls (h : Block U x) (l : U ≠ []) (m : ℕ) :
    Raw.case (stem++closeAt U (epsStep (slot U))) = .limit ∧ rawStep (stem++closeAt U (epsStep (slot U))) m = some (stem++Product.advance^[2^(m+1)] U) := by
  have b := (h.jump l).root.valid
  rw [advance_step] at b
  have := closed_calls b (by simp [epsStep]) m
  rwa [jump_iter l] at this
/-- The calls of one ε-jump itself: `2^(m+1)` self-powers of `U`. -/
theorem jump_calls (h : Block U x) (l : U ≠ []) (m : ℕ) :
    Raw.case (stem++Product.advance U) = .limit ∧ rawStep (stem++Product.advance U) m = some (stem++Calc.ready^[2^(m+1)] U) := by
  have b : Valid (stem++(U++[stub (slot U)])) := (h.diagonal_rank (List.length_pos_iff.mpr l)).root.valid
  have := closed_calls b (by simp) m
  rwa [ready_iter l] at this

theorem adv_ne (l : U ≠ []) : ∀ n, Product.advance^[n] U ≠ []
  | 0 => l
  | n+1 => by rw [Function.iterate_succ_apply']; simp [Product.advance,closeAt]
/-- **The rank of an entry**: the n-th epsilon number above the rank of U. -/
theorem entry_block (h : Block U x) (l : U ≠ []) : ∀ n, Block (Product.advance^[n] U) (endHeight^[n] x)
  | 0 => h
  | n+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact (entry_block h l n).jump (adv_ne l n)
theorem entry_eps {a : O} (h : Block U (ε_ a)) : ∀ n : ℕ, Block (Product.advance^[n] U) (ε_ (a+n))
  | 0 => by simpa using h
  | n+1 => by
    rw [Function.iterate_succ_apply']
    have := (entry_eps h n).next
    rwa [add_assoc,← Nat.cast_one,← Nat.cast_add] at this
/-- **`farP` has this form over the block `coreU` of rank C**: its calls are 2, 4, 8, … ε-jumps, and `farQ` is the first. -/
theorem farP_shape : Count.farP = stem++closeAt Count.coreU (epsStep (slot Count.coreU)) ∧ Count.farQ = stem++Product.advance (Product.advance Count.coreU) ∧
    Count.farQ.take 11 = stem++Product.advance Count.coreU ∧ Count.eightT = stem++Product.advance Count.cubeU ∧
    ∀ m, rawStep Count.farP m = some (stem++Product.advance^[2^(m+1)] Count.coreU) ∧ HasRankRaw (stem++Product.advance^[2^(m+1)] Count.coreU) (ε_ (coreBound+(2^(m+1):ℕ))) := by
  have e : Count.farP = stem++closeAt Count.coreU (epsStep (slot Count.coreU)) := by decide
  exact ⟨e,by decide,by decide,by decide,fun m => ⟨by rw [e]; exact (close_calls Count.coreU_block (by decide) m).2,(entry_eps Count.coreU_block _).rank⟩⟩

/-! ## The blocks -/

/-- **The blocks of `BlkX`, and one ε-jump after a block.** -/
inductive BlkY (L : Pat → Prop) : Pat → Prop
  | leaf {U : Pat} (h : L U) : BlkY L U
  | mul {U V : Pat} (u : BlkY L U) (v : BlkY L V) : BlkY L (product U V)
  | pow {U V : Pat} (u : BlkY L U) (v : BlkY L V) (l : U ≠ []) : BlkY L (layer 1 U V)
  | self {U : Pat} (u : BlkY L U) (l : U ≠ []) : BlkY L (Calc.ready U)
  | jump {U : Pat} (u : BlkY L U) (l : U ≠ []) : BlkY L (Product.advance U)
  | five {U W : Pat} (p : Pre U) (s : Five U W) (w : BlkY L W) : BlkY L U

theorem BlkY.of (h : BlkX L U) : BlkY L U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ u v => exact .mul u v
  | pow _ _ l u v => exact .pow u v l
  | self _ l u => exact .self u l
  | five p s _ w => exact .five p s w

/-- **Every one is a block with a rank below the height.** -/
theorem BlkY.block (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) (h : BlkY L U) : ∃ x, Block U x ∧ x < height εF := by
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
  | jump _ n u =>
    obtain ⟨x,a,l⟩ := u
    exact ⟨_,a.jump n,end_low (omega_le a n) l⟩
  | five p s _ w =>
    obtain ⟨x,a,l⟩ := w
    exact ⟨x,Count.block_back p.linked p.valid p.stable s.1 s.2 a,l⟩

/-! ## The search -/

def jumpT (rec : Pat → Ans3) (U : Pat) : Ans3 := if U.dropLast.dropLast ≠ [] ∧ U = Product.advance U.dropLast.dropLast then rec U.dropLast.dropLast else some false

/-- Search for `U` among the blocks over the leaves `lf`, to a given depth. -/
def blkT (lf : Pat → Bool) : ℕ → Pat → Ans3
  | 0, _ => none
  | k+1, U => if preB U = true then
      if lf U = true then some true else
        (Back.selfT (blkT lf k) U).or fun _ => (jumpT (blkT lf k) U).or fun _ => (anyT (Back.cutT (blkT lf k) U) U.length).or fun _ => Back.fiveT (blkT lf k) U
    else some false

theorem blkT_succ : ∀ (k : ℕ) (U : Pat), Grow (blkT lf k U) (blkT lf (k+1) U)
  | 0, _ => fun _ h => by cases h
  | k+1, U => by
    have ih := blkT_succ k
    have r : ∀ p i, Grow (Back.rightT (blkT lf k) p U i) (Back.rightT (blkT lf (k+1)) p U i) := by
      intro p i
      unfold Back.rightT
      split
      · exact ih _
      · exact fun _ h => h
    rw [blkT,blkT.eq_2 lf U (k+1)]
    split
    · split
      · exact fun _ h => h
      · refine .or ?_ (.or ?_ (.or (anyT_grow (fun c => ?_) _) ?_))
        · unfold Back.selfT
          split
          · exact ih _
          · exact fun _ h => h
        · unfold jumpT
          split
          · exact ih _
          · exact fun _ h => h
        · unfold Back.cutT
          split
          · intro q e
            obtain ⟨u,p,e⟩ := Option.bind_eq_some_iff.mp e
            rw [ih _ _ p]
            rcases u with _|_
            · exact e
            · rw [if_pos rfl] at e
              rw [Option.bind_some,if_pos rfl]
              exact Grow.or (s:=fun _ => Back.rightT (blkT lf k) 1 U c) (s':=fun _ => Back.rightT (blkT lf (k+1)) 1 U c) (r 0 c) (r 1 c) _ e
          · exact fun _ h => h
        · unfold Back.fiveT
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
theorem blkT_in : ∀ (k : ℕ) {U : Pat}, blkT lf k U = some true → BlkY L U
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
    · unfold Back.selfT at h
      split at h
      next c => rw [c.2]; exact .self (ih h) c.1
      next => cases h
    rcases Ans3.or_yes h with h|h
    · unfold jumpT at h
      split at h
      next c => rw [c.2]; exact .jump (ih h) c.1
      next => cases h
    rcases Ans3.or_yes h with h|h
    · obtain ⟨i,h⟩ := anyT_yes h
      unfold Back.cutT at h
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
        · unfold Back.rightT at h
          split at h
          next e => rw [e,layer_mul]; exact .mul a (ih h)
          next => cases h
        · unfold Back.rightT at h
          split at h
          next e => rw [e]; exact .pow a (ih h) n
          next => cases h
      next => cases h
    · unfold Back.fiveT at h
      split at h
      next => cases h
      next W e => exact .five p (next5_iff.mp e) (ih h)

include ok
/-- **A no is right.** -/
theorem blkT_cls (h : BlkY L U) : ∀ k, blkT lf k U ≠ some false := by
  have parts : ∀ {U : Pat} {k : ℕ}, BlkY L U → blkT lf (k+1) U = some false →
      lf U = false ∧ Back.selfT (blkT lf k) U = some false ∧ jumpT (blkT lf k) U = some false ∧ (∀ i < U.length, Back.cutT (blkT lf k) U i = some false) ∧ Back.fiveT (blkT lf k) U = some false := by
    intro U k b h
    obtain ⟨x,b,_⟩ := b.block ok
    rw [blkT,if_pos (preB_iff.mpr (.of b))] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a,h⟩ := Ans3.or_no h
    obtain ⟨j,h⟩ := Ans3.or_no h
    obtain ⟨b,h⟩ := Ans3.or_no h
    exact ⟨Bool.eq_false_iff.mpr e,a,j,fun c l => anyT_no b c l,h⟩
  have cut : ∀ (p : ℕ) {V W : Pat}, p = 0 ∨ p = 1 → V ≠ [] → W ≠ [] → BlkY L (layer p V W) → (∀ k, blkT lf k V ≠ some false) →
      (∀ k, blkT lf k W ≠ some false) → ∀ k, blkT lf k (layer p V W) ≠ some false := by
    rintro p V W hp v w b hv hw (_|k) e
    · cases e
    have vp := List.length_pos_iff.mpr v
    have wp := List.length_pos_iff.mpr w
    have ln := Compose.Tm.lay_len p V W
    obtain ⟨tk,dr⟩ := lay_parts p V W
    have h := (parts b e).2.2.2.1 V.length (by omega)
    unfold Back.cutT at h
    rw [if_pos ⟨⟨vp,by omega⟩,by rcases hp with rfl|rfl <;> rw [tk,dr] <;> simp⟩,tk] at h
    obtain ⟨b,a,h⟩ := Option.bind_eq_some_iff.mp h
    rcases b with _|_
    · exact hv k a
    rw [if_pos rfl] at h
    obtain ⟨h0,h1⟩ := Ans3.or_no h
    rcases hp with rfl|rfl
    · unfold Back.rightT at h0
      rw [tk,dr,if_pos rfl] at h0
      exact hw k h0
    · unfold Back.rightT at h1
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
    unfold Back.selfT at h
    rw [q,if_pos ⟨l,rfl⟩] at h
    exact u k h
  | @jump V a l u =>
    rintro (_|k) e
    · cases e
    have h := (parts (.jump a l) e).2.2.1
    unfold jumpT at h
    rw [drop_two,if_pos ⟨l,rfl⟩] at h
    exact u k h
  | five p s w iw =>
    rintro (_|k) e
    · cases e
    have h := (parts (.five p s w) e).2.2.2.2
    unfold Back.fiveT at h
    rw [next5_iff.mpr s] at h
    exact iw k h
end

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
  have one : ∃ N, ∀ k, N ≤ k → (Back.selfT (blkT lf k) U).isSome = true := by
    by_cases c : U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast
    · have pos : 0 < U.length := by
        rcases U with _|⟨_,_⟩
        · exact absurd rfl c.1
        · simp
      obtain ⟨N,q⟩ := left (U.length-1) (by omega)
      rw [← List.dropLast_eq_take] at q
      exact ⟨N,fun k l => by unfold Back.selfT; rw [if_pos c]; exact q k l⟩
    · exact ⟨0,fun k _ => by unfold Back.selfT; rw [if_neg c]; rfl⟩
  have onej : ∃ N, ∀ k, N ≤ k → (jumpT (blkT lf k) U).isSome = true := by
    by_cases c : U.dropLast.dropLast ≠ [] ∧ U = Product.advance U.dropLast.dropLast
    · have pos : 2 < U.length := by
        have := List.length_pos_iff.mpr c.1
        simp only [List.length_dropLast] at this; omega
      obtain ⟨N,q⟩ := left (U.length-2) (by omega)
      rw [show U.take (U.length-2) = U.dropLast.dropLast by
        rw [List.dropLast_eq_take,List.dropLast_eq_take,List.length_take,List.take_take]; congr 1; omega] at q
      exact ⟨N,fun k l => by unfold jumpT; rw [if_pos c]; exact q k l⟩
    · exact ⟨0,fun k _ => by unfold jumpT; rw [if_neg c]; rfl⟩
  have two : ∃ N, ∀ k, N ≤ k → ∀ i < U.length, (Back.cutT (blkT lf k) U i).isSome = true := by
    refine all_up _ fun i _ => ?_
    by_cases c : (0 < i ∧ i < U.length) ∧ (U = layer 0 (U.take i) (unlayer 0 i (U.drop i)) ∨ U = layer 1 (U.take i) (unlayer 1 i (U.drop i)))
    swap
    · exact ⟨0,fun k _ => by unfold Back.cutT; rw [if_neg c]; rfl⟩
    obtain ⟨N,q⟩ := left i c.1.2
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (q N le_rfl)
    rcases b with _|_
    · exact ⟨N,fun k l => by unfold Back.cutT; rw [if_pos c,blkT_mono l _ _ e]; rfl⟩
    obtain ⟨x,bV,_⟩ := (blkT_in iff N e).block ok
    have right : ∀ p, ∃ N, ∀ k, N ≤ k → (Back.rightT (blkT lf k) p U i).isSome = true := by
      intro p
      by_cases d : U = layer p (U.take i) (unlayer p i (U.drop i))
      · have ln := congrArg List.length d
        rw [Compose.Tm.lay_len,List.length_take] at ln
        obtain ⟨M,q⟩ := up (ihn _ (by omega) (unlayer p i (U.drop i)) T (.under (p:=p) (.of bV) (d ▸ s)) vT sT h rfl rfl)
        exact ⟨M,fun k l => by unfold Back.rightT; rw [if_pos d]; exact q k l⟩
      · exact ⟨0,fun k _ => by unfold Back.rightT; rw [if_neg d]; rfl⟩
    obtain ⟨M,q0⟩ := right 0
    obtain ⟨K,q1⟩ := right 1
    refine ⟨max N (max M K),fun k l => ?_⟩
    unfold Back.cutT
    rw [if_pos c,blkT_mono (show N ≤ k by omega) _ _ e]
    exact Ans3.or_done (s:=fun _ => Back.rightT (blkT lf k) 1 U i) (q0 k (by omega)) (q1 k (by omega))
  have three : ∃ N, ∀ k, N ≤ k → (Back.fiveT (blkT lf k) U).isSome = true := by
    unfold Back.fiveT
    cases e : next5 U with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some W =>
      obtain ⟨T',s',f⟩ := s.five p.linked p.valid (next5_iff.mp e)
      have g : rawStep (stem++T) 0 = some (stem++T') := by simp [rawStep,f.1,f.2]
      obtain ⟨k,l⟩ := tall_child h g (.refl _)
      obtain ⟨N,q⟩ := up (iha _ l _ _ _ s' (raw_call_valid vT g) (raw_stable vT sT ⟨0,g⟩) k rfl rfl)
      exact ⟨N,fun k l => q k l⟩
  obtain ⟨N,a⟩ := one
  obtain ⟨J,j⟩ := onej
  obtain ⟨M,b⟩ := two
  obtain ⟨K,c⟩ := three
  refine ⟨max J (max N (max M K))+1,?_⟩
  rw [blkT,if_pos (preB_iff.mpr p)]
  split
  · rfl
  · exact Ans3.or_done (a _ (by omega)) (Ans3.or_done (j _ (by omega)) (Ans3.or_done (anyT_done (b _ (by omega))) (c _ (by omega))))
/-! ## The class -/

/-- Blocks over the leaves of `OrdA`, with both operations. -/
abbrev BlkE : Pat → Prop := BlkY Wide.LeafA
theorem BlkE.low (h : BlkE U) : ∃ x, Block U x ∧ x < height εF := BlkY.block leafA_ok h

def WideE (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkE U
/-- **The class**: `OrdA` with these blocks. -/
abbrev OrdE (P : Pat) : Prop := JointInput WideE P

theorem of_ordB (h : OrdB P) : OrdE P :=
  h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,.of b⟩
theorem BlkE.ordE (h : BlkE U) : OrdE (stem++U) := .extra (BlkE.low h).choose_spec.1.root.valid (.inr ⟨U,rfl,h⟩)

/-- **Every tape of the class has a rank below the height.** -/
theorem OrdE.low (h : OrdE P) : Joint.Low P := by
  induction h with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact OrdK.low (.extra v k)
    · obtain ⟨x,b,l⟩ := BlkE.low h
      exact ⟨x,b.rank,l⟩
  | add hu hv s d iu iv =>
    obtain ⟨x,rx,lx⟩ := iu
    obtain ⟨y,ry,ly⟩ := iv
    exact ⟨_,add_isolated hu.valid s hv.valid d rx ry,height_add lx ly⟩
  | times u s d l iu =>
    obtain ⟨x,rx,lx⟩ := iu
    exact ⟨_,omega_pointer_rank l u.valid s d rx,height_times lx⟩
  | back q v w iq =>
    obtain ⟨x,rx,lx⟩ := iq
    refine ⟨_,unary_rank w rx,?_⟩
    split
    · exact height_add lx one_low
    · exact lx

/-- **The ranks are the same as for `OrdA`**: all ordinals below the height. -/
theorem ordE_ranks : (∃ P, OrdE P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := OrdE.low h
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨P,h,r⟩ := Wide.ordA_ranks.mpr l
    exact ⟨P,of_ordB h.toB,r⟩

/-! ## The test -/

/-- The leaf test, over a test `lf` for the leaves of blocks. -/
def leafP (lf : Pat → Bool) (k : ℕ) (P : Pat) : Ans3 :=
  if Tool.leafKR Tool.reader P = true then some true else if P = stem ++ P.drop 3 then blkT lf k (P.drop 3) else some false
/-- **The test for `OrdE`**, with a budget. -/
def inE : ℕ → Pat → Ans3 := askP (leafP Wide.leafAB)

theorem leafP_grow (k : ℕ) (P : Pat) : Grow (leafP lf k P) (leafP lf (k+1) P) := by
  unfold leafP
  split
  · exact fun _ h => h
  split
  · exact blkT_succ _ _
  · exact fun _ h => h

/-- The leaves of the class, as a function that is not computed. -/
noncomputable def leafX (P : Pat) : Bool := @decide (Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkE U) (Classical.propDecidable _)
theorem leafX_iff : leafX P = true ↔ Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkE U := @decide_eq_true_iff _ (Classical.propDecidable _)

theorem clsX_iff : Cls leafX P ↔ OrdE P := cls_joint fun P v => by
  unfold WideE
  rw [leafX_iff,Tool.leafKR_eq,leafK_iff v]
  simp only [or_assoc]

theorem leafP_right (k : ℕ) (P : Pat) (b : Bool) (h : leafP Wide.leafAB k P = some b) : leafX P = b := by
  unfold leafP at h
  split at h
  next c => cases h; exact leafX_iff.mpr (.inl c)
  next c =>
  split at h
  next e =>
    cases b with
    | true => exact leafX_iff.mpr (.inr ⟨_,e,blkT_in (fun _ => Wide.leafAB_iff) k h⟩)
    | false =>
      refine Bool.eq_false_iff.mpr fun q => ?_
      rcases leafX_iff.mp q with q|⟨U,rfl,b⟩
      · exact c q
      · exact blkT_cls (fun _ => Wide.leafAB_iff) leafA_ok b k h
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
  · obtain ⟨N,h⟩ := blkT_halts (U:=P.drop 3) (fun _ => Wide.leafAB_iff) leafA_ok (e ▸ r)
    exact ⟨N,fun k l => by unfold leafP; rw [if_neg c,if_pos e]; exact h k l⟩
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_neg c,if_neg e]; rfl⟩

/-- **`OrdE` is decidable on valid ranked tapes.** -/
def decOrdE (v : Valid P) (r : Ranked P) : Decidable (OrdE P) :=
  have h : ∃ k, (inE k P).isSome = true := let ⟨N,h⟩ := inE_halts v r; ⟨N,h N le_rfl⟩
  match e : inE (Nat.find h) P with
  | some true => .isTrue (inE_yes e)
  | some false => .isFalse (inE_no e)
  | none => absurd (Nat.find_spec h) (by rw [e]; exact Bool.false_ne_true)

/-! ## Tests that the kernel can run -/

/-- `inE` with the test for wide blocks without sorting. -/
def inET : ℕ → Pat → Ans3 := askP (leafP fun U => Wide.leafBF U || Count.wideKB U)
theorem inET_eq : inET = inE := by unfold inET inE Wide.leafAB; rw [Count.wideKB_eq]

/-! ## Which tapes are in -/

theorem core_in : BlkE Count.coreU := .leaf (.inr Count.coreU_wide)
theorem iter_in (h : BlkE U) (l : U ≠ []) : ∀ n, BlkE (Product.advance^[n] U)
  | 0 => h
  | n+1 => by rw [Function.iterate_succ_apply']; exact .jump (iter_in h l n) (adv_ne l n)
theorem ready_in (h : BlkE U) (l : U ≠ []) : ∀ n, BlkE (Calc.ready^[n] U)
  | 0 => h
  | n+1 => by
    rw [Function.iterate_succ_apply']
    refine .self (ready_in h l n) ?_
    cases n with
    | zero => exact l
    | succ n => rw [Function.iterate_succ_apply']; simp [Calc.ready]
/-- **All calls of these closed tapes are in the class**, and all calls of a tape that ends with one ε-jump. -/
theorem calls_in (h : BlkE U) (l : U ≠ []) (m : ℕ) :
    (∃ Q, rawStep (stem++closeAt U (epsStep (slot U))) m = some Q ∧ OrdE Q) ∧ ∃ Q, rawStep (stem++Product.advance U) m = some Q ∧ OrdE Q := by
  obtain ⟨x,b,_⟩ := BlkE.low h
  exact ⟨⟨_,(close_calls b l m).2,BlkE.ordE (iter_in h l _)⟩,⟨_,(jump_calls b l m).2,BlkE.ordE (ready_in h l _)⟩⟩
/-- **`farQ`, its first eleven rows and `eightT` are in the class**; none of them is in `OrdB`. -/
theorem far_in : (OrdE Count.farQ ∧ OrdE (Count.farQ.take 11) ∧ OrdE Count.eightT) ∧ ¬ OrdB Count.farQ ∧ ¬ OrdB (Count.farQ.take 11) ∧ ¬ OrdB Count.eightT := by
  obtain ⟨_,q,r,e,_⟩ := farP_shape
  refine ⟨⟨?_,?_,?_⟩,still_out.2.1,still_out.2.2,still_out.1⟩
  · rw [q]; exact BlkE.ordE (iter_in core_in (by decide) 2)
  · rw [r]; exact BlkE.ordE (iter_in core_in (by decide) 1)
  · rw [e]; exact BlkE.ordE (.jump (.of cube_in) (by decide))
/-- The four tapes with four rows of `out4` stay outside. -/
theorem four_outE (h : P ∈ Count.out4) : ¬ OrdE P :=
  inE_no (k:=4) (by rw [← inET_eq]; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : Count.out4.all (fun P => decide (inET 4 P = some false)) = true) P h))
end Entry
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.close_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.farP_shape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.inE_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.inE_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.far_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.ordE_ranks
