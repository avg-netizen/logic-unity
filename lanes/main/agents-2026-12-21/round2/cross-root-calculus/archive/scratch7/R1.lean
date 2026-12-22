import LogicUnity.CrossRepo.RoadCrossRootCalcLevel

/-!
# CROSS-ROOT: towers over a general position (reading bases)
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W D B X : Pat} {a b z : O} {p i m pivot : ℕ}

/-! ## Reading bases at a general position -/

/-- Below a self-position tape, everything below the doubled frame of a block whose initial
node is in place below the base. -/
theorem frames_inplace (g : Jumps T F) (hU : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (hV : Block V a) (dV : InPlace U (V ++ [nodeRow 3 (slot V)]))
    (d4 : InPlace (U ++ Product.attach (extendBy V (atBlock V)) T (slot U)) X) :
    InPlace (U ++ movePosition T (slot U)) X := by
  have g4 := slot_gt l
  have hBc := (hV.position.atOne g).step hU e l
  have d3 : InPlace (U ++ Product.attach (atBlock (V ++ [nodeRow 3 (slot V)])) T (slot U)) X := by
    have hb := hBc
    unfold atBlock at hb ⊢
    rw [extend_open] at hb
    have lp : 0 < (Product.placed (arityPair (slot U) (slot (U++T (slot U)))) V
        (slot (U++Product.attach pairAt T (slot U)))).length := by
      rw [Product.placed,List.length_append]
      exact Nat.add_pos_left (show 0<2 by decide) _
    have lT : 0 < (U++Product.attach pairAt T (slot U)).length := by
      rw [List.length_append]
      omega
    rw [extend_open,placed_first (arityPair (slot U) (slot (U++T (slot U)))) _ _
      (show 0<2 by decide)]
    refine inplace_close hb lp lT 0 ?_
    rw [extend_iter pair_frame g.toSegment l V (2^(0+1))]
    exact d4
  have hBp := (unit.position.atOne g).step hU e l
  have d2 : InPlace (layer (slot (U++Product.attach pairAt T (slot U))-3)
      (U++Product.attach (atBlock []) T (slot U)) U) X := by
    refine (InPlace.layered hBp dV hU).trans ?_
    rw [← pos_layer]
    exact d3
  have p : slot U < slot (U++Product.attach pairAt T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right ((pair_frame.attach g.toSegment).pos g4)
  have q : slot (U++Product.attach pairAt T (slot U)) <
      slot (U++Product.attach (atBlock []) T (slot U)) := by
    rw [atBlock,extend_open,slot_add (_++_)]
    exact Nat.lt_add_of_pos_right (show 0<2 by decide)
  have w := (hU.position.atOne g).step hU e l
  have u : Root (lay (slot (U++Product.attach pairAt T (slot U))-3)
      (U++Product.attach (atBlock []) T (slot U)) U) := by
    rw [← pos_lay]
    exact w.root
  have mm1 := (read_M hU.root.valid hBp.root.valid l p q u).2
  have eq : U ++ movePosition T (slot U) = U++Product.attach (atBlock []) T (slot U)++
      [readAt (slot U) (slot (U++Product.attach pairAt T (slot U)))
        (slot (U++Product.attach (atBlock []) T (slot U)))] := by
    rw [movePosition,slot_add,slot_add]
    simp only [List.append_assoc]
  rw [eq]
  refine .upper (readAt_upper g4 p q) ?_ d2
  rw [as_layer,← List.append_assoc]
  exact mm1

/-- The self-position base `pb T n` followed by `k` reading segments at position block `V`. -/
def seqB (T : ℕ → Pat) (V : Pat) (n k : ℕ) : Pat :=
  Product.sequence (pb T n) (Product.withReader (atBlock V) T (slot (pb T n))) k

noncomputable def rB (F : O → O) (a : O) (n k : ℕ) : O := (sliding a F)^[k] (zr F (n+1))

theorem seqB_zero (T : ℕ → Pat) (V : Pat) (n : ℕ) : seqB T V n 0 = pb T n := sequence_zero _ _

theorem seqB_succ (g : Jumps T F) (hV : Block V a) (n k : ℕ) :
    seqB T V n (k+1) = seqB T V n k ++ Product.withReader (atBlock V) T (slot (seqB T V n k)) :=
  (hV.position.toFrames.reader g.toSegment).repeat_step (pb_len T n) k

theorem seqB_block (g : Jumps T F) (hV : Block V a) (n k : ℕ) :
    Block (seqB T V n k) (rB F a n k) :=
  hV.position.copies g (pb_block g n) (zr_eps g (n+1)) (pb_len T n) k

theorem rB_succ (F : O → O) (a : O) (n k : ℕ) :
    rB F a n (k+1) = nextOf (level a F (rB F a n k)) (rB F a n k) := by
  rw [rB,Function.iterate_succ_apply']
  rfl

theorem rB_eps (g : Jumps T F) (a : O) (n k : ℕ) : (ω:O)^(rB F a n k) = rB F a n k := by
  cases k with
  | zero => exact zr_eps g (n+1)
  | succ k =>
    rw [rB,Function.iterate_succ_apply']
    exact sliding_eps g.normal g.eps _ _

theorem rB_ge (g : Jumps T F) (a : O) (n k : ℕ) : zr F (n+1) ≤ rB F a n k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rB,Function.iterate_succ_apply']
    exact ih.trans (sliding_up g.normal g.eps _ _).le

theorem seqB_len (T : ℕ → Pat) (V : Pat) (n k : ℕ) : 0 < (seqB T V n k).length := by
  unfold seqB Product.sequence
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le (pb_len T n) (Nat.le_add_right _ _)

theorem seqB_root (T : ℕ → Pat) (V : Pat) (n k : ℕ) : ∃ U', seqB T V n k = nodeRow 3 4 :: U' :=
  ⟨_,rfl⟩

/-- **Reading bases at any position** whose initial node is in place below `pb T n` are in
place below the next self-position base. -/
theorem seqB_inplace (g : Jumps T F) (hV : Block V a) (n : ℕ)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (k : ℕ) :
    InPlace (pb T (n+1)) (seqB T V n (k+1)) := by
  have hb := hV.position.read g (pb_block g n) (zr_eps g (n+1)) (pb_len T n)
  have l' : 0 < (Product.withReader (atBlock V) T (slot (pb T n))).length :=
    (hV.position.toFrames.reader g.toSegment).pos (slot_gt (pb_len T n))
  rw [pb_succ g]
  refine frames_inplace g (pb_block g n) (zr_eps g (n+1)) (pb_len T n) hV dV ?_
  refine .pre ((List.prefix_append_right_inj _).mpr
    (extend_prefix (atBlock V) T V (slot (pb T n)))) ?_
  rw [extend_eq,cap_eq]
  exact inplace_close hb l' (pb_len T n) k
    (.pre (sequence_mono (Nat.lt_two_pow_self (n:=k+1)).le) (.refl _))

/-! ## Names from in-place descent below a self-position base -/

theorem lay_nil (V : Pat) : lay 0 [] V = stem ++ V := by
  have id' : ∀ x, jump 0 0 x = x := by
    intro x
    unfold jump sh
    split_ifs <;> omega
  unfold lay relabel
  rw [List.append_nil]
  congr 1
  conv_rhs => rw [← List.map_id V]
  refine List.map_congr_left fun r _ => ?_
  change (List.map (jump 0 0) r.1, r.2) = r
  rw [funext id']
  simp

/-- A block that is in place below a self-position base, followed by one more row, is the
child of an accepted name of the first root. -/
theorem named_of_inplace (g : Jumps T F) (n : ℕ) {r : Row × ℕ}
    (d : InPlace (pb T n) (W ++ [r])) : ∃ c, nameChild T (0,c) = some (stem ++ W) := by
  have a0 := pb_reached g n
  have r0 := (rootAt g 0).1.reached a0
  have a1 : Reaches (stem ++ (pb T n ++ movePosition T (slot (pb T n)))) (stem ++ pb T n) :=
    reach_pre r0 ((List.prefix_append_right_inj stem).mpr (List.prefix_append _ _))
      (by rw [stem_len]; omega)
  have r1 := r0.reached a1
  obtain ⟨a2,_⟩ := InPlace.under (pivot:=0) unit d (pb_block g n) (by rw [lay_nil]; exact r1)
  rw [lay_nil,lay_nil] at a2
  obtain ⟨xs,w⟩ := reach_walk (a0.trans (a1.trans a2))
  have p : stem ++ W <+: stem ++ (W ++ [r]) :=
    (List.prefix_append_right_inj stem).mpr (List.prefix_append _ _)
  obtain ⟨c,k⟩ := located_at g w (k:=(stem ++ W).length) (by rw [stem_len]; omega)
    (by rw [stem_len,stem_len,List.length_append,List.length_singleton]; omega)
  exact ⟨c,by rw [k]; exact congrArg some (List.prefix_iff_eq_take.mp p).symm⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
