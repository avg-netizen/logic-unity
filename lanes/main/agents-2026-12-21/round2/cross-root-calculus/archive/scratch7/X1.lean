import LogicUnity.CrossRepo.RoadCrossRootCalcReading

/-!
# CROSS-ROOT: a coefficient at a position of the same level and smaller rank

* `Src.coef_below`: the initial node over the coefficient image of a move of the class is in
  place below the image of the move (through the base, which is a prefix).
* `cross_step`: if a block `Y` of the smaller position rank has its initial node in place
  below the position block `V`, then the move is a tower step over one reading segment at
  `V`, with coefficient image `img T (pb T n) Y W`.
* `cross_named`: the smallest source of this kind has an accepted name in the first root.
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

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W Y D B X : Pat} {a b z : O} {p i m pivot : ℕ}

/-- Below the frame with an initial node in the position: everything below the doubled frame. -/
theorem double_inplace (g : Jumps T F) (hU : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (hV : Block V a)
    (d4 : InPlace (U ++ Product.attach (extendBy V (atBlock V)) T (slot U)) X) :
    InPlace (U ++ Product.attach (atBlock (V ++ [nodeRow 3 (slot V)])) T (slot U)) X := by
  have hb := (hV.position.atOne g).step hU e l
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

/-- **The cross step.** Position block `V` of rank a at level `n`; a block `Y` of smaller
rank a₂ of the same level whose initial node is in place below `V`; coefficient block `W` of
rank b₂. Then `Z = img T (pb T n) Y W` has rank β = `nextOf (level a₂ F b₂) a₂`, its initial
node is in place below the reading base with one segment at `V`, and the tape over that base
with position `V` and coefficient `Z` is a tower step of rank `nextOf (level a F β) a`. -/
theorem cross_step (g : Jumps T F) {n : ℕ} {a2 b2 : O} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hY : Block Y a2)
    (dY : InPlace V (Y ++ [nodeRow 3 (slot Y)])) (hW : Block W b2)
    (dW : InPlace (pb T n) (W ++ [nodeRow 3 (slot W)]))
    (ha : a < zr F (n+1)) (lo2 : zr F n ≤ a2) (lt : a2 < a) (one : 1 < b2)
    (hb2 : b2 < zr F (n+1+1)) :
    Block (img T (pb T n) Y W) (nextOf (level a2 F b2) a2) ∧
      InPlace (seqB T V n 1) (img T (pb T n) Y W ++ [nodeRow 3 (slot (img T (pb T n) Y W))]) ∧
      Block (img T (seqB T V n 1) V (img T (pb T n) Y W))
        (nextOf (level a F (nextOf (level a2 F b2) a2)) a) ∧
      InPlace (pb T (n+1)) (img T (seqB T V n 1) V (img T (pb T n) Y W) ++
        [nodeRow 3 (slot (img T (seqB T V n 1) V (img T (pb T n) Y W)))]) := by
  have v := g.normal
  have e := g.eps
  have hU := pb_block (T:=T) g n
  have eU := zr_eps g (n+1)
  have lU := pb_len T n
  have hiZ : zr F (n+1) < nextOf (level a2 F b2) a2 := by
    rw [zr_succ]
    exact window_lo v e lo2 one
  have blkZ : Block (img T (pb T n) Y W) (nextOf (level a2 F b2) a2) :=
    free_base g hY hW hU eU lU (lt.le.trans ha.le) hiZ
  have hBp := (unit.position.atOne g).step hU eU lU
  obtain ⟨up,mm,_⟩ := coeff_M g hU eU lU hV
  have d8 : InPlace (pb T n ++ Product.attach (atBlock (Y ++ [nodeRow 3 (slot Y)])) T
      (slot (pb T n)))
      (img T (pb T n) Y W ++ [nodeRow 3 (slot (img T (pb T n) Y W))]) :=
    double_inplace g hU eU lU hY (.pre ((List.prefix_append_right_inj _).mpr
      (reader_prefix _ T _ _)) (reader_initial' g (pb_root T n) hU eU hY dW blkZ))
  have d7 : InPlace (pb T n ++ Product.attach (atBlock V) T (slot (pb T n)))
      (img T (pb T n) Y W ++ [nodeRow 3 (slot (img T (pb T n) Y W))]) := by
    rw [pos_layer T (pb T n) V]
    refine (InPlace.layered hBp dY hV).trans ?_
    rw [← pos_layer]
    exact d8
  have dZ : InPlace (seqB T V n 1)
      (img T (pb T n) Y W ++ [nodeRow 3 (slot (img T (pb T n) Y W))]) := by
    have d6 : InPlace (layer (slot (pb T n++T (slot (pb T n)))-3)
        (pb T n++Product.attach (atBlock V) T (slot (pb T n))) (pb T n))
        (img T (pb T n) Y W ++ [nodeRow 3 (slot (img T (pb T n) Y W))]) :=
      .pre (by unfold layer; exact List.prefix_append _ _) d7
    rw [seqB_succ g hV n 0,seqB_zero,reader_eq]
    refine .upper up ?_ d6
    rw [as_layer,← List.append_assoc]
    exact mm
  have hi : rB F a n 1 < nextOf (level a F (nextOf (level a2 F b2) a2)) a := by
    rw [rB_succ]
    exact next_below v e hiZ (hiZ.trans_le (reach_coeff v e
      (next_spec (level_normal v e a (nextOf (level a2 F b2) a2)) a).1.2))
  have hb : nextOf (level a2 F b2) a2 < zr F (n+1+1) := by
    rw [zr_succ F (n+1)]
    refine window_top v e (lt.trans ha) ?_
    rw [← zr_succ]
    exact hb2
  obtain ⟨s1,_,_,s4,_,_⟩ := tower_step g hV dV blkZ ha hb hi dZ
  exact ⟨blkZ,dZ,s1,s4⟩

namespace Src

variable {p q : Src} {n k : ℕ}

/-- The initial node over the coefficient image of a move of the class is in place below
the image of the move. -/
theorem coef_below (g : Jumps T F) (hs : (Src.mv p q).lv3 = some m) :
    InPlace (imp T (.mv p q)).1 ((imp T q).1 ++ [nodeRow 3 (slot (imp T q).1)]) := by
  obtain ⟨n,k,hp,hq,_,cs⟩ := lv3_mv hs
  obtain ⟨_,_,_,dq,tq⟩ := spec3 (T:=T) g q k hq
  rcases cs with c|⟨c,kn,tw⟩
  · rw [imp_led T hp hq c]
    refine .pre (List.prefix_append _ _) ?_
    rw [seqB_zero]
    exact pb_keep g c dq
  · subst kn
    cases q with
    | seed => cases tw
    | mv p2 q2 =>
      obtain ⟨n2,_,hp2,_,e2,_⟩ := lv3_mv hq
      obtain rfl : n = n2 := by omega
      rw [imp_twr T hp hq c]
      exact .pre (List.prefix_append _ _) (tq p2 q2 n rfl hp2).2.2.2

theorem lv3_tower (hp : p.lv3 = some n) {p2 q2 : Src} (hq : (Src.mv p2 q2).lv3 = some (n+1))
    (e : p.term.exactEq p2.term = true) : (Src.mv p (.mv p2 q2)).lv3 = some (n+1) := by
  rw [lv3,hp,hq]
  simp [twr,e]

/-- `move seed seed`, the tower step over it, and the smallest source whose coefficient is a
move at a position of the same level and smaller rank. -/
def t1 : Src := .mv .seed .seed
def t2 : Src := .mv .seed t1
def u0 : Src := .mv t2 (.mv t1 .seed)

/-- **The smallest instance of the remaining case is named.** -/
theorem cross_named (g : Jumps T F) :
    ∃ c, nameChild T (0,c) = some (stem ++ img T (seqB T (imp T t2).1 1 1) (imp T t2).1
        (img T (pb T 1) (imp T t1).1 factorRows)) ∧
      accepts T (0,c) = true ∧ denotes T (0,c) (u0.term.rank F) := by
  have v := g.normal
  have e := g.eps
  have h1 : t1.lv3 = some 1 := by decide
  have h2 : t2.lv3 = some 1 :=
    lv3_tower (show Src.seed.lv3 = some 0 from rfl) h1 ((Mixed.exactEq_iff g _ _).mpr rfl)
  obtain ⟨bV,_,hiV,dV,_⟩ := spec3 (T:=T) g t2 1 h2
  obtain ⟨bY,loY,_,_,_⟩ := spec3 (T:=T) g t1 1 h1
  have dY : InPlace (imp T t2).1 ((imp T t1).1 ++ [nodeRow 3 (slot (imp T t1).1)]) :=
    coef_below g h2
  have dW : InPlace (pb T 1) (factorRows ++ [nodeRow 3 (slot factorRows)]) :=
    pb_keep g (Nat.zero_le 1) (by rw [pb_zero]; exact seed_inplace g.toSegment)
  have cC : coreBound < t1.term.rank F := (zr_lt g 0).trans_le loY
  have lt : t1.term.rank F < t2.term.rank F := by
    rw [show t2 = Src.mv .seed t1 from rfl,term_rank g,show Src.seed.term = Mixed.seed from rfl,
      seed_rank g]
    have sp := next_spec (level_normal v e coreBound (t1.term.rank F)) coreBound
    have x := next_below v e cC sp.1.1
    rw [show t1 = Src.mv .seed .seed from rfl,term_rank g,
      show Src.seed.term = Mixed.seed from rfl,seed_rank g] at x ⊢
    exact x
  have hb2 : coreBound < zr F (1+1+1) :=
    (zr_lt g 0).trans ((zr_lt g 1).trans (zr_lt g 2))
  obtain ⟨_,_,blk,dI⟩ := cross_step g bV dV bY dY factor_block dW hiV loY lt strong hb2
  obtain ⟨c,k⟩ := named_of_inplace g 2 dI
  obtain ⟨acc,_,x,rx,nx,_⟩ := nameChild_sound g k
  have rk : u0.term.rank F = nextOf (level (t2.term.rank F) F
      (nextOf (level (t1.term.rank F) F coreBound) (t1.term.rank F))) (t2.term.rank F) := by
    rw [show u0 = Src.mv t2 (.mv t1 .seed) from rfl,term_rank g,term_rank g t1 .seed,
      show Src.seed.term = Mixed.seed from rfl,seed_rank g]
  rw [hasRankRaw_unique rx blk.rank,← rk] at nx
  exact ⟨c,k,acc,nx⟩

end Src

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cross_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.coef_below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.cross_named
