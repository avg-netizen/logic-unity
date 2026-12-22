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

/-! ## One step over a reading base -/

theorem next_initial' (g : Jumps T F) (hr : ∃ U', U = nodeRow 3 4 :: U') {s : O}
    (hU : Block U z) (e : (ω:O)^z=z) (hV : Block V a)
    (dV : InPlace U (V ++ [nodeRow 3 (slot V)])) (dW : InPlace U (W ++ [nodeRow 3 (slot W)]))
    (hS : Block (img T U V W) s) :
    InPlace (U ++ movePosition T (slot U))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
  obtain ⟨U',rfl⟩ := hr
  exact next_initial g hU e hV dV dW hS

theorem reader_initial' (g : Jumps T F) (hr : ∃ U', U = nodeRow 3 4 :: U') {s : O}
    (hU : Block U z) (e : (ω:O)^z=z) (hV : Block V a)
    (dW : InPlace U (W ++ [nodeRow 3 (slot W)])) (hS : Block (img T U V W) s) :
    InPlace (U ++ Product.withReader (atBlock V) T (slot U))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
  obtain ⟨U',rfl⟩ := hr
  exact reader_initial g hU e hV dW hS

/-- **One step of a tower over a general position.** Position block `V` of rank a below
`zr F (n+1)`, coefficient block `W` of rank b, over the reading base with `k` segments whose
rank is below the rank of the move. -/
theorem tower_step (g : Jumps T F) {n k : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (ha : a < zr F (n+1)) (hb : b < zr F (n+1+1))
    (hi : rB F a n k < nextOf (level a F b) a)
    (dW : InPlace (seqB T V n k) (W ++ [nodeRow 3 (slot W)])) :
    Block (img T (seqB T V n k) V W) (nextOf (level a F b) a) ∧
      zr F (n+1) ≤ nextOf (level a F b) a ∧ nextOf (level a F b) a < zr F (n+1+1) ∧
      InPlace (pb T (n+1)) (img T (seqB T V n k) V W ++
        [nodeRow 3 (slot (img T (seqB T V n k) V W))]) ∧
      rB F a n (k+1) < nextOf (level a F (nextOf (level a F b) a)) a ∧
      InPlace (seqB T V n (k+1)) (img T (seqB T V n k) V W ++
        [nodeRow 3 (slot (img T (seqB T V n k) V W))]) := by
  have v := g.normal
  have e := g.eps
  have hU := seqB_block g hV n k
  have eU := rB_eps g a n k
  have blk : Block (img T (seqB T V n k) V W) (nextOf (level a F b) a) :=
    free_base g hV hW hU eU (seqB_len T V n k) (ha.le.trans (rB_ge g a n k)) hi
  have t2 : InPlace (seqB T V n (k+1)) (img T (seqB T V n k) V W ++
      [nodeRow 3 (slot (img T (seqB T V n k) V W))]) := by
    rw [seqB_succ g hV]
    exact reader_initial' g (seqB_root T V n k) hU eU hV dW blk
  refine ⟨blk,(rB_ge g a n k).trans hi.le,?_,(seqB_inplace g hV n dV k).trans t2,?_,t2⟩
  · rw [zr_succ F (n+1)]
    refine window_top v e ha ?_
    rw [← zr_succ]
    exact hb
  · rw [rB_succ]
    exact next_below v e hi (hi.trans_le (reach_coeff v e
      (next_spec (level_normal v e a (nextOf (level a F b) a)) a).1.2))

/-! ## The class: position-led moves and towers over a position of equal rank -/

namespace Src

/-- `q` is a move whose position has the rank of `p`. -/
def twr (p : Src) : Src → Bool
  | .seed => false
  | .mv p2 _ => p.term.exactEq p2.term

/-- The level. A move is admitted when its coefficient is at most as deep as its position, or
is one level deeper and is itself a move at a position of the same rank. -/
def lv3 : Src → Option ℕ
  | .seed => some 0
  | .mv p q =>
    match lv3 p, lv3 q with
    | some n, some k =>
      if k ≤ n then some (n+1) else if k = n+1 ∧ twr p q = true then some (n+1) else none
    | _, _ => none

/-- The number of reading segments under the image. -/
def ht3 : Src → ℕ
  | .seed => 0
  | .mv p q =>
    match lv3 p, lv3 q with
    | some n, some k => if k ≤ n then 0 else ht3 q + 1
    | _, _ => 0

/-- The image and the position block of its last frame. In a tower the position block is
the one of the bottom move. -/
def imp (T : ℕ → Pat) : Src → Pat × Pat
  | .seed => (factorRows,[])
  | .mv p q =>
    let V := if (lv3 q).getD 0 ≤ (lv3 p).getD 0 then (imp T p).1 else (imp T q).2
    (img T (seqB T V ((lv3 p).getD 0) (ht3 (.mv p q))) V (imp T q).1,V)

variable {p q : Src} {n k : ℕ}

theorem lv3_mv {m : ℕ} (h : (Src.mv p q).lv3 = some m) :
    ∃ n k, p.lv3 = some n ∧ q.lv3 = some k ∧ m = n+1 ∧
      (k ≤ n ∨ (¬ k ≤ n ∧ k = n+1 ∧ twr p q = true)) := by
  rw [lv3] at h
  cases hp : p.lv3 with
  | none => simp [hp] at h
  | some n =>
    cases hq : q.lv3 with
    | none => simp [hp,hq] at h
    | some k =>
      simp only [hp,hq] at h
      by_cases c : k ≤ n
      · rw [if_pos c] at h
        exact ⟨n,k,rfl,rfl,(Option.some.inj h).symm,.inl c⟩
      · rw [if_neg c] at h
        by_cases d : k = n+1 ∧ twr p q = true
        · rw [if_pos d] at h
          exact ⟨n,k,rfl,rfl,(Option.some.inj h).symm,.inr ⟨c,d.1,d.2⟩⟩
        · rw [if_neg d] at h
          cases h

theorem ht3_led (hp : p.lv3 = some n) (hq : q.lv3 = some k) (c : k ≤ n) :
    (Src.mv p q).ht3 = 0 := by
  rw [ht3,hp,hq]
  exact if_pos c

theorem ht3_twr (hp : p.lv3 = some n) (hq : q.lv3 = some k) (c : ¬ k ≤ n) :
    (Src.mv p q).ht3 = q.ht3 + 1 := by
  rw [ht3,hp,hq]
  exact if_neg c

theorem imp_led (T : ℕ → Pat) (hp : p.lv3 = some n) (hq : q.lv3 = some k) (c : k ≤ n) :
    imp T (.mv p q) =
      (img T (seqB T (imp T p).1 n 0) (imp T p).1 (imp T q).1,(imp T p).1) := by
  rw [imp,ht3_led hp hq c,hp,hq]
  simp only [Option.getD_some,if_pos c]

theorem imp_twr (T : ℕ → Pat) (hp : p.lv3 = some n) (hq : q.lv3 = some k) (c : ¬ k ≤ n) :
    imp T (.mv p q) =
      (img T (seqB T (imp T q).2 n (q.ht3+1)) (imp T q).2 (imp T q).1,(imp T q).2) := by
  rw [imp,ht3_twr hp hq c,hp,hq]
  simp only [Option.getD_some,if_neg c]

/-- What a move provides to a further move at a position of the same rank. -/
def Tw (T : ℕ → Pat) (F : O → O) (p s : Src) (n : ℕ) : Prop :=
  Block (imp T s).2 (p.term.rank F) ∧
  InPlace (pb T n) ((imp T s).2 ++ [nodeRow 3 (slot (imp T s).2)]) ∧
  rB F (p.term.rank F) n (s.ht3+1) <
    nextOf (level (p.term.rank F) F (s.term.rank F)) (p.term.rank F) ∧
  InPlace (seqB T (imp T s).2 n (s.ht3+1)) ((imp T s).1 ++ [nodeRow 3 (slot (imp T s).1)])

/-- **The recursion on the class.** -/
theorem spec3 (g : Jumps T F) : ∀ (s : Src) (m : ℕ), s.lv3 = some m →
    Block (imp T s).1 (s.term.rank F) ∧ zr F m ≤ s.term.rank F ∧ s.term.rank F < zr F (m+1) ∧
      InPlace (pb T m) ((imp T s).1 ++ [nodeRow 3 (slot (imp T s).1)]) ∧
      ∀ p q n, s = .mv p q → p.lv3 = some n → Tw T F p s n
  | .seed, m, h => by
    obtain rfl : 0 = m := Option.some.inj h
    refine ⟨(Mixed.exact g .seed trivial).block,(seed_rank g).ge,?_,?_,?_⟩
    · rw [show Src.seed.term = Mixed.seed from rfl,seed_rank g]
      exact zr_lt g 0
    · rw [pb_zero]
      exact seed_inplace g.toSegment
    · intro p q n h
      cases h
  | .mv p q, m, h => by
    obtain ⟨n,k,hp,hq,rfl,cs⟩ := lv3_mv h
    obtain ⟨bp,lop,hip,dp,_⟩ := spec3 g p n hp
    obtain ⟨bq,loq,hiq,dq,tq⟩ := spec3 g q k hq
    have v := g.normal
    have e := g.eps
    have mr := term_rank g p q
    have one : 1 < q.term.rank F := strong.trans_le ((zr_mono g (Nat.zero_le k)).trans loq)
    rcases cs with c|⟨c,kn,tw⟩
    · have hi : rB F (p.term.rank F) n 0 <
          nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F) := by
        change zr F (n+1) < _
        rw [zr_succ]
        exact window_lo v e lop one
      have dW : InPlace (seqB T (imp T p).1 n 0)
          ((imp T q).1 ++ [nodeRow 3 (slot (imp T q).1)]) := by
        rw [seqB_zero]
        exact pb_keep g c dq
      have hb : q.term.rank F < zr F (n+1+1) :=
        hiq.trans_le (zr_mono g (by omega))
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := tower_step g bp dp bq hip hb hi dW
      rw [imp_led T hp hq c,mr]
      refine ⟨s1,s2,s3,s4,?_⟩
      intro p0 q0 n0 hs hp0
      obtain ⟨rfl,rfl⟩ := Src.mv.inj hs
      obtain rfl : n = n0 := Option.some.inj (hp.symm.trans hp0)
      unfold Tw
      rw [imp_led T hp hq c,ht3_led hp hq c,mr]
      exact ⟨bp,dp,s5,s6⟩
    · subst kn
      cases q with
      | seed => cases tw
      | mv p2 q2 =>
        have ea : p.term.rank F = p2.term.rank F := (Mixed.exactEq_iff g _ _).mp tw
        obtain ⟨n2,_,hp2,_,e2,_⟩ := lv3_mv hq
        obtain rfl : n = n2 := by omega
        obtain ⟨hV,dV,t1,t2⟩ := tq p2 q2 n rfl hp2
        rw [← ea] at hV t1
        obtain ⟨s1,s2,s3,s4,s5,s6⟩ := tower_step g hV dV bq hip hiq t1 t2
        rw [imp_twr T hp hq c,mr]
        refine ⟨s1,s2,s3,s4,?_⟩
        intro p0 q0 n0 hs hp0
        obtain ⟨rfl,rfl⟩ := Src.mv.inj hs
        obtain rfl : n = n0 := Option.some.inj (hp.symm.trans hp0)
        unfold Tw
        rw [imp_twr T hp hq c,ht3_twr hp hq c,mr]
        exact ⟨hV,dV,s5,s6⟩

/-- Every source of the class has an accepted name in the first root. -/
theorem named3 (g : Jumps T F) (s : Src) {m : ℕ} (h : s.lv3 = some m) :
    ∃ c, nameChild T (0,c) = some (stem ++ (imp T s).1) :=
  named_of_inplace g m (spec3 g s m h).2.2.2.1

end Src

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
