import LogicUnity.CrossRepo.RoadCrossRootCalcIndex

/-!
# CROSS-ROOT: limit parents that close an inscribed step, over any base

For a position block `V` and a coefficient block `W`, write `L = inscribe (atBlock V) W T`.
The limit tape `closeAt U (L (slot U))` repeats the step `L` after the body `U`.

* `advances_close`: for any advancing step, the closing row adds ω to the index.
* `free_close`: over a free base in the window the rank is `sectionAfter F a b ω`, whatever
  the base. `range_close`: over a base in the range of `level a F b`, the index plus ω.
* `twin_named`: the chain carries the same limit over its own base, with an accepted name.
* `missed`: a concrete valid limit tape that is no endpoint of a chain walk, with its rank
  and an accepted name for that rank.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}

/-! ## The closing row over an advancing step -/

theorem advances_close {T' : ℕ → Pat} {F' : O → O} {α : O} (adv : Advances T' F')
    (h : Block U (F' α)) (l : 0 < U.length) :
    Block (closeAt U (T' (slot U))) (F' (α + ω)) := by
  have h1 := adv.step h l
  have lp : 0 < (T' (slot U)).length := adv.toSegment.pos (slot_gt l)
  have k := fun m : ℕ => adv.toSegment.repeat_rank adv.step h l (2^(m+1))
  have c := Block.close h1 lp k
  have e : (⨆ m : ℕ, F' (α + 1 * ((2^(m+1) : ℕ) : O))) = F' (α + ω) := by
    obtain ⟨_,w⟩ := dyadic_cofinal (b:=1) zero_lt_one
    have n2 : IsNormal (fun x => F' (α + x)) := adv.normal.comp (isNormal_add_right α)
    have s := n2.map_iSup (g:=fun m : ℕ => 1 * ((2^(m+1) : ℕ) : O)) bddAbove_of_small
    rw [← w,one_mul] at s
    exact s.symm
  rwa [e] at c

/-- Over a base in the range of `level a F b`: the closing row adds ω to the index. -/
theorem range_close (g : Jumps T F) (hV : Block V a) (hW : Block W b) {α : O}
    (hU : Block U (level a F b α)) (l : 0 < U.length) :
    Block (closeAt U (inscribe (atBlock V) W T (slot U))) (level a F b (α + ω)) :=
  advances_close (linked_level hV hW g).advances hU l

/-- **Base independence at the limit.** Over any free base in the window the closing row of
the inscribed step has rank `sectionAfter F a b ω`. -/
theorem free_close (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (lo : a ≤ z) (hi : z < nextOf (level a F b) a) :
    Block (closeAt U (inscribe (atBlock V) W T (slot U))) (sectionAfter F a b ω) := by
  have hU0 : Block U (pre z (sectionAfter F a b) 0) := by
    rw [pre_zero]
    exact hU
  have c := advances_close (free_advances g hV hW e lo hi) hU0 l
  rwa [zero_add,pre_absorb _ _ (Ordinal.one_add_omega0)] at c

/-! ## The chain twin -/

/-- The chain carries the closing row of the inscribed step over its own reading base, with
an accepted name of the first root. -/
theorem twin_named (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) :
    ∃ c, nameChild T (0,c) = some (stem ++ closeAt (seqB T V n j)
        (inscribe (atBlock V) W T (slot (seqB T V n j)))) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (sectionAfter F a b ω) := by
  have hB := seqB_block g hV n j
  have eB := rB_eps g a n j
  have lB := seqB_len T V n j
  have lo := ha.le.trans (rB_ge g a n j)
  have hS : Block (img T (seqB T V n j) V W) (nextOf (level a F b) a) :=
    free_base g hV hW hB eB lB lo hi
  have hBc := (hV.position.atOne g).step hB eB lB
  obtain ⟨up,mm,_⟩ := coeff_M g hB eB lB hV
  have two : [nodeRow 3 4,(([3,4,5,6] : Row),1)] <+: seqB T V n j := ⟨_,rfl⟩
  have c5 := InPlace.layered (pivot:=slot (seqB T V n j) - 3) hS
    (InPlace.pre two (.refl _)) hB
  have c4 := index_inplace g hB lB hV hS
  have c3 : InPlace (layer (slot (seqB T V n j++T (slot (seqB T V n j)))-3)
      (seqB T V n j++Product.attach (atBlock V) T (slot (seqB T V n j))) (seqB T V n j))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W)
        [nodeRow 3 4,(([3,4,5,6] : Row),1)]) := by
    refine (InPlace.layered hBc dW hB).trans ?_
    rw [← inscribe_layer]
    exact c4.trans c5
  have c2 : InPlace (seqB T V n (j+1))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W)
        [nodeRow 3 4,(([3,4,5,6] : Row),1)]) := by
    rw [seqB_succ g hV,reader_eq]
    refine .upper up ?_ c3
    rw [as_layer,← List.append_assoc]
    exact mm
  have d := (seqB_inplace g hV n dV j).trans c2
  have lL : 0 < (inscribe (atBlock V) W T (slot (seqB T V n j))).length :=
    ((hV.position.toFrames.write _).attach g.toSegment).pos (slot_gt lB)
  have hp : slot (seqB T V n j) - 3 ≤ (img T (seqB T V n j) V W).length := by
    rw [slot_eq,img,List.length_append]
    omega
  have eq : layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) [nodeRow 3 4] =
      closeAt (seqB T V n j) (inscribe (atBlock V) W T (slot (seqB T V n j))) := by
    rw [layer_root (img T (seqB T V n j) V W) hp,
      show 3+(slot (seqB T V n j)-3) = slot (seqB T V n j) by have := slot_gt lB; omega]
    rfl
  rw [show [nodeRow 3 4,(([3,4,5,6] : Row),1)] = [nodeRow 3 4] ++ [(([3,4,5,6] : Row),1)]
    from rfl,layer_snoc,eq] at d
  obtain ⟨c,k⟩ := named_of_inplace g (n+1) d
  obtain ⟨acc,_,y,ry,ny,_⟩ := nameChild_sound g k
  rw [hasRankRaw_unique ry (free_close g hV hW hB eB lB lo hi).rank] at ny
  exact ⟨c,k,acc,ny⟩

/-! ## A concrete limit parent that is no endpoint of a chain walk -/

/-- The rows of the Mixed tape `move seed seed`. -/
def mRows (T : ℕ → Pat) : Pat := img T factorRows factorRows factorRows

/-- The Mixed tape `move seed seed`, followed by the closing row over its own inscribed
step. -/
def missed (T : ℕ → Pat) : Pat :=
  stem ++ closeAt (mRows T)
    (inscribe (atBlock factorRows) factorRows T (slot (mRows T)))

theorem mRows_tape (T : ℕ → Pat) : stem ++ mRows T = first.tape T := by
  have e := firstTape_eq T 0
  exact e

theorem missed_block (g : Jumps T F) :
    Block (closeAt (mRows T) (inscribe (atBlock factorRows) factorRows T (slot (mRows T))))
      (sectionAfter F coreBound coreBound ω) := by
  have v := g.normal
  have e := g.eps
  have j := linked_level factor_block factor_block g
  have hi : coreBound < nextOf (level coreBound F coreBound) coreBound :=
    (next_spec j.normal coreBound).1.1
  have hM : Block (mRows T) (nextOf (level coreBound F coreBound) coreBound) :=
    free_base g factor_block factor_block factor_block core_power (by decide) le_rfl hi
  rw [← offset_next j.normal coreBound] at hM
  have lM : 0 < (mRows T).length := by
    rw [mRows,img,List.length_append]
    exact Nat.lt_of_lt_of_le (show 0 < factorRows.length by decide) (Nat.le_add_right _ _)
  exact range_close g factor_block factor_block hM lM

/-- It is not reached by any walk from any chain root. -/
theorem missed_absent (g : Jumps T F) {n : ℕ} {xs : List ℕ} {N : Pat}
    (w : walk rawStep (family T n) xs = some N) : N ≠ missed T := by
  rintro rfl
  have ne : first.rows T ≠ factorRows := by
    intro h
    have e := mRows_tape T
    rw [Mixed.tape,h] at e
    have l := congrArg List.length (List.append_cancel_left e)
    rw [mRows,img,List.length_append] at l
    have p : 0 < (inscribe (atBlock factorRows) factorRows T (slot factorRows)).length :=
      ((factor_block.position.toFrames.write _).attach g.toSegment).pos (by decide)
    omega
  refine absent g first first_legal ne w ?_
  rw [← mRows_tape,missed,closeAt]
  exact (List.prefix_append_right_inj stem).mpr
    ((List.prefix_append _ _).trans (List.prefix_append _ _))

/-- **The rank of the missed parent has an accepted name**: the name of its chain twin, the
same closing row over the first chain root minus its last row. -/
theorem missed_named (g : Jumps T F) :
    ∃ c x, HasRankRaw (missed T) x ∧ accepts T (0,c) = true ∧ denotes T (0,c) x := by
  have d0 : InPlace (pb T 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
    rw [pb_zero]
    exact seed_inplace g.toSegment
  have d1 : InPlace (seqB T factorRows 0 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
    rw [seqB_zero]
    exact d0
  have hi : rB F coreBound 0 0 < nextOf (level coreBound F coreBound) coreBound := by
    change zr F (0+1) < _
    rw [zr_succ]
    exact window_lo g.normal g.eps le_rfl strong
  obtain ⟨c,_,acc,nm⟩ := twin_named g factor_block d0 factor_block d1 (zr_lt g 0) hi
  exact ⟨c,_,(missed_block g).rank,acc,nm⟩

/-! ## The expansion law on the class -/

/-- The children of the closing row: `k` copies of the inscribed step over a free base in the
window have rank `pre z (sectionAfter F a b) k`, the `k`-th term of the same sequence for
every base of rank z. -/
theorem free_seq (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (lo : a ≤ z) (hi : z < nextOf (level a F b) a)
    (k : ℕ) :
    Block (Product.sequence U (inscribe (atBlock V) W T (slot U)) k)
      (pre z (sectionAfter F a b) k) := by
  have adv := free_advances g hV hW e lo hi
  have hU0 : Block U (pre z (sectionAfter F a b) 0) := by
    rw [pre_zero]
    exact hU
  have s := adv.toSegment.repeat_rank adv.step hU0 l k
  rwa [zero_add,one_mul] at s

/-- **A limit rule on the class.** For chain data `V`, `W` over the reading base
`seqB T V n j`, one accepted name of the first root denotes the rank of the closing row of
the inscribed step over every base block in the window. -/
theorem close_law (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) :
    ∃ c, accepts T (0,c) = true ∧ ∀ (U : Pat) (z : O), Block U z → (ω:O)^z = z →
      0 < U.length → a ≤ z → z < nextOf (level a F b) a →
      ∃ x, HasRankRaw (stem ++ closeAt U (inscribe (atBlock V) W T (slot U))) x ∧
        denotes T (0,c) x := by
  obtain ⟨c,_,acc,nm⟩ := twin_named g hV dV hW dW ha hi
  exact ⟨c,acc,fun U z hU e l lo hz => ⟨_,(free_close g hV hW hU e l lo hz).rank,nm⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.advances_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.free_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.twin_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_absent
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.free_seq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.close_law
