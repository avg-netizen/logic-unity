import LogicUnity.CrossRepo.RoadCrossRootCalcCore

/-!
# CROSS-ROOT: index blocks over a free base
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

/-! ## A normal function with one point prepended -/

/-- `z`, followed by the values of `H`. -/
noncomputable def pre (z : O) (H : O → O) (ξ : O) : O := if ξ = 0 then z else H (ξ - 1)

theorem pre_zero (z : O) (H : O → O) : pre z H 0 = z := if_pos rfl

theorem one_add_ne (η : O) : (1:O) + η ≠ 0 := by
  intro h
  have x : (1:O) ≤ 1 + η := le_self_add
  rw [h] at x
  exact absurd x (not_le.mpr zero_lt_one)

theorem pre_add (z : O) (H : O → O) (η : O) : pre z H (1 + η) = H η := by
  unfold pre
  rw [if_neg (one_add_ne η),Ordinal.add_sub_cancel]

theorem one_add_form {ξ : O} (h : ξ ≠ 0) : ∃ η, ξ = 1 + η :=
  ⟨ξ - 1,(Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h))).symm⟩

theorem pre_normal {H : O → O} (hH : IsNormal H) (lt : z < H 0) : IsNormal (pre z H) := by
  refine Order.isNormal_iff.mpr ⟨?_,?_⟩
  · intro x y hxy
    obtain ⟨η₂,rfl⟩ := one_add_form (pos_iff_ne_zero.mp (zero_le.trans_lt hxy))
    rcases eq_or_ne x 0 with rfl|hx
    · rw [pre_zero,pre_add]
      exact lt.trans_le (hH.monotone zero_le)
    · obtain ⟨η₁,rfl⟩ := one_add_form hx
      rw [pre_add,pre_add]
      exact hH.strictMono ((add_lt_add_iff_left 1).mp hxy)
  · intro o lim y h
    have e1 : 1 + o = o := Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit lim)
    rw [← e1,pre_add]
    refine (Order.isNormal_iff.mp hH).2 o lim y fun c hc => ?_
    have x := h (1 + c) (by rw [← e1]; exact (add_lt_add_iff_left 1).mpr hc)
    rwa [pre_add] at x

/-! ## (M1) The rank of an index block over a free base -/

/-- Over a free base of rank z in the window, the inscribed step advances along z followed
by the points of `level a F b` above a. -/
theorem free_advances (g : Jumps T F) (hV : Block V a) (hW : Block W b) (e : (ω:O)^z = z)
    (lo : a ≤ z) (hi : z < nextOf (level a F b) a) :
    Advances (inscribe (atBlock V) W T) (pre z (sectionAfter F a b)) := by
  have j := linked_level hV hW g
  have hH := section_normal g.normal g.eps a b
  have h0 : sectionAfter F a b 0 = nextOf (level a F b) a := by
    change level a F b (offset (level a F b) a + 0) = _
    rw [add_zero]
    exact offset_next j.normal a
  have pz := next_spec j.normal z
  have pa := next_spec j.normal a
  have eq : nextOf (level a F b) z = nextOf (level a F b) a :=
    le_antisymm (pz.2 ⟨hi,pa.1.2⟩) (pa.2 ⟨lo.trans_lt pz.1.1,pz.1.2⟩)
  refine ⟨j.toSegment,pre_normal hH (h0 ▸ hi),?_⟩
  intro U' a' hb l'
  rcases eq_or_ne a' 0 with rfl|hne
  · rw [pre_zero] at hb
    have s := j.step hb e l'
    rw [zero_add,show (1:O) = 1 + 0 from (add_zero 1).symm,pre_add,h0,← eq]
    exact s
  · obtain ⟨η,rfl⟩ := one_add_form hne
    rw [pre_add] at hb
    have s := j.advances.step hb l'
    rw [add_assoc,pre_add]
    change Block _ (level a F b (offset (level a F b) a + (η + 1)))
    rw [← add_assoc]
    exact s

/-- **(M1).** An index block `X` of rank 1 + x' over the image on a free base has rank
`sectionAfter F a b x'`, the x'-th point of `level a F b` after the rank of the image. -/
theorem index_free (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (lo : a ≤ z) (hi : z < nextOf (level a F b) a)
    {x' : O} (hX : Block X (1 + x')) :
    Block (layer (slot U - 3) (img T U V W) X) (sectionAfter F a b x') := by
  have adv := free_advances g hV hW e lo hi
  have hU0 : Block U (pre z (sectionAfter F a b) 0) := by
    rw [pre_zero]
    exact hU
  have s := adv.index hX hU0 l
  rw [zero_add,pre_add,place_at] at s
  exact s

/-! ## The index tape is in the cone -/

/-- From the image with the initial node over its coefficient: the index tape whose index
block is the base. -/
theorem index_inplace (g : Jumps T F) (hU : Block U z) (l : 0 < U.length) (hV : Block V a)
    {s : O} (hS : Block (img T U V W) s) :
    InPlace (img T U V (W ++ [nodeRow 3 (slot W)])) (layer (slot U - 3) (img T U V W) U) := by
  have g4 := slot_gt l
  have fr := hV.position.toFrames
  have segL : Segment (inscribe (atBlock V) W T) := (fr.write _).attach g.toSegment
  have lL : 0 < (inscribe (atBlock V) W T (slot U)).length := segL.pos g4
  have d9 := inplace_back hU hS l lL (.refl _)
  have d8 : InPlace (U ++ inscribe (atBlock V) W (inscribe (atBlock V) W T) (slot U))
      (layer (slot U - 3) (img T U V W) U) := .pre (back_prefix _ _ _ _) d9
  have hb : Block (U ++ T (slot U) ++ Product.placed (atBlock V (slot U)) W
      (slot (U ++ T (slot U)))) s := by
    rw [← inscribe_open]
    exact hS
  have lp : 0 < (Product.placed (atBlock V (slot U)) W (slot (U ++ T (slot U)))).length := by
    rw [Product.placed,List.length_append]
    exact Nat.add_pos_left (fr.pos _ _) _
  have lT : 0 < (U ++ T (slot U)).length := by
    rw [List.length_append]
    omega
  rw [img,inscribe_open,placed_first _ _ _ (fr.pos _ _)]
  refine inplace_close hb lp lT 0 ?_
  rw [inscribe_iter fr g.toSegment l W (2^(0+1))]
  exact d8

/-- **One index block.** Position block `V`, coefficient block `W`, over the reading base
`B = seqB T V n j` in the window, and an index block `X` of rank 1 + x' in place below `B`:
the index tape is the child of an accepted name of the first root, denoting
`sectionAfter F a b x'`. -/
theorem letter_named (g : Jumps T F) {n j : ℕ} {x' : O} {r : Row × ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (hX : Block X (1 + x'))
    (dX : InPlace (seqB T V n j) (X ++ [r])) :
    ∃ c, nameChild T (0,c) = some (stem ++ layer (slot (seqB T V n j) - 3)
        (img T (seqB T V n j) V W) X) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (sectionAfter F a b x') := by
  have hB := seqB_block g hV n j
  have eB := rB_eps g a n j
  have lB := seqB_len T V n j
  have lo := ha.le.trans (rB_ge g a n j)
  have hS : Block (img T (seqB T V n j) V W) (nextOf (level a F b) a) :=
    free_base g hV hW hB eB lB lo hi
  have hBc := (hV.position.atOne g).step hB eB lB
  obtain ⟨up,mm,_⟩ := coeff_M g hB eB lB hV
  have c5 := InPlace.layered (pivot:=slot (seqB T V n j) - 3) hS dX hB
  have c4 := index_inplace g hB lB hV hS
  have c3 : InPlace (layer (slot (seqB T V n j++T (slot (seqB T V n j)))-3)
      (seqB T V n j++Product.attach (atBlock V) T (slot (seqB T V n j))) (seqB T V n j))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) (X ++ [r])) := by
    refine (InPlace.layered hBc dW hB).trans ?_
    rw [← inscribe_layer]
    exact c4.trans c5
  have c2 : InPlace (seqB T V n (j+1))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) (X ++ [r])) := by
    rw [seqB_succ g hV,reader_eq]
    refine .upper up ?_ c3
    rw [as_layer,← List.append_assoc]
    exact mm
  have d := (seqB_inplace g hV n dV j).trans c2
  rw [layer_snoc] at d
  obtain ⟨c,k⟩ := named_of_inplace g (n+1) d
  obtain ⟨acc,_,y,ry,ny,_⟩ := nameChild_sound g k
  rw [hasRankRaw_unique ry (index_free g hV hW hB eB lB lo hi hX).rank] at ny
  exact ⟨c,k,acc,ny⟩

/-- The smallest case: seed position, seed coefficient, seed index block, over the first
chain root minus its last row. The name denotes the C-th point of `level C F C` after the
rank of `move seed seed`. -/
theorem seed_letter_named (g : Jumps T F) :
    ∃ c, nameChild T (0,c) = some (stem ++ layer (slot (seqB T factorRows 0 0) - 3)
        (img T (seqB T factorRows 0 0) factorRows factorRows) factorRows) ∧
      accepts T (0,c) = true ∧
      denotes T (0,c) (sectionAfter F coreBound coreBound coreBound) := by
  have d0 : InPlace (pb T 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
    rw [pb_zero]
    exact seed_inplace g.toSegment
  have d1 : InPlace (seqB T factorRows 0 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
    rw [seqB_zero]
    exact d0
  have hX : Block factorRows (1 + coreBound) := by
    rw [Ordinal.one_add_of_omega0_le (epsilon_ge core_power)]
    exact factor_block
  have hi : rB F coreBound 0 0 < nextOf (level coreBound F coreBound) coreBound := by
    change zr F (0+1) < _
    rw [zr_succ]
    exact window_lo g.normal g.eps le_rfl strong
  exact letter_named g factor_block d0 factor_block d1 (zr_lt g 0) hi hX d1

/-! ## The word tape over the free base -/

theorem pre_absorb (z : O) (H : O → O) {x : O} (h : 1 + x = x) : pre z H x = H x := by
  have e := pre_add z H x
  rwa [h] at e

/-- **Rank of the index-word tape built on the free base itself** (not on the image): the
amount is counted from the base, so the rank is one point earlier than for the Mixed-shaped
tape, and equal to it when the amount absorbs 1. -/
theorem indexed_base (g : Jumps T F) {d : ℕ} {D : ℕ → Pat} {r : ℕ → O} {w : Word}
    (hV : Block V a) (hW : Block W b) (hU : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length)
    (lo : a ≤ z) (hi : z < nextOf (level a F b) a) (q : ∀ p < d, Block (D p) (r p))
    (v : Allowed (lower d w)) :
    Block (indexed U (inscribe (atBlock V) W T) D d w)
      (pre z (sectionAfter F a b) (amount r d w)) := by
  have adv := free_advances g hV hW e lo hi
  have hU0 : Block U (pre z (sectionAfter F a b) 0) := by
    rw [pre_zero]
    exact hU
  have s := advances hU0 l adv q v
  rwa [zero_add] at s

theorem indexed_base_rank (g : Jumps T F) {d : ℕ} {D : ℕ → Pat} {r : ℕ → O} {w : Word}
    (hV : Block V a) (hW : Block W b) (hU : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length)
    (lo : a ≤ z) (hi : z < nextOf (level a F b) a) (q : ∀ p < d, Block (D p) (r p))
    (v : Allowed (lower d w)) (h : 1 + amount r d w = amount r d w) :
    Block (indexed U (inscribe (atBlock V) W T) D d w)
      (sectionAfter F a b (amount r d w)) := by
  have s := indexed_base g hV hW hU e l lo hi q v
  rwa [pre_absorb _ _ h] at s

/-! ## The first source with a child -/

/-- `move seed seed` with one child `seed` and the index word `[0]`. -/
def letterSrc : Mixed := .move .seed .seed 1 (fun _ => .seed) [0]

theorem letterSrc_legal : letterSrc.legal := (Mixed.ok_iff _).mp (by decide)

theorem letterSrc_rank (g : Jumps T F) :
    letterSrc.rank F = sectionAfter F coreBound coreBound coreBound := by
  have ex := Mixed.exact g .seed trivial
  rw [letterSrc,Mixed.move_eq (p:=.seed) ex (fun _ => ex) [0],seed_rank g]
  congr 1
  have h := amount_atom (d:=1) (p:=0)
    (Four.val F ∘ Diagram.fill (Four.atom 0) (fun _ : Fin 1 => Mixed.seed.shape)) []
    (by decide)
  rw [List.nil_append] at h
  rw [h]
  change (0:O) + Four.val F (Diagram.fill (Four.atom 0) (fun _ : Fin 1 => Mixed.seed.shape) 0) = _
  rw [zero_add,Diagram.fill,dif_pos (by decide)]

/-- **The first source with a child and a nonempty index word has an accepted name.** -/
theorem letterSrc_named (g : Jumps T F) :
    ∃ c, nameChild T (0,c) = some (stem ++ layer (slot (seqB T factorRows 0 0) - 3)
        (img T (seqB T factorRows 0 0) factorRows factorRows) factorRows) ∧
      accepts T (0,c) = true ∧ denotes T (0,c) (letterSrc.rank F) := by
  rw [letterSrc_rank g]
  exact seed_letter_named g

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pre_normal
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.free_advances
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_inplace
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.letter_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seed_letter_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexed_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexed_base_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.letterSrc_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.letterSrc_named
