import LogicUnity.CrossRepo.RoadCrossRootLimitClose

/-!
# CROSS-ROOT: further limit shapes

* `acts_close`: the closing row over a step that adds `β` to the index of a normal function
  adds `β * ω`.
* `index_close`, `index_close_named`: the closing row over an index step, over a base in the
  window; it has the rank of the index letter of rank `β * ω`, and one chain twin names it.
* `reader_rank`, `reader_twin`: the closing row over a reading segment at position π has the
  rank of the first point of position π+1 above the base, which is also the rank of the step
  at the position raised by the unit block.
* `self_twin`: every closing row of the self-position step has the rank of the first chain
  root, which is itself such a closing row.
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

variable {T : ℕ → Pat} {F : O → O} {P U V W X Y : Pat} {a b z : O}

/-- **The closing row over a step that adds β**: it adds β·ω. -/
theorem acts_close {T' : ℕ → Pat} {F' : O → O} {α β : O} (sg : Segment T') (nF : IsNormal F')
    (act : Acts T' F' β) (hβ : 0 < β) (h : Block U (F' α)) (l : 0 < U.length) :
    Block (closeAt U (T' (slot U))) (F' (α + β * ω)) := by
  have h1 := act h l
  have lp : 0 < (T' (slot U)).length := sg.pos (slot_gt l)
  have k := fun m : ℕ => sg.repeat_rank act h l (2^(m+1))
  have c := Block.close h1 lp k
  have e : (⨆ m : ℕ, F' (α + β * ((2^(m+1) : ℕ) : O))) = F' (α + β * ω) := by
    obtain ⟨_,w⟩ := dyadic_cofinal (b:=β) hβ
    have n2 : IsNormal (fun x => F' (α + x)) := nF.comp (isNormal_add_right α)
    have s := n2.map_iSup (g:=fun m : ℕ => β * ((2^(m+1) : ℕ) : O)) bddAbove_of_small
    rw [← w] at s
    exact s.symm
  rwa [e] at c

theorem absorb_mul {β : O} (hβ : 0 < β) : 1 + β * ω = β * ω :=
  Ordinal.one_add_of_omega0_le (Ordinal.le_mul_right ω hβ)

/-- **The closing row over an index step**, over a base in the window. -/
theorem index_close (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (lo : a ≤ z) (hi : z < nextOf (level a F b) a)
    {β : O} (hX : Block X β) (hβ : 0 < β) :
    Block (closeAt U (Product.placed (inscribe (atBlock V) W T) X (slot U)))
      (sectionAfter F a b (β * ω)) := by
  have adv := free_advances g hV hW e lo hi
  have hU0 : Block U (pre z (sectionAfter F a b) 0) := by
    rw [pre_zero]
    exact hU
  have c := acts_close (adv.toSegment.placed X) adv.normal (adv.index hX) hβ hU0 l
  rwa [zero_add,pre_absorb _ _ (absorb_mul hβ)] at c

/-- **One chain twin for the closing rows over an index step.** If a block `Y` of rank
`β * ω` is in place in the chain base, the index letter `Y` on the chain twin names the rank
of the closing row over the index step `X`, over every base in the window. -/
theorem index_close_named (g : Jumps T F) {n j : ℕ} {β : O} {r : Row × ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (hX : Block X β) (hβ : 0 < β)
    (hY : Block Y (β * ω)) (dY : InPlace (seqB T V n j) (Y ++ [r])) :
    ∃ c, accepts T (0,c) = true ∧ ∀ (U : Pat) (z : O), Block U z → (ω:O)^z = z →
      0 < U.length → a ≤ z → z < nextOf (level a F b) a →
      ∃ x, HasRankRaw (stem ++ closeAt U
        (Product.placed (inscribe (atBlock V) W T) X (slot U))) x ∧ denotes T (0,c) x := by
  have hY' : Block Y (1 + β * ω) := by rwa [absorb_mul hβ]
  obtain ⟨c,_,ac,dn⟩ := letter_named g hV dV hW dW ha hi hY' dY
  exact ⟨c,ac,fun U z hU e l lo hi' =>
    ⟨_,(index_close g hV hW hU e l lo hi' hX hβ).rank,dn⟩⟩

/-! ## Reading segments -/

/-- **The closing row over a reading segment** at position π, over any epsilon base: the
first point of position π+1 above the base. -/
theorem reader_rank {A : ℕ → ℕ → Pat} {π : O} (t : Position A π) (g : Jumps T F)
    (hU : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt U (Product.withReader A T (slot U))) (nextOf (firstLevel F (π+1)) z) := by
  have sg := t.toFrames.reader g.toSegment
  have h1 := t.copies g hU e l 1
  rw [sg.repeat_step l 0,sequence_zero] at h1
  have c := Block.close h1 (sg.pos (slot_gt l)) fun m : ℕ => t.copies g hU e l (2^(m+1))
  rwa [sliding_sup g.normal g.eps π z] at c

/-- **A twin that is a single step**: the step at the position raised by the unit block has
the rank of the closing row over the reading segment. -/
theorem reader_twin {A : ℕ → ℕ → Pat} {π : O} (t : Position A π) (g : Jumps T F)
    (hU : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (U ++ Product.attach (extendBy [] A) T (slot U)) (nextOf (firstLevel F (π+1)) z) :=
  ((unit.increment t).atOne g).step hU e l

/-! ## The self-position step -/

theorem family_zero (T : ℕ → Pat) :
    family T 0 = stem ++ closeAt factorRows (movePosition T (slot factorRows)) := by
  rw [← cap_eq]
  rfl

theorem root_sup (g : Jumps T F) : ceilingAt (stage F 0) = ⨆ m : ℕ, zr F (2^(m+1)) := by
  have sg := g.toSegment.movePosition
  have h1 := pb_block g 0
  have e1 : pb T 0 = factorRows ++ movePosition T (slot factorRows) := by
    unfold pb
    rw [sg.repeat_step (by decide) 0,sequence_zero]
  rw [e1] at h1
  have c := Block.close h1 (sg.pos (slot_gt (show 0 < factorRows.length by decide)))
    (g:=fun m : ℕ => zr F (2^(m+1))) fun m => by
      have x := pb_block g (2^(m+1) - 1)
      have p : 0 < 2^(m+1) := Nat.pos_of_ne_zero (by positivity)
      rw [pb,show 2^(m+1) - 1 + 1 = 2^(m+1) by omega] at x
      exact x
  have r := (rootAt g 0).2
  rw [family_zero] at r
  exact hasRankRaw_unique r c.rank

/-- **Every closing row of the self-position step has the rank of the first chain root.** -/
theorem self_twin (g : Jumps T F) (n : ℕ) :
    HasRankRaw (stem ++ closeAt (pb T n) (movePosition T (slot (pb T n))))
      (ceilingAt (stage F 0)) := by
  have c := (self_close g n).rank
  have e : (⨆ m : ℕ, zr F (n + 2^(m+1) + 1)) = ceilingAt (stage F 0) := by
    rw [root_sup g]
    apply le_antisymm
    · refine Ordinal.iSup_le fun m => ?_
      have big : n + 2^(m+1) + 1 ≤ 2^(n+m+1+1) := by
        have x1 : n < 2^n := Nat.lt_two_pow_self
        have x2 : 2^n ≤ 2^(n+m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have x3 : 2^(m+1) ≤ 2^(n+m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have x4 : 2^(n+m+1+1) = 2 * 2^(n+m+1) := by rw [pow_succ]; ring
        omega
      exact (zr_mono g big).trans
        (Ordinal.le_iSup (fun m : ℕ => zr F (2^(m+1))) (n+m+1))
    · refine Ordinal.iSup_le fun m => ?_
      exact (zr_mono g (show 2^(m+1) ≤ n + 2^(m+1) + 1 by omega)).trans
        (Ordinal.le_iSup (fun m : ℕ => zr F (n + 2^(m+1) + 1)) m)
  rwa [e] at c

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.acts_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_close_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.root_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.self_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_twin
