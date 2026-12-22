import LogicUnity.CrossRepo.RoadCrossRootInc

/-!
# CROSS-ROOT: the increment operation for the base function over the chain's bases

The self-position step `movePosition T` begins with the upgraded base step `upgrade T`
(the step, a feedback row, a closing row). So over every self-position base `pb T n` the
base step has its feedback row in place below `pb T (n+1)`, and Codex's index constructions
(`Fits.emit`, `spend_total`, A-R2404 and A-R2407) apply to the base function itself.

* `upgrade_move`, `fed_inplace`, `fed_rank`: the feedback row carries every in-place letter.
* `step_letter`, `step_increment_named`: for every `δ` below the rank `z` of `pb T n`, the
  value `F (z + δ)` has an accepted name of root 0 (at the epsilon base: `ε_ (z + δ)`).
* `step_block`, `eps_block_named`: the operation on tapes, for any block in place in the base.
* `step_omega`, `omega_omega`, `eps_words_named`, `inner_named`: literal twins; the limit
  lane's rank laws for words in the epsilon step and for the smallest interior pointer, over
  a self-position base, get names.
* `chain_upgrade`, `step_spend`, `spare_upgrade`, `section_spend`: Codex's executable loop
  for amounts up to the next fixed point of `F`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (base_fix_of_sec)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U V W B X E : Pat} {a b z : O}

/-! ## The base step with a feedback row -/

/-- The self-position step begins with the upgraded base step. -/
theorem upgrade_move (T : ℕ → Pat) (j : ℕ) : upgrade T j <+: movePosition T j := by
  rw [upgrade_eq]
  unfold movePosition Product.attach atBlock extendBy pairAt
  simp only [List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ⟨_,rfl⟩

theorem feed_upgrade (T : ℕ → Pat) (j : ℕ) : feed T j <+: upgrade T j := by
  rw [upgrade_eq,feed]
  exact (List.prefix_append_right_inj _).mpr ⟨_,rfl⟩

/-- **The feedback row carries every in-place letter.** Over an epsilon base `B`, the base
step followed by its feedback row descends in place to the index step with any letter that
is in place in `B`. -/
theorem fed_inplace (g : Jumps T F) (hB : Block B z) (eB : (ω:O)^z = z) (lB : 0 < B.length)
    (dX : InPlace B X) : InPlace (B ++ feed T (slot B)) (B ++ Product.placed T X (slot B)) := by
  have hS := g.step hB eB lB
  have d := inplace_back hB hS lB (g.toSegment.pos (slot_gt lB))
    (InPlace.layered (pivot:=slot B - 3) hS dX hB)
  rw [place_at,feed,← List.append_assoc,← slot_add]
  exact d

/-- The rank of the index step over any epsilon base. -/
theorem fed_rank (g : Jumps T F) (hB : Block B z) (eB : (ω:O)^z = z) (lB : 0 < B.length)
    {x' : O} (hX : Block X (1 + x')) :
    Block (B ++ Product.placed T X (slot B)) (F (offset F z + x')) := by
  have adv := tail_advances g eB (offset_next g.normal z).symm
  have hB0 : Block B (pre z (fun ξ => F (offset F z + ξ)) 0) := by
    rw [pre_zero]
    exact hB
  have s := adv.index hX hB0 lB
  rwa [zero_add,pre_add] at s

/-! ## The operation for the base function over the chain's self-position bases -/

theorem zr_fixed (g : Jumps T F) (n : ℕ) : F (zr F (n+1)) = zr F (n+1) := by
  have p0 : 0 < F 0 := by
    rw [← g.eps 0]
    exact opow_pos _ omega0_pos
  rw [zr_succ]
  exact base_fix_of_sec _ g.normal p0 zero_lt_one
    (next_spec (level_normal g.normal g.eps _ 1) _).1.2

theorem pb_fixed (g : Jumps T F) (n : ℕ) : Block (pb T n) (F (zr F (n+1))) := by
  rw [zr_fixed g]
  exact pb_block g n

/-- Every letter in place in a self-position base, placed on the base step over that base, is
in place below the next self-position base. -/
theorem step_letter (g : Jumps T F) (n : ℕ) (dX : InPlace (pb T n) X) :
    InPlace (pb T (n+1)) (pb T n ++ Product.placed T X (slot (pb T n))) := by
  rw [pb_succ g]
  exact .pre ((List.prefix_append_right_inj _).mpr
      ((feed_upgrade T _).trans (upgrade_move T _)))
    (fed_inplace g (pb_block g n) (zr_eps g (n+1)) (pb_len T n) dX)

/-- **The increment operation for the base function, in existence form.** For every
self-position base of the chain and every increment `δ` below its rank `z`, the value
`F (z + δ)` is the rank of the digit tape over that base, which is in place below the next
self-position base, and it has an accepted name of root 0. At the epsilon base this is
`ε_ (z + δ)`. -/
theorem step_increment_named (g : Jumps T F) (n : ℕ) {δ : O} (lt : δ < zr F (n+1)) :
    ∃ ds c, Fits (pb T n) ds δ ∧ Block (emitDigits T (pb T n) ds) (F (zr F (n+1) + δ)) ∧
      InPlace (pb T (n+1)) (ready (emitDigits T (pb T n) ds)) ∧
      nameChild T (0,c) = some (stem ++ emitDigits T (pb T n) ds) ∧
      accepts T (0,c) = true ∧ denotes T (0,c) (F (zr F (n+1) + δ)) := by
  obtain ⟨ds,f⟩ := digits_exist (pb_block g n) lt
  obtain ⟨hb,d⟩ := f.emit g.advances (pb_fixed g n) (pb_len T n) (pb_block g n)
  have d' := (step_letter g n (.refl _)).trans d
  obtain ⟨c,k⟩ := named_ready g hb d'
  exact ⟨ds,c,f,hb,d',k⟩

/-- **The operation on tapes.** For any block `X` of rank `δ` in place in a self-position
base, the index step by `X` over that base is in place below the next self-position base and
has rank `F (z + δ)`. -/
theorem step_block (g : Jumps T F) (n : ℕ) {δ : O} (dX : InPlace (pb T n) X) (hX : Block X δ) :
    InPlace (pb T (n+1)) (pb T n ++ Product.placed T X (slot (pb T n))) ∧
      Block (pb T n ++ Product.placed T X (slot (pb T n))) (F (zr F (n+1) + δ)) :=
  ⟨step_letter g n dX,g.advances.index hX (pb_fixed g n) (pb_len T n)⟩

/-- At the epsilon base: `transFirst` halts on that tape and its answer denotes
`ε_ (z + δ)`. -/
theorem eps_block_named (n : ℕ) {δ : O} (dX : InPlace (pb epsStep n) X) (hX : Block X δ) :
    ∃ fuel i, transFirst fuel (stem ++ (pb epsStep n ++
        Product.placed epsStep X (slot (pb epsStep n)))) = some i ∧
      denotes epsStep i (ε_ (zr (fun a => ε_ a) (n+1) + δ)) := by
  have g := epsilon_jump
  obtain ⟨d,hb⟩ := step_block g n dX hX
  obtain ⟨fuel,i,hi⟩ := transFirst_domain.mpr
    (.old (Covered.path (reached_of_inplace g (n+1) d)))
  obtain ⟨_,_,x,rx,fx,_⟩ := transFirst_sound hi
  obtain rfl := hasRankRaw_unique rx hb.rank
  exact ⟨fuel,i,hi,fx.1⟩

/-- The literal twin for `δ = ω^(h+1)`: in place, with its rank. -/
theorem step_omega (g : Jumps T F) (n h : ℕ) :
    InPlace (pb T (n+1)) (pb T n ++ Product.placed T (omegaLetter h) (slot (pb T n))) ∧
      Block (pb T n ++ Product.placed T (omegaLetter h) (slot (pb T n)))
        (F (zr F (n+1) + (ω:O)^(h+1))) :=
  ⟨step_letter g n (.pre (List.prefix_append _ _) (omega_factor h)),
    g.advances.index (omegaLetter_block h) (pb_fixed g n) (pb_len T n)⟩

/-- The letter of rank `ω^ω` is in place in the seed block. -/
theorem omega_omega : InPlace factorRows [nodeRow 3 4,nodeRow 4 5] ∧
    Block [nodeRow 3 4,nodeRow 4 5] ((ω:O)^(ω:O)) := by
  constructor
  · have u : InPlace (ready atomRows) [nodeRow 3 4,nodeRow 4 5] :=
      inplace_stub atom_block (by decide) (.refl _)
    exact .pre ⟨[BOGainLimit.rooted 6,([5,6,7,8],1),nodeRow 6 8],rfl⟩ u
  · have x := (omegaLetter_block 0).omega (by simp [one_lt_omega0]) (by decide)
    rw [zero_add,pow_one] at x
    exact x

/-- **Words in the base step over a self-position base are named.** The closing row over any
word in the epsilon step and its closings, over `pb epsStep n`, has the rank of the index step
with the letter `omegaLetter (ht e)` over the same base; that tape is a chain endpoint, so
`transFirst` names it. The rank is `ε_ (z + ω^(ht e + 1))`, `z` the rank of the base. -/
theorem eps_words_named (n : ℕ) (e : SegE Unit) :
    ∃ fuel i, transFirst fuel (stem ++ (pb epsStep n ++
        Product.placed epsStep (omegaLetter e.ht) (slot (pb epsStep n)))) = some i ∧
      HasRankRaw (stem ++ closeAt (pb epsStep n) (e.den (fun _ => epsStep) (slot (pb epsStep n))))
        (ε_ (zr (fun a => ε_ a) (n+1) + (ω:O)^(e.ht+1))) ∧
      denotes epsStep i (ε_ (zr (fun a => ε_ a) (n+1) + (ω:O)^(e.ht+1))) := by
  have g := epsilon_jump
  obtain ⟨d,hb⟩ := step_omega g n e.ht
  obtain ⟨c1,c2⟩ := expr_twin g e (pb_block g n) (zr_eps g (n+1)) (pb_len epsStep n)
  obtain ⟨fuel,i,hi⟩ := transFirst_domain.mpr
    (.old (Covered.path (reached_of_inplace g (n+1) d)))
  obtain ⟨_,_,x,rx,fx,_⟩ := transFirst_sound hi
  obtain rfl := hasRankRaw_unique rx hb.rank
  have e12 := hasRankRaw_unique c2.rank hb.rank
  refine ⟨fuel,i,hi,?_,fx.1⟩
  have r := c1.rank
  rw [e12] at r
  exact r

/-- **The smallest interior pointer over a self-position base is named.** The limit lane's
`inner_close` tape over `pb epsStep n` has the rank of the index step with the letter of rank
`ω^ω` over the same base, a chain endpoint. -/
theorem inner_named (n : ℕ) :
    ∃ fuel i, transFirst fuel (stem ++ (pb epsStep n ++
        Product.placed epsStep [nodeRow 3 4,nodeRow 4 5] (slot (pb epsStep n)))) = some i ∧
      HasRankRaw (stem ++ closeAt (pb epsStep n ++ [BOGainMultiplication.stub (slot (pb epsStep n))])
        [nodeRow (slot (pb epsStep n)) (slot (pb epsStep n) + 1)])
        (ε_ (zr (fun a => ε_ a) (n+1) + (ω:O)^(ω:O))) ∧
      denotes epsStep i (ε_ (zr (fun a => ε_ a) (n+1) + (ω:O)^(ω:O))) := by
  have g := epsilon_jump
  have d := step_letter g n (.pre (List.prefix_append _ _) omega_omega.1)
  have hb := g.advances.index omega_omega.2 (pb_fixed g n) (pb_len epsStep n)
  have r := inner_close (pb_fixed g n) (pb_len epsStep n)
  obtain ⟨fuel,i,hi⟩ := transFirst_domain.mpr
    (.old (Covered.path (reached_of_inplace g (n+1) d)))
  obtain ⟨_,_,x,rx,fx,_⟩ := transFirst_sound hi
  obtain rfl := hasRankRaw_unique rx hb.rank
  exact ⟨fuel,i,hi,r.rank,fx.1⟩

/-! ## Codex's executable loop over the chain's self-position bases -/

/-- The upgraded base step is in place over every self-position base. -/
theorem chain_upgrade (g : Jumps T F) (n : ℕ) :
    Spare (pb T (n+1)) (upgrade T) (pb T n) (F (zr F (n+1))) := by
  refine ⟨⟨pb_fixed g n,List.prefix_append _ _,g.eps _⟩,?_⟩
  rw [pb_succ g]
  exact .pre ((List.prefix_append_right_inj _).mpr (upgrade_move T _)) (.refl _)

/-- **The increment operation for the base function, as a program.** For an amount given as a
list of blocks with their initial rows in place below `pb T (n+1)`, of value `x` below every
fixed point of `F` above the rank `z` of `pb T n`: Codex's loop `spend` halts on a block of
rank `F (z + x)` in the same cone, and that rank has an accepted name of root 0. -/
theorem step_spend (g : Jumps T F) (n : ℕ) {xs : List Pat} {x : O}
    (d : Amount (pb T (n+1)) xs x) (l : ∀ t, zr F (n+1) < t → F t = t → x < t) :
    ∃ Y c, (spend T (pb T n) xs).Hits Y ∧ Block Y (F (zr F (n+1) + x)) ∧
      nameChild T (0,c) = some (stem ++ Y) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (F (zr F (n+1) + x)) := by
  obtain ⟨Y,hit,sp⟩ := spend_total (pb_block g (n+1)) g.advances g.eps (chain_upgrade g n) d
    (fun t h => l t (by rwa [zr_fixed g] at h))
  obtain ⟨c,k⟩ := named_ready g sp.block
    (sp.free.trans (.pre (ready_prefix g.toSegment sp.len) (.refl _)))
  exact ⟨Y,c,hit,sp.block,k⟩

/-- Every block that carries a spare inscribed step carries the upgraded base step. -/
theorem spare_upgrade (p : Spare E (writeAtPair T V W) U z) : Spare E (upgrade T) U z :=
  p.shorten (feedback_cap_prefix T V W _)

/-- So Codex's loop for the base function runs over every output of `run_move`. -/
theorem section_spend {r₀ α x : O} {xs : List Pat} (h : Block E r₀) (g : Jumps T F)
    (p : Spare E (writeAtPair T V W) U (F α)) (d : Amount E xs x)
    (l : ∀ t, F α < t → F t = t → x < t) :
    ∃ Y, (spend T U xs).Hits Y ∧ Spare E T Y (F (α + x)) :=
  spend_total h g.advances g.eps (spare_upgrade p) d l

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fed_inplace
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fed_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_increment_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.eps_words_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.chain_upgrade
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_spend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.spare_upgrade
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.section_spend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.eps_block_named
