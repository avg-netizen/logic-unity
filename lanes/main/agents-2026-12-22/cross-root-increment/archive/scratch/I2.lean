import LogicUnity.CrossRepo.RoadCrossRootLimitMember

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U V W B : Pat} {a b z : O}

/-! ## The letters `omegaLetter h` are in place in every chain base -/

theorem omegaLetter_len (h : ℕ) : (omegaLetter h).length = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [omegaLetter,List.length_append,ih]; rfl

theorem omegaLetter_copies (h : ℕ) : omegaLetter h = finitePowerBlocks (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [omegaLetter,finitePowerBlocks,RawTransientClosure.copies,← finitePowerBlocks,← ih,slot_eq,
      omegaLetter_len]
    simp [atomRows,mapRow,sh,nodeRow]
    omega

theorem omega_factor (h : ℕ) : InPlace factorRows (omegaLetter h) := by
  rw [omegaLetter_copies]
  exact finitePowerBlocks_place _

theorem factor_seqB (T : ℕ → Pat) (V : Pat) (n k : ℕ) : factorRows <+: seqB T V n k :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem omega_chain (T : ℕ → Pat) (V : Pat) (n k h : ℕ) :
    InPlace (seqB T V n k) (omegaLetter h) :=
  .pre (factor_seqB T V n k) (omega_factor h)
/-! ## The index of a base inside one class -/

/-- Bases between `zB` and a finite point above it have the same index up to a finite
amount, which every infinite increment absorbs. -/
theorem offset_shift {G : O → O} (nG : IsNormal G) (t : ℕ) {zB zU δ : O} (lo : zB ≤ zU)
    (hi : zU < G (offset G zB + t)) (hδ : ω ≤ δ) : offset G zU + δ = offset G zB + δ := by
  have e := class_eq nG t lo hi
  rw [← Ordinal.add_sub_cancel_of_le hδ,← add_assoc,← add_assoc,e]

/-- Two bases below the same point have the same index. -/
theorem offset_window {G : O → O} (nG : IsNormal G) {a zB : O} (lo : a ≤ zB)
    (hi : zB < nextOf G a) : offset G zB = offset G a := by
  have pz := next_spec nG zB
  have pa := next_spec nG a
  have eq : nextOf G zB = nextOf G a :=
    le_antisymm (pz.2 ⟨hi,pa.1.2⟩) (pa.2 ⟨lo.trans_lt pz.1.1,pz.1.2⟩)
  rw [← offset_next nG zB,← offset_next nG a] at eq
  exact nG.strictMono.injective eq

/-! ## The operation for `level a F b`: existence of the name, from the reading window -/

/-- **The increment operation, in existence form.** For chain data (position block `V` with its
initial row in place below `pb T n`, coefficient block `W` with its initial row in place in the
reading base `seqB T V n j`, that base in the window), every base rank `z` between the
position and a finite point, and every increment `δ` with `ω ≤ δ` below the rank of the
reading base: the value `level a F b (offset (level a F b) z + δ)` is the rank of Codex's
`windowTape`, which is in place below `pb T (n+1)`, and it has an accepted name of root 0. -/
theorem increment_named (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (initial V)) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (initial W)) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) {t : ℕ} {z δ : O} (lo : a ≤ z)
    (hz : z < sectionAfter F a b t) (hδ : ω ≤ δ) (lt : δ < rB F a n j) :
    ∃ ds c, Block (windowTape T (seqB T V n j) V W ds)
        (level a F b (offset (level a F b) z + δ)) ∧
      InPlace (pb T (n+1)) (ready (windowTape T (seqB T V n j) V W ds)) ∧
      nameChild T (0,c) = some (stem ++ windowTape T (seqB T V n j) V W ds) ∧
      accepts T (0,c) = true ∧ denotes T (0,c) (level a F b (offset (level a F b) z + δ)) := by
  obtain ⟨ds,_,hb,d⟩ := window_exists g hV dV hW dW ha hi lt
  obtain ⟨c,k⟩ := named_ready g hb d
  have nG := (linked_level hV hW g).normal
  have e : level a F b (offset (level a F b) z + δ) = sectionAfter F a b δ := by
    rw [offset_shift nG t lo hz hδ]
    rfl
  rw [e]
  exact ⟨ds,c,hb,d,k⟩

/-! ## The literal twin for the increment `ω^(h+1)` -/

theorem one_add_wpow (h : ℕ) : 1 + (ω:O)^(h+1) = (ω:O)^(h+1) := by
  apply Ordinal.one_add_of_omega0_le
  have x := wpow_mono (show 1 ≤ h+1 by omega)
  simpa using x

theorem le_wpow (h : ℕ) : ω ≤ (ω:O)^(h+1) := by
  have x := wpow_mono (show 1 ≤ h+1 by omega)
  simpa using x

/-- **The twin over a chain reading base is in place.** The index step with the letter
`omegaLetter h` over a reading base in the window is in place below the next self-position
base, and its rank is the `ω^(h+1)`-th point. -/
theorem omega_twin (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (h : ℕ) :
    InPlace (pb T (n+1)) (seqB T V n j ++
        Product.placed (inscribe (atBlock V) W T) (omegaLetter h) (slot (seqB T V n j))) ∧
      Block (seqB T V n j ++
        Product.placed (inscribe (atBlock V) W T) (omegaLetter h) (slot (seqB T V n j)))
        (sectionAfter F a b ((ω:O)^(h+1))) := by
  refine ⟨letter_inplace g hV dV hW dW ha hi (omega_chain T V n j h),?_⟩
  have hX : Block (omegaLetter h) (1 + (ω:O)^(h+1)) := by
    rw [one_add_wpow]
    exact omegaLetter_block h
  have s := index_free g hV hW (seqB_block g hV n j) (rB_eps g a n j) (seqB_len T V n j)
    (ha.le.trans (rB_ge g a n j)) hi hX
  rwa [place_at,← img]

/-- The same as an accepted name. -/
theorem omega_named (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (h : ℕ) :
    ∃ c, nameChild T (0,c) = some (stem ++ layer (slot (seqB T V n j) - 3)
        (img T (seqB T V n j) V W) (omegaLetter h)) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (sectionAfter F a b ((ω:O)^(h+1))) := by
  have hX : Block (omegaLetter h) (1 + (ω:O)^(h+1)) := by
    rw [one_add_wpow]
    exact omegaLetter_block h
  exact letter_named g hV dV hW dW ha hi hX (omega_chain T V n j (h+1))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
