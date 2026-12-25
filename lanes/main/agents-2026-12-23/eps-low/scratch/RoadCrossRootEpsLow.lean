import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary
/-!
# CROSS-ROOT: a table of blocks for the epsilon numbers below ζ₀

**Source.** From the part below ζ₀ of an unfinished draft by Gemini, `GeminiCrossRootEpsBlocksComp` (claim `2026-12-23-2020-gemini-cross-root-eps-blocks-computable`), which did not check. The table and the plan of the proofs are Gemini's; the blocks `emitAt` and their ranks are Dot's (`DotCrossRootIterEpsLibrary`). Claude (Opus 5.6) repaired the two gaps (`zeta_le_core`, where the draft had a `sorry`, and `zetaTab_all`), and uses the encoding of names from the library.

* `zetaTab k`: decodes `k` to a budget and a name; if the name has a stage below ζ₀ and digits, it gives the block for `ε_x`, where x is the ordinal of the name.
* **`zetaTab_ok`**: every entry is a block of epsilon rank whose ε-jump lies in the cone, at every base.
* **`zetaTab_all`**: every epsilon number below ζ₀ is the rank of an entry.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- `emitAt_spec` with the ε-jump in place of `ready`. -/
theorem emitAt_advance {R : Pat} {r : O} (hR : Block R r) (fr : InPlace R factorRows)
    {ds : Digits} {x : O} (d : Fits R ds x) (pos : NonemptyDigits ds) {n : ℕ}
    (st : Stage n x) :
    Block (emitAt n ds) (ε_ x) ∧ InPlace factorRows (Product.advance (emitAt n ds)) := by
  obtain ⟨y, p, yp, e⟩ := obtain_digits hR fr d pos st
  have h := lib_rank n
  have yl : y < ε_ (a n) := (show y ≤ x from e ▸ le_add_self).trans_lt st.2
  have yl' : (ω : O) * y < ε_ (a n) := by
    have m := isPrincipal_mul_omega0_opow_opow (ε_ (a n))
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon _) yl
  have wf := weightFits hR fr p (.refl _) yp h (fr.trans (lib_place n)) yl'
  have l : 0 < (lib n).length := by simp [lib, Product.sequence, atomRows]
  obtain ⟨b, z⟩ := wf.advance h l h l
  rw [e] at b
  exact ⟨b, (lib_absorbed n).trans z⟩

def nameN (n : ℕ) : CutAddr := (Encodable.decode (α := CutAddr) n).getD (0,[])

/-- **The table below ζ₀.** -/
def zetaTab (k : ℕ) : Pat :=
  if (cwalk (family epsStep (nameN k.unpair.2).1) (nameN k.unpair.2).2).isSome = true then
    match pickStage k.unpair.1 (nameN k.unpair.2), digitsOf epsStep ((nameN k.unpair.2).1+1) k.unpair.1 (nameN k.unpair.2) with
    | some n, some r => emitAt n r.1
    | _, _ => rootZero
  else rootZero

private theorem ceil_factor (n : ℕ) : InPlace (ceilingRows epsStep n) factorRows := .pre (List.prefix_append ..) (.refl _)

/-- **Every entry is allowed**, at every supported base. -/
theorem zetaTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T zetaTab := by
  intro k
  unfold zetaTab
  set f := k.unpair.1
  set i := nameN k.unpair.2
  split_ifs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨x, hx⟩ := rQ.ranked
    have hd : denotesE epsStep i x := ⟨Q, hQ, hx⟩
    cases hp : pickStage f i with
    | none => exact zero_atom g
    | some n =>
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => exact zero_atom g
      | some r =>
        have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
        obtain ⟨hb, hadv⟩ := emitAt_advance (ceiling_block (support epsilon_jump (i.1 + 1))) (ceil_factor _) hf.fits hf.pos (pickStage_sound hd hp)
        exact ⟨x, 0, hb, reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩
  · exact zero_atom g

/-- ζ₀ is at most C: the tape of ζ₀ is reached from the tape of C. -/
theorem zeta_le_core : zeta ≤ coreBound := by
  obtain ⟨y, l, r⟩ := reach_rank (zeta_place.reaches factor_block) factor_block.rank
  exact (hasRankRaw_unique zeta_rank.rank r).trans_le l

theorem core_height : (coreBound : O) < height εF :=
  (next_spec (support epsilon_jump 0).large.normal coreBound).1.1.trans_le (Ordinal.le_iSup (fun n => ceilingAt (stage εF n)) 0)

/-- **Every epsilon number below ζ₀ is the rank of an entry.** -/
theorem zetaTab_all {x : O} (hl : ε_ x < zeta) : ∃ k, Block (zetaTab k) (ε_ x) := by
  have hx : x < zeta := (base_step.normal.strictMono.le_apply (x := x)).trans_lt hl
  obtain ⟨i, di⟩ := (named_iff epsilon_jump).mpr ((hx.trans_le zeta_le_core).trans core_height)
  obtain ⟨n, ⟨N, hp⟩, st⟩ := pickStage_settles di hx
  obtain ⟨M, r, hr⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  have hf := digitsOf_sound epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _)) (hr M le_rfl)
  obtain ⟨Q, hQ, _⟩ := id di
  have hp' : pickStage (max N M) i = some n := hp _ (le_max_left N M)
  have hr' : digitsOf epsStep (i.1+1) (max N M) i = some r := hr _ (le_max_right N M)
  refine ⟨Nat.pair (max N M) (Encodable.encode i), ?_⟩
  have e : nameN (Encodable.encode i) = i := by rw [nameN, Encodable.encodek]; rfl
  unfold zetaTab
  rw [Nat.unpair_pair]
  dsimp only
  rw [e, if_pos (by rw [hQ]; rfl), hp', hr']
  exact (emitAt_advance (ceiling_block (support epsilon_jump (i.1 + 1))) (ceil_factor _) hf.fits hf.pos st).1
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.zetaTab_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.zeta_le_core
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.zetaTab_all
