import LogicUnity.CrossRepo.CodexCrossRootZeta

/-!
# CROSS-ROOT. The fundamental sequence at all successor fixed points

The paired closure below C and the derivative closure above C give
the same sequence. The entries of C itself are fixed by epsilon.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack BOPath.Above.Product
open RoadCrossRoot.Calc (reach_pre)
open RoadCrossRoot.Calc.Gen (pairK pairK_F pairK_K pair_core pairR pair_cover pairR_in pair_nest prefix_lt)
open RoadCrossRoot (family rootAt)
open RoadCrossRoot.Walk
open RoadCrossRoot.Calc.Gen.Shape RoadCrossRoot.Calc.Gen.Shape.Kd
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open DotCrossRootIterEpsLibrary (feed2)
open GeminiCrossRootFreeBaseVeblen (step_feed_rank)
open RoadCrossRoot.Jump (Start StartTab start_of_feed)
open RoadCrossRoot.Calc.Gen (pairK_good pair_low zet zet_fix zet_next zet_between zet_mono FreeBase CNam InCone Call Later closed_calls stair seed_calls seed_in seedTape_rank)
open RoadCrossRoot.Compose (feedTwo)
open RoadCrossRoot.Open (FixedBelow SuccAll BasesBelow)
open scoped Ordinal

set_option maxHeartbeats 800000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

theorem derivative_fs {u : CNam} (e : u.ord = zet (x+1))
    (b : Block U (zet x)) (p : InCone (stem ++ (U ++ Product.upgrade epsStep (slot U)))) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (stair (zet x) (2^(n+1))) := by
  have b' : Block U (ε_ (zet x)) := by rwa [zet_fix]
  have l := RoadCrossRoot.Jump.len_pos b'
  have r : Block (U ++ Product.upgrade epsStep (slot U)) (zet (x+1)) :=
    epsilon_jump.derivative.advances.step b l
  rw [Product.upgrade,cap_eq] at p r
  have a : Later (closeAt U (feed epsStep (slot U)))
      (fun m => ε_ (stair (zet x) (2^(m+1)))) :=
    closed_calls (base_step.feed_rank b' l) l (base_step.toSegment.feed.pos (slot_gt l))
      fun m => base_step.feeds b' l (2^(m+1))
  exact (Call.callAt ⟨_,a,rfl⟩).name p (e ▸ r.rank)

theorem fixedAll : RoadCrossRoot.Open.FixedRule (fun _ => True) := by
  intro x _ u n e
  have low : zet x < height (fun t : O => ε_ t) := (zet_next x).trans (e ▸ u.ord_lt)
  obtain ⟨j,U,b,p⟩ := zetaStep_exists (zet_fix _) low
  cases j with
  | true => exact derivative_fs e b p n
  | false =>
    have h := zetaStep_rank false b (zet_fix x)
    have b' : Block U (ε_ (zet x)) := by rwa [zet_fix]
    exact RoadCrossRoot.Open.fs_next (.of_close b' (RoadCrossRoot.Jump.len_pos b') p h)
      (zet_next x) (zet_fix _) (fun r a b => zet_between b r a le_rfl) p e n

theorem core_fixed {u : CNam} (e : u.ord = coreBound) (n : ℕ) :
    ε_ (CNam.fs u n).ord = (CNam.fs u n).ord := by
  have r := CNam.fs_any (u:=u) ⟨0,seed_in⟩ (by decide) (by rw [e]; exact seedTape_rank) (seed_calls n)
  exact pair_fixed Nat.one_le_two_pow r

end LogicUnity.CrossRepo.CodexCrossRoot

