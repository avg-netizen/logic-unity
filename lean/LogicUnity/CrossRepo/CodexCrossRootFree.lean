import LogicUnity.CrossRepo.CodexCrossRootSuccessors

/-!
# CROSS-ROOT. All fixed points below C have free bases

The standard sequence condition excludes a second pair immediately
before a node closing a pair. Thus the prefix before this closure is
itself fixed and, by the closure rank, is the preceding fixed point.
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
open RoadCrossRoot.Calc.Gen (pairK_good pair_low zet zet_fix zet_next zet_between zet_mono FreeBase CNam InCone)
open RoadCrossRoot.Compose (feedTwo)
open RoadCrossRoot.Open (FixedBelow SuccAll BasesBelow)
open scoped Ordinal

set_option maxHeartbeats 800000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

theorem no_double_pair (L : NestL W g (n+4)) (l : 5 ≤ n)
    (p : g n = K 4) (u : g (n+1) = F n)
    (q : g (n+2) = K 4) (v : g (n+3) = F (n+2)) (r : g (n+4) = N (n+2)) : False := by
  have ep := dep_succ (by rw [pt_K p]; omega : pt g n < n)
  have eu := dep_succ (by rw [pt_F u]; omega : pt g (n+1) < n+1)
  have eq := dep_succ (by rw [pt_K q]; omega : pt g (n+2) < n+2)
  have ev := dep_succ (by rw [pt_F v]; omega : pt g (n+3) < n+3)
  have er := dep_succ (by rw [pt_N r]; omega : pt g (n+4) < n+4)
  rw [pt_K p] at ep
  rw [pt_F u] at eu
  rw [pt_K q] at eq
  rw [pt_F v] at ev
  rw [pt_N r] at er
  have k := L.std.std n (n+2) 2 (by omega) (by omega) (by omega) le_rfl
    ⟨by rw [num_K p,num_K q],fun i a b => by rw [show i=n+1 by omega]; omega,
      by omega,fun i a b _ => by rw [show i=n+1 by omega,num_K q,num_F u]⟩
    (fun i a b => by
      rw [show i=1 by omega,show n+2+1=n+3 by omega,num_F u,num_F v]
      omega)
    (by rw [show n+2+2=n+4 by omega]; omega)
  rw [show n+2+2=n+4 by omega] at k
  omega

theorem no_double_pair_in (w : Reaches (pairR b) (tape g (n+4)))
    (T : TameL W g (n+4)) (l : 5 ≤ n)
    (p : g n = K 4) (u : g (n+1) = F n)
    (q : g (n+2) = K 4) (v : g (n+3) = F (n+2)) (r : g (n+4) = N (n+2)) : False := by
  obtain ⟨h,m,e,L,_⟩ := (pair_nest b).reach w
  have eq : m = n+4 := by simpa using congrArg List.length e.symm
  subst m
  have c : ∀ i, 1 ≤ i → i ≤ n+4 → h i = g i := by
    intro i a b
    rw [← kdAt_tape L.tame.good a b,← e,kdAt_tape T.good a b]
  exact no_double_pair L l ((c _ (by omega) (by omega)).trans p)
    ((c _ (by omega) (by omega)).trans u) ((c _ (by omega) (by omega)).trans q)
    ((c _ (by omega) (by omega)).trans v) ((c _ (by omega) (by omega)).trans r)

theorem Paired.close_eq (H : Paired g (n+3)) (e : tape g n = stem ++ U)
    (q : g (n+1) = K 4) (v : g (n+2) = F (n+1)) (r : g (n+3) = N (n+1)) :
    tape g (n+3) = stem ++ closeAt U (feedTwo (slot U)) := by
  have t : g (n+2) ≠ K 4 := by simp [v]
  have l : 4 ≤ n := by
    by_contra! l
    have a := H.seed (n+1) (by omega)
    rw [q] at a
    interval_cases n <;> contradiction
  have B := H.pre (by omega) (show n+2 ≤ n+3 by omega) t
  have a : slot U = n+1 := by rw [slot,← e,tape_length]
  rw [tape_succ,B.feed_eq e q v,row_N r,closeAt,slot_add,a,List.append_assoc]
  rfl


def FreeClosed (x : O) : Prop :=
  ∃ U, FreeBase U x ∧ InCone (stem ++ closeAt U (feedTwo (slot U)))

theorem Paired.closed_pair (H : Paired g (n+3)) (T : TameL W g (n+3))
    (w : Reaches (pairR b) (tape g (n+3))) (r : HasRankRaw (tape g (n+3)) (zet (x+1)))
    (q : g (n+1) = K 4) (v : g (n+2) = F (n+1)) (e : g (n+3) = N (n+1)) :
    FreeClosed (zet x) := by
  have l := (ref_K T.good (by omega) (by omega) q).2
  obtain ⟨j,wj⟩ := pairR_in b
  have C : InCone (tape g (n+3)) := ⟨j,wj.trans w⟩
  have p := (rootAt epsilon_jump j).1.reached (wj.trans w)
  have last : g n ≠ K 4 := fun k => by
    have a := (H.follows n (ref_K T.good (by omega) (by omega) k).2 (by omega) k).2
    simp [q] at a
  have A := H.pre (by omega) (show n ≤ n+3 by omega) last
  have l5 : 5 ≤ n := by
    by_contra! lt
    obtain rfl : n = 4 := by omega
    have e' := H.close_eq A.base q v e
    rw [e'] at r
    have eq : zet (x+1) = zet 0 :=
      hasRankRaw_unique r (GeminiCrossRootFreeBaseVeblen.close_atom_rank 0).rank
    exact (zet_mono (show (0:O) < x+1 from zero_lt_one.trans_le le_add_self)).ne eq.symm
  have next : g (n-1) ≠ K 4 := by
    intro k
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one] at k
    have a := (ref_K T.good (by omega) (by omega) k).2
    exact no_double_pair_in w T a k (H.follows _ a (by omega) k).2 q v e
  have B : TameL W g n := .inl (T.drop.pre (by omega))
  have p' := pre_root p (by omega : n ≤ n+3) (by omega)
  obtain ⟨z,u⟩ := p'.ranked
  have f := A.zeta B p' u l5 next
  obtain ⟨d,hd⟩ := (mem_range_deriv epsilon_jump.normal).mpr f
  change zet d = z at hd
  subst z
  obtain ⟨U,a,D,len⟩ := A.block B p' u
  have cl : Block (closeAt U (feedTwo (slot U))) (zet (d+1)) :=
    GeminiCrossRootFreeBaseVeblen.close_rank_step 1 D len
  rw [H.close_eq a q v e] at r C
  have eq := zet_mono.injective (hasRankRaw_unique r cl.rank)
  have xd : x = d := by
    rw [← Order.succ_eq_add_one,← Order.succ_eq_add_one] at eq
    exact Order.succ_injective eq
  subst d
  exact ⟨U,.of_close (by rw [zet_fix]; exact D) len C cl,C⟩

theorem free_closed (l : zet x < coreBound) : FreeClosed (zet x) := by
  obtain ⟨b,g,n,a,w,H,T,q,e,r⟩ := paired_hit (zet_fix _) (next_zet_core l)
  obtain ⟨j,wj⟩ := pairR_in b
  obtain ⟨h,k,u⟩ := H.fixed_shape T ((rootAt epsilon_jump j).1.reached (wj.trans w)) r q e
  subst n
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  exact H.closed_pair T w r k u e

theorem basesBelow : RoadCrossRoot.Open.BasesBelow := by
  intro z e l
  obtain ⟨i,rfl⟩ := (mem_range_deriv epsilon_jump.normal).mpr e
  obtain ⟨U,u,_⟩ := free_closed (x:=i) l
  exact ⟨U,u⟩

theorem fixedBelow : RoadCrossRoot.Open.FixedBelow := by
  intro i l u n e
  obtain ⟨U,h,c⟩ := free_closed ((zet_next i).trans l)
  exact RoadCrossRoot.Open.fs_next h (zet_next i) (zet_fix _)
    (fun r a b => zet_between b r a le_rfl) c e n

end LogicUnity.CrossRepo.CodexCrossRoot
