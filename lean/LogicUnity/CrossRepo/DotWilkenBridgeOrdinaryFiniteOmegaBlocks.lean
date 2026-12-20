import LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofSeed
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryOmegaBlock

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryFiniteOmegaBlocks
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeAnchoredRoomReverse
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeStackedRoofGeometry DotWilkenBridgeStackedRoofSeed
open DotWilkenBridgeOrdinaryOmegaBlock DotWilkenBridgeLimitRoofCalibrate
open AnswerCoreFirstChainThreshold
open Proofs.N61 (canonicalRange)
open Wilken2021 (one_lt_of_eps)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
noncomputable section
set_option maxHeartbeats 3200000

theorem room_two_at_exact_accumulation {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (C : ExactCycle R a)
    (D : ∀ p<a,∃ b,p<b ∧ b<a ∧ ExactCycle R b) : Room R a 2 := by
  obtain ⟨B,E,M⟩ := C
  have aH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have a1 := one_lt_of_eps E
  have W : (1:O)∈canonicalRange 2 := by simpa only [lhVal_one] using lhVal_mem (a1.trans aA)
  have H := (exact_cycle_room_successor_iff_cofinal hR B E M one_pos a1 W).2 (fun p P=>by
    obtain ⟨b,pb,ba,BB,EB,MB⟩ := D p P
    have bh := ba.trans aH
    have bA := bh.trans (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bh.le EB
    exact ⟨b,pb,ba,EB,MB,room_of_one hR bA EB K ((idx_power EB).trans_le MB.ge)⟩)
  simpa only [one_add_one_eq_two] using H

theorem no_room_two_at_ordinary_successor {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (C : ExactCycle R (G (i+1)))
    (Only : OnlyOrdinaryBelow R (G (i+1))) : ¬Room R (G (i+1)) 2 := by
  intro RM
  obtain ⟨A,E,M⟩ := C
  have AH := A.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have W : (1:O)∈canonicalRange 2 := by
    simpa only [lhVal_one] using lhVal_mem ((one_lt_of_eps E).trans (AH.trans (nativeChainIndex_lt_A 1)))
  have D := canonical_room_successor_reflects_cofinally hR A E M one_pos W
    (by simpa only [one_add_one_eq_two] using RM)
  obtain ⟨b,L,U,EB,MB,_⟩ := D (G i) (G_normal.strictMono (lt_add_one i))
  obtain ⟨j,J⟩ := Only b U (U.trans AH) EB MB
  have I := G_normal.strictMono.lt_iff_lt.1 (L.trans_eq J.symm)
  have P := G_normal.strictMono.lt_iff_lt.1 (J.trans_lt U)
  exact (Order.lt_add_one_iff.1 P).not_gt I

theorem ordinary_block_cofinal {i b : O} (B : b<G (i+ω)) :
    ∃ n : Nat,b<G (i+n) := by
  rw [G_normal.apply_of_isSuccLimit (Ordinal.isSuccLimit_add i isSuccLimit_omega0)] at B
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp B
  by_cases U : j.1 < i
  · exact ⟨0,by simpa only [Nat.cast_zero,add_zero] using J.trans (G_normal.strictMono U)⟩
  · obtain ⟨k,K⟩ := exists_add_of_le (not_lt.1 U)
    have Lk : k<ω := (add_lt_add_iff_left _).1 (K.symm.trans_lt j.2)
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 Lk
    exact ⟨n,J.trans_eq (congrArg G K)⟩

theorem finite_shift_below_block_end (i : O) (k : Nat) : i + (k:O) < i + ω :=
  (add_lt_add_iff_left i).2 (natCast_lt_omega0 k)

theorem head_cell_for_zero_stack {R : Rows} (hR : presents (·≤2) false R) : HeadCell R 0 ω := by
  intro u e E H
  obtain ⟨a,_,C,RM,x,y,U,Y,R2,Cell⟩ := head_zero_normalizes_with_room_two hR E H
  exact ⟨x,y,a,U,Y,le_of_not_gt (fun L=>no_room_two_before_first_ordinary_limit hR L C RM),R2,Cell⟩

/-- The new stack cannot normalize to the old limit (its inner
roof needs a strictly earlier donor), nor anywhere in the intervening
successor block (which has only one unit of terminal room). -/
theorem head_cell_moves_to_next_limit {R : Rows} (hR : presents (·≤2) false R)
    {n : Nat} {i : O} (H : HeadCell R n i) (Ord : OnlyOrdinaryBelow R (G (i+ω))) :
    HeadCell R (n+1) (i+ω) := by
  intro u e EB Roof
  obtain ⟨a,AE,C,RM,⟨x,y,U,Y,R2,Cell⟩,p,PA,PP⟩ :=
    nested_roof_normalizes_to_donor_with_earlier_inner hR EB Roof
  obtain ⟨v,w,b,V,W,Ib,R2',CB⟩ := H 0 p (PA.trans C.1) PP
  have Ti : G i<a := Ib.trans_lt ((le_add_self.trans CB.1).trans_lt (W.trans PA))
  have Bound : G (i+ω)≤a := le_of_not_gt fun L=>by
    have aH := C.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    obtain ⟨j,J⟩ := Ord a L aH C.2.1 C.2.2
    have IL := G_normal.strictMono.lt_iff_lt.1 (Ti.trans_eq J.symm)
    have JL := G_normal.strictMono.lt_iff_lt.1 (J.trans_lt L)
    obtain ⟨r,Eq⟩ := exists_add_of_le IL.le
    have R0 : 0<r := by
      by_contra! Z
      rw [nonpos_iff_eq_zero.1 Z,add_zero] at Eq
      exact IL.ne' Eq
    have RL : r<ω := (add_lt_add_iff_left i).1 (Eq.symm.trans_lt JL)
    obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.1 RL
    cases k with
    | zero => exact (lt_irrefl _ R0).elim
    | succ k =>
      have A : a=G ((i+(k:O))+1) := by
        rw [←J,Eq,Nat.cast_succ,add_assoc]
      have V : OnlyOrdinaryBelow R a := by
        exact fun b B BH BE BM=>Ord b (B.trans L) BH BE BM
      exact no_room_two_at_ordinary_successor hR (A ▸ C) (A ▸ V) (A ▸ RM)
  exact ⟨x,y,a,U,Y,Bound,R2,Cell⟩

def blockIndex (n : Nat) : O := ω*((n:O)+1)

theorem blockIndex_succ (n : Nat) : blockIndex (n+1)=blockIndex n+ω := by
  simp only [blockIndex,Nat.cast_succ,mul_add_one]

private theorem block_index_lt_point (n : Nat) : blockIndex n<point := by
  have Fin := (natCast_lt_omega0 (n+1)).trans omega_point
  have W := (Wilken2021.epsMult₁₉ point_eps).1 omega_point Fin
  simpa only [blockIndex,Nat.cast_succ] using W

structure BlockPack (R : Rows) (n : Nat) where
  before : G (blockIndex n)<FirstChartBeyondCycle R
  noExtra : OnlyOrdinaryBelow R (G (blockIndex n))
  cell : HeadCell R n (blockIndex n)
  witness : ∃ e≤lhVal (G (blockIndex n)),Head (RoofStack n) R 0 e
  seed : CappedCycleSeed R (blockIndex n)

theorem every_finite_omega_block {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    Nonempty (BlockPack R n) := by
  induction n with
  | zero =>
    obtain ⟨S⟩ := capped_first_limit_seed hR
    have I : blockIndex 0=ω := by simp [blockIndex]
    exact ⟨⟨I.symm ▸ first_limit_ordinary_before_restart hR,
      I.symm ▸ first_limit_ordinary_no_extras hR,I.symm ▸ head_cell_for_zero_stack hR,
      ⟨lhVal (G ω),I.symm ▸ le_rfl,stack_zero_head_iff.2 (first_ordinary_limit_has_physical_head hR)⟩,
      I.symm ▸ S⟩⟩
  | succ n IH =>
    obtain ⟨P⟩ := IH
    let i := blockIndex n
    have PN : i+ω<point := (blockIndex_succ n).symm.trans_lt (block_index_lt_point (n+1))
    have pi := block_index_lt_point n
    have B := ordinary_block_end_before_restart hR PN P.before P.seed P.noExtra
    have C := ordinary_block_end_no_extras hR pi P.before P.seed P.noExtra
    have New := head_cell_moves_to_next_limit hR P.cell C
    have Phi := ordinary_exact_cycle_of_before_restart hR B
    have RM : Room R (G (i+ω)) 2 := room_two_at_exact_accumulation hR Phi (fun b L=>by
      obtain ⟨k,K⟩ := ordinary_block_cofinal L
      have H := (ordinary_block_finite_stages hR pi P.before P.seed P.noExtra k).2.1
      exact ⟨G (i+k),K,G_normal.strictMono (finite_shift_below_block_end i k),
        ordinary_exact_cycle_of_before_restart hR H⟩)
    obtain ⟨c,CB,HW⟩ := P.witness
    have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have aA := AH.trans (nativeChainIndex_lt_A 1)
    have KA := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le (G_eps (i+ω))
    have CA := CB.trans_lt ((lhVal_lt_kappaVal_of_lt hR
      (G_normal.strictMono (lt_add_of_pos_right i omega0_pos)) aA).trans_eq KA)
    have Occ := stack_promotes_into_room_two hR Phi RM CA HW
    have NewW : ∃ e≤lhVal (G (i+ω)),Head (RoofStack (n+1)) R 0 e := ⟨_,RM.2,Occ⟩
    let S (k : Nat) : CappedCycleSeed R (i+k) := Classical.choice
      (ordinary_block_finite_stages hR pi P.before P.seed P.noExtra k).2.2.1
    obtain ⟨Final⟩ := capped_stack_seed hR B New (finite_shift_below_block_end i)
      (fun _ L=>ordinary_block_cofinal L) S NewW
    have EQ := blockIndex_succ n
    exact ⟨⟨EQ.symm ▸ B,EQ.symm ▸ C,EQ.symm ▸ New,EQ.symm ▸ NewW,EQ.symm ▸ Final⟩⟩

theorem omega_squared_ordinary_no_extras {R : Rows}
    (hR : presents (·≤2) false R) : OnlyOrdinaryBelow R (G (ω*(ω:O))) := by
  intro a L AH E M
  have Lim := Ordinal.isSuccLimit_mul_right (omega0_pos : (0:O)<ω) isSuccLimit_omega0
  rw [G_normal.apply_of_isSuccLimit Lim] at L
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp L
  have Eq := (isNormal_mul_right (omega0_pos : (0:O)<ω)).apply_of_isSuccLimit isSuccLimit_omega0
  have JL : j.1<⨆ b : Set.Iio (ω:O), (ω:O)*b.1 := j.2.trans_eq Eq
  obtain ⟨k,K⟩ := Ordinal.lt_iSup_iff.mp JL
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 k.2
  have U : j.1<blockIndex n := K.trans_le
    ((isNormal_mul_right (omega0_pos : (0:O)<ω)).monotone (N.trans_le (lt_add_one _).le))
  obtain ⟨P⟩ := every_finite_omega_block hR n
  exact P.noExtra a (J.trans (G_normal.strictMono U)) AH E M

theorem omega_squared_ordinary_before_restart {R : Rows}
    (hR : presents (·≤2) false R) : G (ω*(ω:O))<FirstChartBeyondCycle R := by
  have P := (Wilken2021.epsMult₁₉ point_eps).1 omega_point omega_point
  exact ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono P).trans_eq nextCheck_fixed)
    (omega_squared_ordinary_no_extras hR)

theorem omega_squared_ordinary_exact_mu {R : Rows} (hR : presents (·≤2) false R) :
    ExactCycle R (G (ω*(ω:O))) :=
  ordinary_exact_cycle_of_before_restart hR (omega_squared_ordinary_before_restart hR)

#print axioms head_cell_moves_to_next_limit
#print axioms every_finite_omega_block
#print axioms omega_squared_ordinary_no_extras
#print axioms omega_squared_ordinary_before_restart
#print axioms omega_squared_ordinary_exact_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryFiniteOmegaBlocks
