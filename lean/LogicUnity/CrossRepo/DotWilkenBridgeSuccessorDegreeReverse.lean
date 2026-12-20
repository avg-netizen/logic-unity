import LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnCarlsonRow2Recurrence RnCarlsonIncompressible RnKappaRecursion
open DotWilkenBridgeMarkedNativeCut
open DotWilkenBridgeNativeCellFold
open DotWilkenHeight
open DotWilkenBridgeDisjointRank
open DotWilkenBridgeDisjointRankReflection (fan_yields_Q)
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps)
open RnTernaryVeblen (tveb sec sec_normal sec_pos sec_succ_eq sec_lt_phiOmega00 phiOmega00_le_valueIndex_chain2 omega0_opow_tveb)
noncomputable section
set_option maxHeartbeats 2300000

private theorem q_before_omega {a : O} (E : IsEps a) (n k : ℕ) :
    a*((n+1:ℕ):O)+(k:O)<a*ω := by
  have ap := (one_lt_of_eps E).pos
  have T : (k:O)<a := (natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self E)
  have L : a*((n+1:ℕ):O)+(k:O)<a*((n+1+1:ℕ):O) := by
    rw [show ((n+1+1:ℕ):O)=((n+1:ℕ):O)+1 from Nat.cast_succ (n+1),mul_add_one]
    exact (add_lt_add_iff_left _).2 T
  exact L.trans ((Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _))

/-- One actual ν-bar contains the marked disjoint fan and all requested
additional R₂ targets. In particular the proof does not combine fans
whose root varies with the number of extra targets. -/
theorem power_supplies_disjoint_fan_then_successors {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a) (n k : ℕ)
    (M : (ω:O)^(a*((n+1:ℕ):O)+((k+1:ℕ):O))≤muVal R a) :
    let ξ := (ω:O)^(a*((n+1:ℕ):O)+((k+1:ℕ):O))
    PatBase R (n+1) .nil k (nuVal R a ξ)
      (cutGrid R a ξ (a*((n+1:ℕ):O)+((k+1:ℕ):O))) := by
  let q := a*((n+1:ℕ):O)
  let η := q+(k:O)
  let ξ := (ω:O)^(q+((k+1:ℕ):O))
  have X : (ω:O)^(η+1)=ξ := by
    change (ω:O)^(q+(k:O)+1)=(ω:O)^(q+((k+1:ℕ):O))
    rw [Nat.cast_succ,add_assoc]
  let v := nuVal R a ξ
  let g := cutGrid R a ξ
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  have z : 0<q := mul_pos ap (by exact_mod_cast Nat.succ_pos n)
  have N : (ω:O)^η<muVal R a :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one η)).trans_le (X.trans_le M)
  have bar : g (η+1)∈blockJBar R a ξ := by
    rcases M.lt_or_eq with l|e
    · have C := powerCap_first_cycles hR aA E (q_before_omega E n (k+1)) l
      have I : powerWidthIdx R a (q+((k+1:ℕ):O))=q+((k+1:ℕ):O)+1 :=
        mul_left_cancel₀ ap.ne' C
      have U := nuWidth_endpoint hR aA E l
      rw [←powerWidthIdx_mul hR aA E l,I] at U
      have J : η+1=q+((k+1:ℕ):O) := by rw [Nat.cast_succ,add_assoc]
      rw [J,blockJBar,if_pos l]
      exact ⟨le_self_add,((add_lt_add_iff_left _).2
        ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))).trans_eq U⟩
    · obtain ⟨r,_,U⟩ := successor_power_terminal_residue hR aA E (X.trans e)
      rw [X,←powerWidthIdx_mul hR aA E N,
        mul_left_cancel₀ ap.ne' (powerCap_first_cycles hR aA E (q_before_omega E n k) N)] at U
      rw [blockJBar,if_neg (not_lt_of_ge e.ge)]
      exact ⟨le_self_add,U.symm ▸ le_self_add⟩
  have V := nuVal_mem_nuSet hR a1 aA ai M
  have gm : StrictMono g := fun i j h=>(add_lt_add_iff_left _).2
    ((Ordinal.isNormal_mul_right kp).strictMono h)
  have gv : g 0=v := by simp [g,cutGrid,v]
  have G (i : O) (I : i≤η+1) : g i∈blockJBar R a ξ :=
    bar_bounds bar ((gv.symm.trans_le (gm.monotone (show (0:O) ≤ i from zero_le)))) (gm.monotone I)
  have row (i : O) (I : i≤η+1) : R 2 v (g i) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai M).2
      ⟨G i I,dvd_add V.2.1 (dvd_mul_right _ _)⟩
  have q1 : q+1≤η+1 := add_le_add_left le_self_add 1
  let u (i : Fin (n+1)) : O := a*((i.val+1:ℕ):O)
  have uL (i : Fin (n+1)) : u i≤q := mul_le_mul_right
    (by exact_mod_cast Nat.succ_le_of_lt i.isLt) a
  have up (i : Fin (n+1)) : 0<u i := mul_pos ap (by exact_mod_cast Nat.succ_pos i.val)
  have u1 (i : Fin (n+1)) : u i+1≤η+1 := (add_le_add_left (uL i) 1).trans q1
  have J : DotWilkenBridgeDisjointRankReflection.Q R (n+1) v (g (q+1)) :=
    fan_yields_Q (gv.symm.trans_lt (gm (z.trans (lt_add_one _)))) (row _ q1)
      (fun i=>g (u i)) (fun i=>g (u i+1))
      (fun i=>⟨gv.symm.trans_lt (gm (up i)),gm (lt_add_one _),
        gm.monotone (add_le_add_left (uL i) 1),row _ ((lt_add_one _).le.trans (u1 i)),
        row _ (u1 i),(native_marked_carry_at_restart hR aA E M i.val (G _ (u1 i))).1⟩)
      (by
        intro i j ij
        apply gm
        have T : u i≤a*(j.val:O) := mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt ij) a
        change u i+1<a*((j.val+1:ℕ):O)
        rw [Nat.cast_succ,mul_add_one]
        exact (add_le_add_left T 1).trans_lt ((add_lt_add_iff_left _).2 a1))
  have cap (i : ℕ) (I : i≤k) : q+((i+1:ℕ):O)≤η+1 := by
    rw [Nat.cast_succ,←add_assoc]
    exact add_le_add_left (add_le_add_right (by exact_mod_cast I) q) 1
  have Ind (i : ℕ) (I : i≤k) :
      PatBase R (n+1) .nil i v (g (q+((i+1:ℕ):O))) := by
    induction i with
    | zero => simpa [PatSucc,PatLim] using J
    | succ i IH =>
      refine ⟨⟨_,IH (Nat.le_of_succ_le I),gm ?_⟩,row _ (cap _ I)⟩
      exact (add_lt_add_iff_left _).2 (by exact_mod_cast Nat.lt_succ_self (i+1))
  exact Ind k le_rfl

theorem veblen_successor_level_le_of_native_power {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aH : a<nativeChainIndex 1) (E : IsEps a)
    (n k : ℕ) (M : (ω:O)^(a*((n+1:ℕ):O)+((k+1:ℕ):O))≤muVal R a) :
    tveb (n+1) (k:O) 0≤a := by
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have X := power_supplies_disjoint_fan_then_successors hR aA E n k M
  have L := veblen_le_patBase hR X
  have F : lvlOrd (n+1) .nil k=(k:O) := by simp [lvlOrd,val]
  rw [F] at L
  by_contra! D
  have T : IsEps (tveb (n+1) (k:O) 0) := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  have H1 := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  have neH := nextEps_le_of_lt_eps aH H1
  have U := HeightStopsThroughChain3.lhVal_lt_eps_of_le_nativeChainIndex_one hR
    (nextEps_isEps a) neH a (HeightStopsTerminalCaps.lt_nextEps a)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := (nuVal_mem_nuSet hR a1 aA ai M).1.2
  exact U.not_ge ((nextEps_le_of_lt_eps D T).trans (L.trans V))

#print axioms power_supplies_disjoint_fan_then_successors
#print axioms veblen_successor_level_le_of_native_power

open DotWilkenBridgePolyDerivative
open DotWilkenBridgePolyPhase (phase phase_power scale)
open DotWilkenBridgeAlignedPhase (next_phase_at_aligned)

theorem native_power_at_every_finite_successor_level {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) :
    ∀ (k : ℕ) (i : O), tveb (n+1) (k:O) i≤nativeChainIndex 1 →
    (ω:O)^(tveb (n+1) (k:O) i*((n+1:ℕ):O)+((k+1:ℕ):O))≤
      muVal R (tveb (n+1) (k:O) i) := by
  intro k
  induction k with
  | zero =>
      intro i I
      let a := sec (n+1) i
      have J : a≤nativeChainIndex 1 := by simpa [tveb] using I
      have E := positive_section_epsilon n i
      have P := next_phase_at_aligned hR (J.trans_lt (nativeChainIndex_lt_A 1)) E
        (Nat.succ_pos n) (native_mu_admits_finite_section_degree hR n i J)
      rw [phase_power E] at P
      simpa [tveb] using P
  | succ k IH =>
      intro i I
      let a := tveb (n+1) ((k+1:ℕ):O) i
      let G := tveb (n+1) (k:O)
      let j : O := ((k+1:ℕ):O)
      have A1 : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) i
      have jP : 0<j := by
        change (0:O)<((k+1:ℕ):O)
        exact_mod_cast Nat.succ_pos k
      have ja : j<a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self A1)
      have F : G a=a := veblenWith_veblenWith_of_lt (sec_normal (n+1))
        (by exact_mod_cast Nat.lt_succ_self k) i
      have B : ∀ x : O, j<G x → G x≤nativeChainIndex 1 → phase (G x) (n+1) j≤muVal R (G x) := by
        intro x _ H
        rw [phase_power (omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) x)]
        exact IH x H
      have Q := strict_phase_at_normal_fixed hR (Nat.succ_pos n) jP ja G
        (isNormal_veblenWith (sec_normal (n+1)) _)
        (omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n))) B F I
      have T := next_phase_of_strict hR (I.trans_lt (nativeChainIndex_lt_A 1)) A1 Q
      rw [phase_power A1] at T
      change (ω:O)^(a*((n+1:ℕ):O)+((k+1+1:ℕ):O))≤muVal R a
      rw [show ((k+1+1:ℕ):O)=j+1 from Nat.cast_succ (k+1)]
      exact T

theorem first_native_power_at_each_finite_successor_level {R : Rows}
    (hR : presents (·≤2) false R) (n k : ℕ) :
      IsLeast {a : O | a<nativeChainIndex 1 ∧ IsEps a ∧
        (ω:O)^(a*((n+1:ℕ):O)+((k+1:ℕ):O))≤muVal R a} (tveb (n+1) (k:O) 0) := by
  let a := tveb (n+1) (k:O) 0
  let b := sec (n+2) 0
  have B : IsEps b := positive_section_epsilon (n+1) 0
  have F : tveb (n+1) b 0=b := by
    have N := isNormal_veblenWith_zero (sec_normal (n+1)) (sec_pos (n+1))
    change tveb (n+1) (sec (n+2) 0) 0=sec (n+2) 0
    rw [sec_succ_eq]
    exact deriv_fp N 0
  have ab : a<b := ((isNormal_veblenWith_zero (sec_normal (n+1)) (sec_pos (n+1))).strictMono
    ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self B))).trans_eq F
  have H := ab.trans ((sec_lt_phiOmega00 (n+2)).trans_le phiOmega00_le_valueIndex_chain2)
  exact ⟨⟨H,omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0,
    native_power_at_every_finite_successor_level hR n k 0 H.le⟩,
    fun _ M=>veblen_successor_level_le_of_native_power hR M.1 M.2.1 n k M.2.2⟩

#print axioms native_power_at_every_finite_successor_level
#print axioms first_native_power_at_each_finite_successor_level

theorem finite_successor_level_exact_native_mu {R : Rows}
    (hR : presents (·≤2) false R) (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    muVal R a=(ω:O)^(a*((n+1:ℕ):O)+((k+1:ℕ):O)) := by
  let a := tveb (n+1) (k:O) 0
  have H := (first_native_power_at_each_finite_successor_level hR n k).1
  have P := (phase_power H.2.1 (n+1) ((k+1:ℕ):O))
  refine le_antisymm (le_of_not_gt (fun L=>?_)) H.2.2
  have Q := next_phase_of_strict hR (H.1.trans (nativeChainIndex_lt_A 1)) H.2.1 (P.trans_lt L)
  rw [phase_power H.2.1,←Nat.cast_succ] at Q
  have J := veblen_successor_level_le_of_native_power hR H.1 H.2.1 n (k+1) Q
  exact (((isNormal_veblenWith_zero (sec_normal (n+1)) (sec_pos (n+1))).strictMono
    (show (k:O)<((k+1:ℕ):O) by exact_mod_cast Nat.lt_succ_self k)) : a<tveb (n+1) ((k+1:ℕ):O) 0).not_ge J

#print axioms finite_successor_level_exact_native_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
