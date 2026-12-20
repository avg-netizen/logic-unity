import LogicUnity.CrossRepo.DotWilkenBridgeLeastPureTail
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointRank
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeTailIntrinsicRank
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeDisjointRank
open DotWilkenBridgeDisjointRankReflection
open DotWilkenBridgeTernaryCutoffExact (sup_positive_sections_exact)
open RnTernaryVeblen (sec phiOmega00)
open RnCarlsonIncompressible (IsCovering)
open RnIndexOmegaOmega (idxBelow)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)

set_option maxHeartbeats 1900000

/-- A single tail with a non-grid exit supplies every finite disjoint
fan with the same source and the same first row-two target. -/
theorem tail_has_all_fans_at_same_target {R : Rows}
    (hR : presents (·≤2) false R) {x y z u : O} (T : Tail4 R x y z u) :
    ∀ n, Q R n x y := by
  obtain ⟨xy,yz,zu,ry,rz,ru⟩ := T
  intro n
  induction n with
  | zero => exact ⟨xy,ry⟩
  | succ n IH =>
    have YZ : R 1 y z := RnAnFamily.rows1_between hR yz.le zu.le ru
    have J : Q R (n+1) x z := ⟨⟨z,⟨y,IH,yz,YZ⟩,rz,le_rfl⟩,rz⟩
    obtain ⟨S,xS,zS,BS,CS⟩ := Q.cover_support J
    obtain ⟨f,L,Fx,Or,Rw,Rs⟩ := ((RnSignedCovering313.forward hR y u).1 ru).2 S
      (fun p pS=>(BS p pS).trans_lt zu)
    have G := CS f (show IsCovering R S f from ⟨Or,Rw,Rs⟩)
    rw [Fx x xS xy] at G
    exact G.extend (L z zS).le ry

theorem tail_source_index_divisible_by_ternary_limit {R : Rows}
    (hR : presents (·≤2) false R) {x y z u : O} (X : x<coreBound)
    (T : Tail4 R x y z u) : phiOmega00 ∣ idxBelow x := by
  have P (n : Nat) : sec (n+1) 0 ∣ idxBelow x :=
    sec_dvd_idxBelow_Q hR X (tail_has_all_fans_at_same_target hR T (n+1))
  have E (n : Nat) : (ω:O)^sec (n+1) 0=sec (n+1) 0 :=
    DotWilkenBridgePolyDerivative.positive_section_epsilon n 0
  rw [←RnTernaryVeblen.omega0_opow_phiOmega00]
  apply opow_dvd_of_forall_lt
  intro b B
  obtain ⟨i,I⟩ := Ordinal.lt_iSup_iff.1 (sup_positive_sections_exact.symm ▸ B)
  have K : (ω:O)^sec (i+1) 0 ∣ idxBelow x := by rw [E i]; exact P i
  exact (opow_dvd_opow_of_le (Order.add_one_le_of_lt I)).trans K

/-- The rank comes with cofinal realization below the original source,
not just an ordinal divisibility check. -/
theorem tail_cofinal_old_terms_at_source {R : Rows}
    (hR : presents (·≤2) false R) {x y z u : O} (T : Tail4 R x y z u) :
    ∀ b<phiOmega00, ∃ s : TTm, b≤val s ∧ ∀ w<x, ∃ e<x, Cov R s w e := by
  intro b B
  obtain ⟨i,I⟩ := Ordinal.lt_iSup_iff.1 (sup_positive_sections_exact.symm ▸ B)
  have N : PatBase R (i+1) .nil 0 x y := tail_has_all_fans_at_same_target hR T (i+1)
  have V : RnTernaryVeblen.tveb (i+1) (lvlOrd (i+1) .nil 0) 0=sec (i+1) 0 := by
    simp [lvlOrd,val,RnTernaryVeblen.tveb,veblenWith_zero]
  exact patBase_cofinal_c hR N (I.trans_eq V.symm)


#print axioms tail_has_all_fans_at_same_target
#print axioms tail_source_index_divisible_by_ternary_limit
#print axioms tail_cofinal_old_terms_at_source
end LogicUnity.CrossRepo.DotWilkenBridgeTailIntrinsicRank
