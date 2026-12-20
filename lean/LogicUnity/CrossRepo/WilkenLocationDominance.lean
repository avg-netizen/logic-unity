import LogicUnity.CrossRepo.WilkenLocationMu

/-!
# Lower bounds on every branch, including fixed positions

The least coefficient that fails to fix the carrier supplies the exact
repaired cap. This works whenever the carrier lies strictly below the
value at its own coefficient.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open RnTernaryVeblen
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open WilkenBridgeSecondTowerMuExact (IT_add_lt_base secOmegaSucc_lt_svo)
open private IT_Omega_mul_omega_add_Omega mod_add_of_omega_dvd limPart_add_of_omega_dvd
  omega_dvd_Omega omega_lt_epsilon omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5200000

theorem post_zero : postBranch 0 = nextG := by
  funext i
  simp only [postBranch,veblenWith_zero]

theorem post_next (δ a : O) :
    a∈Set.range (postBranch (δ+1)) ↔ postBranch δ a=a := by
  constructor
  · intro H
    exact (mem_range_veblenWith nextG_normal (lt_add_one δ).bot_lt.ne').1 H δ (lt_add_one δ)
  · intro F
    apply (mem_range_veblenWith nextG_normal (lt_add_one δ).bot_lt.ne').2
    intro q L
    rcases lt_add_one_iff.1 L |>.lt_or_eq with L|rfl
    · exact (mem_range_veblenWith nextG_normal (zero_le.trans_lt L).ne').1
        (show a∈Set.range (postBranch δ) from ⟨a,F⟩) q L
    · exact F

theorem post_down {δ γ a : O} (L : γ<δ) (H : a∈Set.range (postBranch δ)) :
    postBranch γ a=a :=
  (mem_range_veblenWith nextG_normal L.bot_lt.ne').1 H γ L

theorem section_normal : IsNormal (fun δ=>postBranch δ 0) :=
  isNormal_veblenWith_zero nextG_normal (one_lt_of_eps (nextG_eps 0)).pos

theorem proper_below {a γ : O} (G : γ<a) (B : a≤postBranch γ 0) :
    a<postBranch a 0 :=
  B.trans_lt (section_normal.strictMono G)

theorem proper_below_finite {a : O} (E : IsEps a) {n : ℕ} (B : a≤postLandmark n) :
    a<postBranch a 0 :=
  proper_below ((natCast_lt_omega0 n).trans (omega_lt_epsilon E))
    (B.trans_eq (post_eq_V _ _).symm)

theorem highest_coefficient {a δ : O} (D : δ<a) (H : a∈Set.range (postBranch δ))
    (P : a<postBranch a 0) :
    ∃ γ, δ≤γ ∧ γ<a ∧ ∃ i<a, postBranch γ i = a := by
  have E : IsEps a := by obtain ⟨i,rfl⟩ := H; exact post_eps _ _
  have A := (one_lt_of_eps E).pos
  let S := {q : O | q<a ∧ postBranch q a≠a}
  have N : S.Nonempty := by
    by_contra hn
    have R : a∈Set.range (postBranch a) := by
      apply (mem_range_veblenWith nextG_normal A.ne').2
      intro q l
      exact of_not_not (fun h=>hn ⟨q,l,h⟩)
    obtain ⟨i,I⟩ := R
    exact P.not_ge (((post_normal a).monotone zero_le).trans_eq I)
  let γ := sInf S
  have Y : IsLeast S γ := isLeast_csInf N
  have DG : δ≤γ := le_of_not_gt fun L=>Y.1.2 (post_down L H)
  have R : a∈Set.range (postBranch γ) := by
    rcases DG.lt_or_eq with L|Eq
    · apply (mem_range_veblenWith nextG_normal L.bot_lt.ne').2
      intro q l
      exact of_not_not fun h=>l.not_ge (Y.2 ⟨l.trans Y.1.1,h⟩)
    · rwa [←Eq]
  obtain ⟨i,I⟩ := R
  have U := ((post_normal γ).strictMono.id_le i).trans_eq I
  exact ⟨γ,DG,Y.1.1,i,U.lt_of_ne (fun J=>Y.1.2 (by rwa [←J] at I ⊢)),I⟩

theorem post_lower {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (B : a<nativeChainIndex 1) (D : δ<a) (H : a∈Set.range (postBranch δ))
    (P : a<postBranch a 0) : mode a δ ≤ muVal R a := by
  obtain ⟨γ,L,G,i,I,J⟩ := highest_coefficient D H P
  have Q : a<towerID 1 := B.trans_eq HeightChainUpper.host
  have A : muBase 1 a=mode a γ := by
    rw [←J] at Q I G ⊢
    exact repaired_post_branch (Q.trans (towerID_lt_W 1)) G I
  have E : IsEps a := J ▸ post_eps _ _
  exact ((mode_strict a).monotone L).trans (A.symm.trans_le (muBase_le_muVal_of_lt_BHO hR Q E))

theorem diagonal_next_lower {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<nativeChainIndex 1) (H : a∈Set.range nextG)
    (P : a<postBranch a 0) : diagonalNext a ≤ muVal R a := by
  have E : IsEps a := by obtain ⟨i,rfl⟩ := H; exact nextG_eps _
  rw [←post_zero] at H
  simpa only [mode,modeExp,if_pos omega0_pos,zero_add,diagonalNext] using
    post_lower hR B (one_lt_of_eps E).pos H P

#print axioms post_zero
#print axioms post_next
#print axioms post_down
#print axioms section_normal
#print axioms proper_below
#print axioms proper_below_finite
#print axioms highest_coefficient
#print axioms post_lower
#print axioms diagonal_next_lower
end
end LogicUnity.CrossRepo.WilkenLocation
