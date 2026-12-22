import LogicUnity.CrossRepo.DotWilkenDegreeExhaustRealize

namespace LogicUnity.CrossRepo.DotWilkenDegreeExhaustFirst
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open AnswerCoreFirstChainThreshold
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDetector DotWilkenDegreeExhaustRealize
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (V base_fixes V_lt_svo)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero svo_isEps)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
noncomputable section
set_option maxHeartbeats 10000000

def degreeLandmark (N : ℕ) (i : O) : O := V F (1::List.replicate (N+1) 0) i

theorem degreeLandmark_eps (N : ℕ) (i : O) : IsEps (degreeLandmark N i) :=
  base_fixes F_normal F_pos one_pos (List.replicate (N+1) 0) i

theorem degreeLandmark_lt (N : ℕ) : degreeLandmark N 0 < nativeChainIndex 1 := by
  have B : degreeLandmark N 0 < smallVeblenOrdinal := by
    apply V_lt_svo
    · intro x X
      rcases List.mem_cons.1 X with rfl|L
      · exact one_lt_of_eps svo_isEps
      · exact (List.eq_of_mem_replicate L).symm ▸ (one_lt_of_eps svo_isEps).pos
    · exact (one_lt_of_eps svo_isEps).pos
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact B.trans (HeightThetaSvo.svo_lt_bigTheta_std_two_three_zero.trans
    HeightThetaSvo.bigTheta_std_two_three_zero_lt_thetaSup)

theorem last_zero_replicate (N : ℕ) : lastNonzero (List.replicate N (0:O))=none := by
  induction N with
  | zero => rfl
  | succ N IH => rw [List.replicate_succ,lastNonzero,IH,if_pos rfl]

theorem poly_zero_replicate (a x : O) (N : ℕ) :
    polyAt a (List.replicate N (0:O)) x=x := by
  induction N with
  | zero => rfl
  | succ N IH => rw [List.replicate_succ,polyAt,mul_zero,zero_add,IH]

theorem degree_landmark_list (N : ℕ) :
    (1::List.replicate N (0:O))++[0]=1::List.replicate (N+1) (0:O) := by
  simp [List.replicate_add]

theorem degree_landmark_host {R : Rows} (hR : presents (· ≤ 2) false R)
    {i : O} (N : ℕ) (B : degreeLandmark N i ≤ nativeChainIndex 1) :
    DegreeHost N R (degreeLandmark N i) := by
  let a := degreeLandmark N i
  have E := degreeLandmark_eps N i
  have A := one_lt_of_eps E
  let cs := 1::List.replicate N (0:O)
  have C : ∀ c∈cs,c < a := by
    intro c L
    rcases List.mem_cons.1 L with rfl|D
    · exact A
    · exact (List.eq_of_mem_replicate D).symm ▸ A.pos
  have G : lastNonzero cs=some 1 := by
    rw [show cs=1::List.replicate N (0:O) from rfl,lastNonzero,last_zero_replicate,if_neg one_ne_zero]
  have P : V F (cs++[0]) i=a := congrArg (fun l=>V F l i) (degree_landmark_list N)
  have L := native_finite_arity_veblen_lower hR cs 0 i (c:=1) G
    (fun c D=> (C c D).trans_eq P.symm) (A.pos.trans_eq P.symm) (P.trans_le B)
  rw [P] at L
  have U : polyAt a cs 0=degreeFactor a (N+1) := by
    rw [show cs=1::List.replicate N (0:O) from rfl,polyAt,List.length_replicate,mul_one,
      poly_zero_replicate,add_zero,degreeFactor,Nat.cast_succ,opow_mul,E]
  have NL : ¬IsSuccLimit (1:O) := fun T=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit T)
  change (ω:O)^(polyAt a cs (limPart 0)+(if (0:O) < ω ∧ ¬IsSuccLimit (1:O) then 1 else 0)+0%ω) ≤ muVal R a at L
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero,U] at L
  exact ⟨B,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans L⟩

def firstDegreeHost (N : ℕ) (R : Rows) : O := sInf {a | DegreeHost N R a}

theorem first_degree_is_least {R : Rows} (hR : presents (· ≤ 2) false R) (N : ℕ) :
    IsLeast {a | DegreeHost N R a} (firstDegreeHost N R) :=
  isLeast_csInf ⟨_,degree_landmark_host hR N (degreeLandmark_lt N).le⟩

theorem first_degree_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} (NB : 2 ≤ N) :
    let a := firstDegreeHost N R
    a ≤ degreeLandmark N 0 ∧ muVal R a=degreeQ a N ∧ lhVal a=degreePeak R a N := by
  have L := first_degree_is_least hR N
  exact ⟨L.2 (degree_landmark_host hR N (degreeLandmark_lt N).le),
    exact_at_first_degree_host hR NB L.1 (fun b B H=>B.not_ge (L.2 H))⟩

#print axioms degree_landmark_host
#print axioms first_degree_exact
end
end LogicUnity.CrossRepo.DotWilkenDegreeExhaustFirst
