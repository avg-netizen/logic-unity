import LogicUnity.CrossRepo.Wilken2021W59ExactEpsilonOmegaComponent
import LogicUnity.CrossRepo.RnCarlsonRecurrence
import LogicUnity.CrossRepo.RnSigmaExactUnconditional

namespace LogicUnity.CrossRepo.Wilken2021W60CarlsonEpsilonOmegaIndex
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex_lt_answer valueIndex)
open LogicUnity.CrossRepo.RnIndexOmegaOmega (epsilon_omega_omega_lt_canonicalAnswer)
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (canonicalAnswer_two_le_coreBound)
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness (reach_closed_block)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (kappaVal_rowOne_double_iff_epsilon)
open LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof (X Y)
open LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange (bigE)
open LogicUnity.CrossRepo.Wilken2021W59ExactEpsilonOmegaComponent

noncomputable section

variable {R : Rows}

private theorem omega_lt_omega_pow : (ω : Ord) < ω ^ ω := by
  conv_lhs => rw [← opow_one ω]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0

private theorem E_answer : bigE < canonicalAnswer 2 :=
  ((veblen_right_strictMono 1) omega_lt_omega_pow).trans epsilon_omega_omega_lt_canonicalAnswer

private theorem finiteE_lt (n : ℕ) : ε_ (n:Ord)< bigE :=
  (veblen_right_strictMono 1) (natCast_lt_omega0 n)

private theorem exists_kappa_of_lh (hR : presents (· ≤ 2) false R) {u H : Ord}
    (min : Min1 (R 1) u) (reach : IsLh (R 1) u H) (core : H< coreBound) :
    ∃ α < canonicalAnswer 2, kappaVal R α=u ∧ lhVal α=H := by
  let v : canonicalRange 2 := ⟨H, (mem_canonicalRange_iff hR).2
    ⟨core,wall_of_isLh (laws hR) min reach⟩⟩
  have idx := valueIndex_lt_answer v
  have endH : lhVal (valueIndex v)=H := lhVal_valueIndex v
  exact ⟨valueIndex v,idx,by
    rw [kappaVal_eq_root_lhVal R idx,endH,root_eq_of_isLh (laws hR) min reach],endH⟩

private theorem finite_eps_kappa_has_epsilon_index (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∃ α < canonicalAnswer 2, kappaVal R α=ε_ ((n+1:ℕ):Ord) ∧ ω^α=α := by
  let e : Ord := ε_ ((n+1:ℕ):Ord)
  have low : e< bigE := finiteE_lt (n+1)
  have eX : e≤ X bigE := low.le.trans (Ordinal.le_mul_left _ omega0_pos)
  have ow := openWall_eps_nat hR n
  obtain ⟨H,reach⟩ := (exists_lh_iff_boundedReach hR).2
    ⟨Y bigE+1+1,((eX.trans le_self_add).trans le_self_add).trans_lt (lt_add_one _),
      native_no_next_successor hR eX⟩
  have HC : H< coreBound := by
    refine (lt_of_not_ge (fun h => eps_omega_openWall hR _ low _ h reach.1)).trans ?_
    exact E_answer.trans_le canonicalAnswer_two_le_coreBound
  obtain ⟨α,hα,hκ,_⟩ := exists_kappa_of_lh hR (fun u hu => ow u hu e le_rfl) reach HC
  have α0 : 0<α := by
    by_contra! z
    have eq : α=0 := le_antisymm z zero_le
    rw [eq,kappaVal_zero hR] at hκ
    exact (Ordinal.epsilon_pos _).ne' hκ.symm
  have roots := roots_eps_nat hR (n+1)
  have hdouble : R 1 e (e+e) :=
    reach_closed_block hR roots.lim roots.pos (fun c hc =>
      by simpa only [Nat.cast_one,mul_one] using roots.blk 1 le_rfl c hc)
  exact ⟨α,hα,hκ,(kappaVal_rowOne_double_iff_epsilon hR α0 hα).1 (by simpa only [hκ] using hdouble)⟩

private theorem epsilon_above {a x : Ord} (lt : ε_ a < x) (fx : ω^x=x) :
    ε_ (a+1)≤ x := by
  have mem : x∈Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    rw [Order.lt_one_iff.mp hb,veblen_zero_apply,fx]
  obtain ⟨b,rfl⟩ := mem
  exact (veblen_right_strictMono 1).monotone
    (Order.add_one_le_of_lt ((veblen_right_strictMono 1).lt_iff_lt.1 lt))

theorem kappaVal_epsilon_fin (hR : presents (· ≤ 2) false R) (n : ℕ) :
    kappaVal R (ε_ (n:Ord))=ε_ (n:Ord) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using kappaVal_eps0 hR
  | succ n ih =>
    obtain ⟨α,hα,hκ,fx⟩ := finite_eps_kappa_has_epsilon_index hR n
    have below : ε_ (n:Ord)<α := by
      by_contra! hn
      have hle : kappaVal R α≤ kappaVal R (ε_ (n:Ord)) := by
        rcases hn.eq_or_lt with e|l
        · rw [e]
        · exact (kappaVal_strictMono hR l ((finiteE_lt n).trans E_answer)).le
      rw [hκ,ih] at hle
      exact ((veblen_right_strictMono 1) (by exact_mod_cast Nat.lt_succ_self n)).not_ge hle
    have low := epsilon_above below fx
    have up : α≤ε_ ((n+1:ℕ):Ord) := (le_kappaVal hR hα).trans_eq hκ
    have he : α=ε_ ((n+1:ℕ):Ord) := le_antisymm up (by simpa only [Nat.cast_succ] using low)
    rw [← he]; exact hκ.trans he.symm

private theorem E_roof_core : Y bigE+1< coreBound := by
  let F : Ord := ε_ (ω^ω)
  have eF : bigE< F := (veblen_right_strictMono 1) omega_lt_omega_pow
  have oF : ω< F := omega0_lt_epsilon _
  have M : IsPrincipal (·*·) F :=
    (LogicUnity.CrossRepo.Wilken2021.epsMult₁₉ (omega0_opow_epsilon _)).1
  have A := eps_principal (ω^ω)
  exact (A (A (M eF oF) eF) (one_lt_omega0.trans oF)).trans
    (epsilon_omega_omega_lt_canonicalAnswer.trans_le canonicalAnswer_two_le_coreBound)

theorem epsOmega_native_index (hR : presents (· ≤ 2) false R) :
    kappaVal R bigE=bigE ∧ lhVal bigE=Y bigE+1 ∧ IsKappaIndex (R 1) bigE bigE := by
  have min : Min1 (R 1) bigE := fun u hu => eps_omega_openWall hR u hu _ le_rfl
  have vv := (exact_last_reaches hR).1
  have ll : IsLh (R 1) bigE (Y bigE+1) :=
    ⟨(vv _).2 ⟨(Ordinal.le_mul_left _ omega0_pos).trans (le_self_add.trans le_self_add),le_rfl⟩,
      fun _ h => ((vv _).1 h).2⟩
  obtain ⟨α,hα,hκ,hH⟩ := exists_kappa_of_lh hR min ll E_roof_core
  have up : α≤ bigE := (le_kappaVal hR hα).trans_eq hκ
  have lo : bigE≤α := by
    by_contra! lt
    obtain ⟨n,hn⟩ := lt_eps_omega_iff lt
    have q := kappaVal_strictMono hR hn ((finiteE_lt (n+1)).trans E_answer)
    rw [hκ,kappaVal_epsilon_fin hR (n+1)] at q
    exact (finiteE_lt (n+1)).not_gt q
  have eq : α=bigE := le_antisymm up lo
  have S := (kappaVal_spec hR hα).2.2
  rw [hκ,eq] at S
  rw [eq] at hκ hH
  exact ⟨hκ,hH,S⟩

theorem finite_eps_native_indices (hR : presents (· ≤ 2) false R) (n : ℕ) :
    IsKappaIndex (R 1) (ε_ (n:Ord)) (ε_ (n:Ord)) := by
  have s := (kappaVal_spec hR ((finiteE_lt n).trans E_answer)).2.2
  rwa [kappaVal_epsilon_fin hR n] at s

open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnEncoderUnitForest (HasValueU hasValueU_iff)
open LogicUnity.CrossRepo.RnEncoderFamilies (src1)

def omegaWallValue (hR : presents (· ≤ 2) false R) : canonicalRange 2 :=
  ⟨Y bigE+1,by rw [← (epsOmega_native_index hR).2.1]; exact lhVal_mem E_answer⟩

theorem epsilonOmega_wall_index (hR : presents (· ≤ 2) false R) :
    valueIndex (omegaWallValue hR)=bigE := by
  have em : (omegaWallValue hR).1 = lhVal bigE := (epsOmega_native_index hR).2.1.symm
  have es : omegaWallValue hR = ⟨lhVal bigE,lhVal_mem E_answer⟩ := Subtype.ext em
  rw [es]
  exact valueIndex_lhVal E_answer

theorem src1_value_is_wilken_wall (hR : presents (· ≤ 2) false R) :
    HasValueU 2 src1 (omegaWallValue hR) := by
  rw [hasValueU_iff,epsilonOmega_wall_index]
  exact LogicUnity.CrossRepo.RnLimitIterationSource.first_limitRow_value.symm

end
end LogicUnity.CrossRepo.Wilken2021W60CarlsonEpsilonOmegaIndex

open LogicUnity.CrossRepo.Wilken2021W60CarlsonEpsilonOmegaIndex
#print axioms kappaVal_epsilon_fin
#print axioms epsOmega_native_index
#print axioms finite_eps_native_indices
#print axioms epsilonOmega_wall_index
#print axioms src1_value_is_wilken_wall
