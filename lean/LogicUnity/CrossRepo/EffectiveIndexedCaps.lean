import LogicUnity.CrossRepo.EffectiveEpsilonCore
import Proofs.N61.EpsilonTransfiniteReach

/-! Transfinite epsilon indices have genuine tails after the double.
The tail is a trailing Cantor exponent of the index, not a sampled
finite width and not the constant double cutoff. -/
namespace LogicUnity.CrossRepo.EffectiveIndexedCaps
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal

private abbrev O := Ordinal.{0}

noncomputable def indexedCap (i : O) : O :=
  let a := ε_ i
  if i=0 then a+a else a+a+trailingPower i

theorem exact_epsilon_index_cap {R : Rows} (hR : presents (·≤1) true R)
    (i y : O) (hi : (ε_ i)≤veblen PureCut 0)
    (short : i≠0 → trailingPower i < ε_ i) :
    R 1 (ε_ i) y ↔ (ε_ i)≤y ∧ y ≤ indexedCap i := by
  let a := ε_ i
  have pos : 0<a := Ordinal.epsilon_pos i
  have double : R 1 a (a+a) := (rowOne_double_iff hR pos).mpr (omega0_opow_epsilon i)
  have jump (h : R 1 a y) (b : O) (cap : a≤b) (toCap : R 1 a b)
      (no : ¬R 1 a (b+1)) : y≤b := by
    by_contra! above
    apply no
    have step : b+1≤y := by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt above
    exact rowOne_between hR le_rfl (cap.trans (le_self_add : b≤b+1)) step h
  by_cases zero : i=0
  · have eq : indexedCap i=a+a := if_pos zero
    rw [eq]
    have no : ¬R 1 a (a+a+1) := by
      intro hit
      obtain ⟨j,hj,_,hp⟩ := epsilon_double_finite_necessary hR le_rfl 1 pos
        (by simpa only [Nat.cast_one] using hit)
      have jEq : j=i := (isNormal_veblen 1).strictMono.injective hj
      rw [jEq,zero] at hp
      exact (lt_irrefl _ (hp Nat.one_pos))
    exact ⟨fun h=>⟨presented_row_le hR le_rfl h,jump h _ le_self_add double no⟩,
      fun ⟨a,b⟩=>rowOne_between hR le_rfl a b double⟩
  let l := trailingPower i
  have lp : l<a := short zero
  have l1 : Order.succ l<a :=
    (isSuccLimit_of_isPrincipal_add (one_lt_omega0.trans (omega0_lt_epsilon i))
      ((omega0_opow_epsilon i) ▸ isPrincipal_add_omega0_opow a)).isSuccPrelimit.succ_lt lp
  have i0 : 0 < i := pos_of_ne_zero zero
  have good : R 1 a (a+a+l) := (epsilon_double_short_iff hR l i lp hi).mpr
    ⟨(powOmega_dvd_trailingPower_iff i0 l).mpr le_rfl,fun _=>i0⟩
  have stop : ¬R 1 a (a+a+l+1) := by
    intro hit
    have forward : R 1 a (a+a+Order.succ l) := by simpa [Order.succ_eq_add_one,add_assoc] using hit
    have forced := ((epsilon_double_short_iff hR (Order.succ l) i l1 hi).mp forward).1
    exact (Order.lt_succ l).not_ge ((powOmega_dvd_trailingPower_iff i0 (Order.succ l)).mp forced)
  have eq : indexedCap i=a+a+l := if_neg zero
  rw [eq]
  exact ⟨fun h=>⟨presented_row_le hR le_rfl h,jump h _ (le_self_add.trans le_self_add) good stop⟩,
    fun ⟨low,high⟩=>rowOne_between hR le_rfl low high good⟩

theorem index_short_below_epsilon_limit {i : O}
    (below : i<EffectiveEpsilonCore.segmentTop) : i < ε_ i := by
  have inflation (x : O) : x≤ε_ x := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra! small
      exact ((isNormal_veblen 1).strictMono small).not_ge (ih _ small)
  have h := inflation i
  by_contra! fail
  have e : i=ε_ i := le_antisymm h fail
  have fp : ω^i=i := (congrArg (fun z : O=>ω^z) e).trans ((omega0_opow_epsilon i).trans e.symm)
  obtain ⟨j,hj⟩ := epsilon_in_range fp
  have jsmall : j<(ω : O) := (isNormal_veblen 1).strictMono.lt_iff_lt.mp (hj.symm ▸ below)
  have same : j=i := (isNormal_veblen 1).strictMono.injective (hj.trans e)
  exact (jsmall.trans (omega0_lt_epsilon j)).ne (same.trans hj.symm)

theorem exact_cap_for_coded_index {R : Rows} (hR : presents (·≤1) true R)
    {t : EffectiveEpsilonCore.Code} (ok : t.Valid EffectiveEpsilonCore.atomVal) (y : O) :
    let i := EffectiveEpsilonCore.eval t
    R 1 (ε_ i) y ↔ (ε_ i)≤y ∧ y ≤ indexedCap i := by
  intro i
  have below : i<EffectiveEpsilonCore.segmentTop := EffectiveEpsilonCore.eval_below_top ok
  have first : ε_ i < veblen PureCut 0 := by
    have top := below.trans_le firstEpsilonLimit_le_veblenPower
    have e : ε_ (veblen PureCut 0)=veblen PureCut 0 := by
      have hL : 1<PureCut := one_lt_omega0.trans_le (right_le_opow _ one_lt_omega0)
      exact (mem_range_veblen ((zero_lt_one.trans hL).ne')).mp
        (show veblen PureCut 0∈Set.range (veblen PureCut) from ⟨0,rfl⟩) _ hL
    exact e ▸ (isNormal_veblen 1).strictMono top
  exact exact_epsilon_index_cap hR i y first.le
    (fun nonzero=>(trailingPower_le (pos_of_ne_zero nonzero)).trans_lt (index_short_below_epsilon_limit below))

open EffectiveEpsilonCore

/-- An exact executable decision for transfinite indexed doubles
with coded offsets. Only arithmetic on the index is run. -/
def doubleRowCheck (i t : Code) : Bool :=
  if i=.zero then decide (t=.zero) else leCode t (finalExponent i)

theorem doubleRowCheck_spec {R : Rows} (hR : presents (·≤1) true R)
    {i t : Code} (hi : i.Valid atomVal) (ht : t.Valid atomVal) :
    doubleRowCheck i t=true ↔ R 1 (ε_ (eval i)) ((ε_ (eval i))+(ε_ (eval i))+eval t) := by
  let j := eval i
  let y := (ε_ j)+(ε_ j)+eval t
  have correct : R 1 (ε_ j) y ↔ (ε_ j)≤y ∧ y ≤ indexedCap j := exact_cap_for_coded_index hR hi y
  change _ ↔ R 1 (ε_ j) y
  rw [correct,and_iff_right (show (ε_ j)≤y from le_self_add.trans le_self_add)]
  change _ ↔ (ε_ j)+(ε_ j)+eval t ≤ indexedCap (eval i)
  have iZero := EpsTerm.val_zero_iff eps_atoms hi
  by_cases zero : i=.zero
  · have iz := iZero.mpr zero
    rw [doubleRowCheck,if_pos zero,decide_eq_true_eq,indexedCap,if_pos iz]
    let a := (ε_ (eval i))+(ε_ (eval i))
    change t=.zero ↔ a+eval t≤a
    constructor
    · intro z
      subst t
      change a+0≤a
      rw [add_zero]
    intro h
    apply (EpsTerm.val_zero_iff eps_atoms ht).mp
    by_contra no
    exact (lt_add_of_pos_right a (pos_of_ne_zero no)).not_ge h
  have ni : eval i≠0 := fun e=>zero (iZero.mp e)
  have trail := EpsTerm.trailingCode_spec eps_atoms i hi (pos_of_ne_zero ni)
  have trailOK : (finalExponent i).Valid atomVal := (finalExponent_eq i).symm ▸ trail.1
  have trailEq : eval i.trailingCode=trailingPower (eval i) := trail.2
  rw [doubleRowCheck,if_neg zero,leCode_eval ht trailOK,finalExponent_eq,trailEq,indexedCap,if_neg ni]
  exact ((isNormal_add_right _).strictMono.le_iff_le).symm

#print axioms doubleRowCheck_spec
#print axioms exact_epsilon_index_cap
#print axioms exact_cap_for_coded_index
end LogicUnity.CrossRepo.EffectiveIndexedCaps
