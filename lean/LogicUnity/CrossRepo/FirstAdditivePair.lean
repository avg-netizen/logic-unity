import LogicUnity.CrossRepo.LevelCore
import Proofs.N61.PureThirdSourceInterval
import Proofs.N61.CarlsonAdditiveCoreBridge

/-! The first target of a proper additive second-row edge is the
exact ceiling of the one-row calculation. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {a b : O}

theorem iv6_iff_least_unbounded (a : O) :
    iv6 a ↔ IsLeast (unboundedRowOne (canon (· ≤ 1) true)) a := by
  have hm : IsLeast (allEpsLevels Q) epsilonIntersectionMin :=
    (iv6_intersection_min hQ le_rfl).choose_spec
  rw [iv6_exact_remaining,←iv6_all_levels_eq_unbounded hQ]
  exact ⟨fun e=>e.symm ▸ hm,fun h=>h.unique hm⟩

theorem iv6_iff_strict_unbounded {C : StrictCarlson} (hC : CarlsonStrictLaw C) (a : O) :
    iv6 a ↔ IsLeast {x | ∀ y > x, C x y} a := by
  rw [iv6_iff_carlson_hierarchy hC]
  have U := iv6_all_levels_eq_unbounded (strictCarlsonRows_presents hC)
  simp only [allEpsLevels,level_eq_carlsonLevel] at U
  rw [U]
  have E : unboundedRowOne (strictCarlsonRows C) = {x | ∀ y > x, C x y} := by
    ext x
    constructor
    · intro h y xy
      exact (show x=y ∨ C x y from h y xy.le).resolve_left xy.ne
    · intro h y xy
      exact (show x=y ∨ C x y from xy.eq_or_lt.imp_right (h y))
  rw [E]

private theorem noEarlier (hR : presents (· ≤ 2) true R) (ab : R 1 a b)
    (none : ∀ x y, x < y → R 2 x y → a ≤ x) :
    ∀ x y, x < y → R 2 x y → b ≤ y := by
  intro x y xy edge
  by_contra! yb
  obtain ⟨g,B,_,L,H,_⟩ := ((rowOne_iff_finiteCopy hR (by decide) a b).mp ab).2 {x,y}
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact xy.trans yb
      · exact (Finset.mem_singleton.mp hz).symm ▸ yb)
  have lt := lt_of_not_ge ((L y (by simp) x (by simp)).not.mp xy.not_ge)
  exact (B x (by simp)).not_ge (none _ _ lt ((H 2 le_rfl x (by simp) y (by simp)).mp edge))

theorem first_additive_pair (hR : presents (· ≤ 2) true R) :
    ∃ a b, FirstStrictPair R 2 a b := by
  obtain ⟨u,_,v,_,_,uv,e⟩ := signed_core_strict_above hR (by decide : 0<2) le_rfl
    (anchor_mem_signed_core (anchor_zero _ _))
  obtain ⟨a,⟨b,ab,edge⟩,least⟩ := wellFounded_lt.has_min {x : O | ∃ y, x<y ∧ R 2 x y}
    ⟨u,v,uv,e⟩
  have L : ∀ x y, x<y → R 2 x y → a≤x :=
    fun x y xy e => le_of_not_gt (least x ⟨y,xy,e⟩)
  obtain ⟨t,⟨at',et⟩,_⟩ := wellFounded_lt.has_min {y : O | a<y ∧ R 2 a y} ⟨b,ab,edge⟩
  have U := noEarlier hR (presented_row_down hR (by decide) le_rfl (by decide) et) L
  exact ⟨a,t,at',et,fun x y xy e=>⟨L x y xy e,U x y xy e⟩⟩

theorem first_additive_pair_core (P : FirstStrictPair R 2 a b) :
    a ∈ sourceCore 2 true R ∧ b ∈ sourceCore 2 true R := by
  obtain ⟨g,cp,_⟩ := signed_core_copy R 2 {a,b}
  have L := P.2.2 _ _ (cp.mono (by simp) (by simp) P.1)
    ((cp.row 2 le_rfl a (by simp) b (by simp)).mp P.2.1)
  exact ⟨(cp.down a (by simp)).antisymm L.1 ▸ cp.mem a (by simp),
    (cp.down b (by simp)).antisymm L.2 ▸ cp.mem b (by simp)⟩

/-- Below the target, the extra predicate only records equality.
Induct on the target to transport signed finite copies both ways. -/
theorem additive_agreement_to_target (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) (y : O) (yb : y≤b) (x : O) :
    R 1 x y ↔ canon (· ≤ 1) true 1 x y := by
  induction y using WellFoundedLT.induction generalizing x with
  | ind y ih =>
    change R 1 x y ↔ Q 1 x y
    rw [rowOne_iff_finiteCopy hR (by decide),rowOne_iff_finiteCopy hQ le_rfl]
    apply and_congr_right
    intro xy
    have low (j : ℕ) (j1 : j ≤ 1) (u v : O) (vy : v < y) : R j u v ↔ Q j u v := by
      interval_cases j
      · exact (hR.1 _ _).trans (hQ.1 _ _).symm
      · exact ih v vy (vy.le.trans yb) u
    have high (u v : O) (vy : v < y) : R 2 u v ↔ u=v := by
      refine ⟨fun e=>?_,fun eq=>eq ▸ row_reflexive hR (by decide : 0 < 2) le_rfl _⟩
      exact (presented_row_le hR le_rfl e).eq_or_lt.resolve_right
        (fun lt=>(vy.trans_le yb).not_ge (P.2.2 _ _ lt e).2)
    constructor
    · intro H F B
      obtain ⟨g,L,K,D,A,T⟩ := H F B
      refine ⟨g,L,K,D,?_,T⟩
      intro j hj u hu v hv
      exact (low j hj u v (B v hv)).symm.trans ((A j (by omega) u hu v hv).trans
        (low j hj _ _ ((L v hv).trans_le xy)))
    · intro H F B
      obtain ⟨g,L,K,D,A,T⟩ := H F B
      refine ⟨g,L,K,D,?_,T⟩
      intro j hj u hu v hv
      by_cases h : j≤1
      · exact (low j h u v (B v hv)).trans ((A j h u hu v hv).trans
          (low j h _ _ ((L v hv).trans_le xy)).symm)
      have : j=2 := by omega
      subst j
      rw [high _ _ (B v hv),high _ _ ((L v hv).trans_le xy),le_antisymm_iff,
        le_antisymm_iff,D u hu v hv,D v hv u hu]

theorem first_additive_source_in_intersection (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) : a ∈ allEpsLevels (canon (· ≤ 1) true) := by
  have inc : a ∈ incomingLimits := by
    refine ⟨(additive_higher_source_epsilon_cofinal hR (by decide)
      le_rfl le_rfl P.1 P.2.1).1,?_⟩
    intro p pa
    obtain ⟨x,xa,px,hx⟩ := strict_higher_incoming_rowOne hR (by decide)
      le_rfl le_rfl P.1 P.2.1 p pa
    exact ⟨x,xa,px,(additive_agreement_to_target hR P _ P.1.le _).mp hx⟩
  exact all_levels_limit_closed (iv6_level_limit_closed hQ) _
    (incomingLimits_iff.mp inc).1 (incomingLimits_iff.mp inc).2

/-- Global one-row sources through the first proper second-row source
all acquire exactly the same finite reach boundary in the richer language.
Conversely the entire fibre of this cap up to that source lies in J. -/
theorem first_additive_cap_iff (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) {x : O} (xa : x≤a) :
    RowOneExactCap R x b ↔ x ∈ allEpsLevels (canon (· ≤ 1) true) := by
  have E := iv6_all_levels_eq_unbounded hQ
  have A := first_additive_source_in_intersection hR P
  change a ∈ allEpsLevels Q at A
  change RowOneExactCap R x b ↔ x ∈ allEpsLevels Q
  rw [E] at A ⊢
  constructor
  · intro cap y xy
    have xa' : Q 1 x a := (additive_agreement_to_target hR P a P.1.le x).mp
      ((cap.2 a xa).mpr P.1.le)
    rcases le_total y a with ya|ay
    · exact rowOne_between hQ le_rfl xy ya xa'
    · exact rowOne_transitive hQ le_rfl xa' (A y ay)
  · intro hx
    refine ⟨xa.trans P.1.le,fun y xy=>⟨fun h=>?_,fun yb=>
      (additive_agreement_to_target hR P y yb x).mpr (hx y xy)⟩⟩
    exact noEarlier hR h (fun u v uv e=>xa.trans (P.2.2 u v uv e).1) a b P.1 P.2.1

theorem first_additive_target_bounds (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    firstIncomingLimit ≤ a ∧ b < additiveOrderTwoReach ∧
      RowOneExactCap R epsilonIntersectionMin b ∧ RowOneExactCap R firstIncomingLimit b := by
  have L := firstIncomingLimit_le_higher hR (by decide) (a:=a) ⟨2,le_rfl,le_rfl,b,P.1,P.2.1⟩
  have ub : additiveOrderTwoReach ∈ unboundedRowOne R := by
    obtain ⟨z,hz⟩ := additive_unbounded_has_least hR
    exact additiveOrderTwoReach_eq_any hR hz ▸ hz.1
  have upper : b < additiveOrderTwoReach := by
    by_contra! h
    have hit := ub (succ b) (h.trans (le_succ _))
    obtain ⟨g,B,_,D,H,_⟩ := ((rowOne_iff_finiteCopy hR (by decide) _ _).mp hit).2 {a,b}
      (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact P.1.trans (lt_succ _)
        · exact (Finset.mem_singleton.mp hz).symm ▸ lt_succ b)
    have lt := lt_of_not_ge ((D b (by simp) a (by simp)).not.mp P.1.not_ge)
    exact ((B b (by simp)).trans_le h).not_ge
      (P.2.2 _ _ lt ((H 2 le_rfl a (by simp) b (by simp)).mp P.2.1)).2
  refine ⟨L,upper,(first_additive_cap_iff hR P (intersection_lt_firstIncomingLimit.le.trans L)).mpr ?_,
    (first_additive_cap_iff hR P L).mpr firstIncomingLimit_mem⟩
  exact (iv6_intersection_min hQ le_rfl).choose_spec.1
end LogicUnity.CrossRepo
