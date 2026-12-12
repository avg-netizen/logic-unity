import LogicUnity.CrossRepo.HigherSourceTransfer
import LogicUnity.CrossRepo.OriginalOmegaPowerBoundary

/-! Transfer the nested diagrams into simultaneous additive languages.
The comparison is local in the *base*. Competing tuples can have
unbounded partners, so they must be normalized before transfer. The
three global negative clauses use intrinsic first-row obstructions. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal
private abbrev O := Ordinal.{0}
private abbrev S := canon (· ≤ 1) true
private theorem hS : presents (· ≤ 1) true S := presents_canon _ _
private theorem minimum_spec : IsLeast (allEpsLevels S) epsilonIntersectionMin :=
  (iv6_intersection_min hS le_rfl).choose_spec
private theorem minimum_iv6 : iv6 epsilonIntersectionMin := (iv6_exact_remaining _).mpr rfl
variable {R : Rows} {A : ℕ → Prop}

private theorem finite_power_lt_eps {a e : O} (ee : (ω : O)^e=e) (ae : a<e) (i : ℕ) :
    nestedPower a i < e := by
  have h (n : ℕ) : a^n < e := by
    induction n with
    | zero => rw [pow_zero]; exact one_lt_omega0.trans (omega_lt_of_epsilon ee)
    | succ n ih => rw [pow_succ]; exact epsilon_mul_principal ee ih ae
  rw [nestedPower,opow_natCast]
  exact h _

private theorem finite_top_lt_eps {a e : O} (ee : (ω : O)^e=e) (ae : a<e) (d m x : ℕ) :
    nestedTop a (nestedPower a d) m x < e := by
  have add : IsPrincipal (·+·) e := ee ▸ isPrincipal_add_omega0_opow _
  have nat (k : ℕ) : (k:O)<e := (natCast_lt_omega0 k).trans (omega_lt_of_epsilon ee)
  have p := finite_power_lt_eps ee ae d
  cases m with
  | zero => exact add p (epsilon_mul_principal ee ae (add (one_lt_omega0.trans (omega_lt_of_epsilon ee)) (nat x)))
  | succ m => exact add (epsilon_mul_principal ee p (nat _)) (epsilon_mul_principal ee ae (nat x))

theorem finite_nested_le_intersection (d m x : ℕ) :
    finiteNestedRank d m x 0 ≤ epsilonIntersectionMin := by
  obtain ⟨ea,b,nb,hit⟩ := minimum_spec.1 1
  change (ω : O)^epsilonIntersectionMin=epsilonIntersectionMin at ea
  have eb : (ω : O)^b=b := nb.1.1
  have ab := nb.1.2
  have sq := finite_power_lt_eps eb ab 0
  rw [nestedPower,opow_natCast,show 0+2=2 by rfl,pow_two] at sq
  have gamma := mem_range_gamma.mp ((rowOne_square_iff_gamma hS ea).mp
    (rowOne_between hS le_rfl (by
      simpa only [nestedPower,opow_natCast,Nat.zero_add,pow_two] using (epsilon_lt_nestedPower ea 0).le) sq.le hit))
  apply (original_all_signed_nested_bridge hS d m x).2.1.2
  apply (presented_signed_nested_realization_iff hS le_rfl (fun _ h => h)).mpr
  refine ⟨gamma,rowOne_between hS le_rfl ?_ (finite_top_lt_eps eb ab d m x).le hit⟩
  cases m with
  | zero => exact (epsilon_lt_nestedPower ea d).le.trans le_self_add
  | succ n => exact le_trans (by
      have H := mul_le_mul_right (show (1:O) ≤ ((n+2:ℕ):O) by exact_mod_cast (show 1 ≤ n+2 by omega))
        (nestedPower epsilonIntersectionMin d)
      rw [mul_one] at H
      exact (epsilon_lt_nestedPower ea d).le.trans H) le_self_add

private theorem transfer_top (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {a : O} (ha : a ≤ epsilonIntersectionMin) (d m x : ℕ) :
    R 1 a (nestedTop a (nestedPower a d) m x) ↔ S 1 a (nestedTop a (nestedPower a d) m x) := by
  have E := (nextEpsLevel_isLeast hS epsilonIntersectionMin 0).1
  exact iv6_epsilon_conservation hR h0 h1 hS minimum_iv6
    ((finite_top_lt_eps E.1 (ha.trans_lt E.2) d m x).le.trans (Order.le_succ _)) a

theorem higher_canonical_nested (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {a : O} (ha : a ≤ epsilonIntersectionMin) (d m x : ℕ)
    (mem : a∈Set.range (finiteNestedRank d m x)) :
    SignedNestedGadgetAt (R 1) d m x a (fun i=>nestedPower a i) := by
    obtain ⟨hg,hit⟩ := (presented_signed_nested_realization_iff hS le_rfl (fun _ h=>h)).mp
      ((original_all_signed_nested_iff hS d m x).mpr mem)
    have G := presented_nested_power_realization hS le_rfl (fun _ h=>h) hg hit
    refine ⟨⟨G.positive,G.above,G.separated,?_,
      (transfer_top hR h0 h1 ha d m x).mpr hit⟩,?_,?_,?_⟩
    · intro i
      have E := (nextEpsLevel_isLeast hS epsilonIntersectionMin 0).1
      have ee : (ω : O)^(nextEpsLevel hS epsilonIntersectionMin 0)=nextEpsLevel hS epsilonIntersectionMin 0 := E.1
      have add : IsPrincipal (·+·) (nextEpsLevel hS epsilonIntersectionMin 0) :=
        ee ▸ isPrincipal_add_omega0_opow _
      have ae := ha.trans_lt E.2
      exact (iv6_epsilon_conservation hR h0 h1 hS minimum_iv6
        ((add (finite_power_lt_eps ee ae i) ae).le.trans (Order.le_succ _)) _).mpr (G.partner i)
    · exact fun i c hc h=>hc.not_ge (presented_nested_partner_ceiling hR h1 hg i h).2
    · exact fun i c hc h=>hc.ne' ((presented_nested_endpoint_row_iff hR h1 hg i _).mp h)
    · exact fun c hc h=>hc.ne' ((presented_nested_top_row_iff hR h1 hg d m x _).mp h)

/-- The entire range test below the intersection survives enriching
the language. Even the negative clauses quantify over all ordinals. -/
theorem higher_signed_nested_iff (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {a : O} (ha : a ≤ epsilonIntersectionMin) (d m x : ℕ) :
    (∃ b, SignedNestedGadgetAt (R 1) d m x a b) ↔ a∈Set.range (finiteNestedRank d m x) := by
  constructor
  · rintro ⟨b,g⟩
    obtain ⟨hg,_,hit⟩ := presented_nested_normalization hR h1 g.toNestedGadgetAt
    apply (original_all_signed_nested_iff hS d m x).mp
    exact (presented_signed_nested_realization_iff hS le_rfl (fun _ h=>h)).mpr
      ⟨hg,(transfer_top hR h0 h1 ha d m x).mp hit⟩
  · exact fun h => ⟨_,higher_canonical_nested hR h0 h1 ha d m x h⟩

/-- Unrestricted minimum, including in the language of II-6. -/
theorem higher_signed_nested_bridge (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    (d m x : ℕ) :
    let a := finiteNestedRank d m x 0
    HasRankRaw (gadgetLevelRows d (m+1) x) a ∧
    IsLeast {z : O | ∃ b, SignedNestedGadgetAt (R 1) d m x z b} a ∧
    IsLeast {b : Fin (d+1)→O | SignedNestedGadgetAt (R 1) d m x a b} (fun i=>nestedPower a i) := by
  let a := finiteNestedRank d m x 0
  have bound := finite_nested_le_intersection d m x
  obtain ⟨b,g⟩ := (higher_signed_nested_iff hR h0 h1 bound d m x).mpr ⟨0,rfl⟩
  refine ⟨(original_all_signed_nested_bridge hS d m x).1,⟨⟨b,g⟩,?_⟩,⟨?_,?_⟩⟩
  · intro z hz
    by_cases h : z ≤ epsilonIntersectionMin
    · exact (original_all_signed_nested_bridge hS d m x).2.1.2
        ((original_all_signed_nested_iff hS d m x).mpr ((higher_signed_nested_iff hR h0 h1 h d m x).mp hz))
    · exact bound.trans (le_of_not_ge h)
  · exact higher_canonical_nested hR h0 h1 bound d m x ⟨0,rfl⟩
  · exact fun y hy i => presented_nested_partner_bounds hR h1 hy.toNestedGadgetAt i

/-- Positive copies suffice to force the same least value. -/
theorem higher_nested_positive_bound (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {a : O} {d m x : ℕ} {b : Fin (d+1) → O} (g : NestedGadgetAt (R 1) d m x a b) :
    finiteNestedRank d m x 0 ≤ a := by
  by_cases ha : a ≤ epsilonIntersectionMin
  · obtain ⟨hg,_,hit⟩ := presented_nested_normalization hR h1 g
    exact (original_all_signed_nested_bridge hS d m x).2.1.2
      ((presented_signed_nested_realization_iff hS le_rfl (fun _ h=>h)).mpr
        ⟨hg,(transfer_top hR h0 h1 ha d m x).mp hit⟩)
  · exact (finite_nested_le_intersection d m x).trans (le_of_not_ge ha)

end LogicUnity.CrossRepo
