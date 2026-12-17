import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.RnKappaRecursion
namespace LogicUnity.CrossRepo.Wilken2021W27SemanticDepth

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson
open RnKappaRecursion RnKappaIndex
open Wilken2021
noncomputable section

abbrev O := Ordinal.{0}

def depth (rows : Rows) (ξ : O) : O := lhVal ξ - kappaVal rows ξ

theorem root_plus_depth {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ξ : O} (hξ : ξ<canonicalAnswer 2) :
    kappaVal rows ξ + depth rows ξ = lhVal ξ :=
  Ordinal.add_sub_cancel_of_le (kappaVal_le_lhVal hR hξ)

theorem depth_successor {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ξ : O} (hξ : ξ+1<canonicalAnswer 2) :
    kappaVal rows (ξ+1) = kappaVal rows ξ + depth rows ξ + 1 := by
  rw [root_plus_depth hR ((lt_add_one ξ).trans hξ),kappaVal_succ hR hξ]

theorem depth_add_right {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {γ δ : O} (g : γ<canonicalAnswer 2) (d : δ<canonicalAnswer 2) (p : 0<δ) :
    depth rows (γ+δ)=depth rows δ := by
  unfold depth
  rw [lhVal_add g d,kappaVal_add hR g d p]
  have eq := root_plus_depth hR d
  unfold depth at eq
  have z : lhVal γ + kappaVal rows δ + (lhVal δ - kappaVal rows δ) = lhVal γ + lhVal δ := by
    rw [add_assoc,eq]
  rw [← z,Ordinal.add_sub_cancel]

theorem kappa_normal_sum {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {γ δ : O} (g : γ<canonicalAnswer 2) (d : δ<canonicalAnswer 2) (p : 0<δ) :
    kappaVal rows (γ+δ)=kappaVal rows γ+depth rows γ+kappaVal rows δ := by
  rw [root_plus_depth hR g,kappaVal_add hR g d p]

theorem depth_hits_wall {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (al : α<canonicalAnswer 2) :
    IsLh (rows 1) (kappaVal rows α) (kappaVal rows α+depth rows α) := by
  rw [root_plus_depth hR al]
  exact (kappaVal_spec hR al).2.1

theorem depth_exact_edges {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} (al : α < canonicalAnswer 2) (d : O) :
    rows 1 (kappaVal rows α) (kappaVal rows α+d) ↔ d≤depth rows α := by
  rw [component_mem_iff (laws hR) (depth_hits_wall hR al)]
  exact ⟨fun h => (add_le_add_iff_left _).1 h.2,
    fun h => ⟨le_self_add,(add_le_add_iff_left _).2 h⟩⟩

theorem min1_and_row_omegaOne_iff_core {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (a : O) : (Min1 (rows 1) a ∧ rows 1 a ω₁) ↔ a=coreBound := by
  constructor
  · rintro ⟨mi,edge⟩
    have ac := (RnBeyondCore.coreBound_isGreatest_min1 hR).2 mi
    by_contra ne
    have lt := lt_of_le_of_ne ac ne
    -- Use a canonical hard wall below the core to obtain a bounded
    -- endpoint below ω₁, rather than assuming the supplied H is small.
    obtain ⟨W,wmem,aw⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound lt
    have wmem' : W∈canonicalRange 2 := by rwa [canonicalRange_two_eq]
    have wall := canonical_hardWall hR ⟨W,wmem'⟩
    have wlt : W<ω₁ := (canonical_lt_coreBound ⟨W,wmem'⟩).trans coreBound_lt_omega_one
    exact wall a aw ω₁ wlt edge
  · rintro rfl
    exact ⟨RnBeyondCore.coreBound_min1_of hR,
      RnBeyondCore.coreBound_rowOne_all hR coreBound_lt_omega_one.le⟩

theorem oneInf_core_test {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    coreBound=oneInf stdΩ ↔
      (Min1 (rows 1) (oneInf stdΩ) ∧ rows 1 (oneInf stdΩ) ω₁) := by
  rw [min1_and_row_omegaOne_iff_core hR]
  exact eq_comm

theorem oneInf_core_from_crossing {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (hi : coreBound≤oneInf stdΩ)
    (minimal : Min1 (rows 1) (oneInf stdΩ)) : coreBound=oneInf stdΩ :=
  le_antisymm hi ((RnBeyondCore.coreBound_isGreatest_min1 hR).2 minimal)

end
end LogicUnity.CrossRepo.Wilken2021W27SemanticDepth

#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.root_plus_depth
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.depth_successor
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.depth_add_right
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.kappa_normal_sum
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.depth_hits_wall
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.depth_exact_edges
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.min1_and_row_omegaOne_iff_core
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.oneInf_core_test
#print axioms LogicUnity.CrossRepo.Wilken2021W27SemanticDepth.oneInf_core_from_crossing
