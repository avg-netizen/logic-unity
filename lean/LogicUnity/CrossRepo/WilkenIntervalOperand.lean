import LogicUnity.CrossRepo.WilkenIntervalPolynomial

/-!
# The shift of the last operand at arbitrary finite arity
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad V_normal V_pos V_single base_fixes coord_le)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open WilkenBridgeFiniteArityVeblenMu
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenLocation (ExactWall Agreement)
open DotWilkenHeight (towerID)

noncomputable section
set_option maxHeartbeats 1700000

abbrev value := V ((ω : O) ^ ·)

variable {l : List O} {t : O}

theorem value_normal (l : List O) : IsNormal (value l) :=
  V_normal (isNormal_opow one_lt_omega0) (by simp) l

theorem poly_limit (E : IsEps (value l t)) (H : value l t < Ω)
    (L : IsSuccLimit t) (p : t < value l t) :
    theta stdΩ 2 0 (poly l t) = value l t := by
  have B : ∀ c ∈ l, c < value l t := fun _ m =>
    (coord_le (isNormal_opow one_lt_omega0) (by simp) 0 m).trans_lt
      ((value_normal l).strictMono L.pos)
  refine poly_exact_of_earlier E H B p ?_
  intro y g
  have W := (value_normal l).strictMono (L.add_one_lt g)
  exact (theta_poly_le_V_succ (fun c m => (B c m).trans H)
    (g.trans (p.trans H)) (W.trans H)).trans_lt W

/-- A proper value comes from the current final operand or its
immediate predecessor. If that predecessor is a nonzero limit,
the shift is possible only at a fixed point. -/
theorem poly_operand (E : ∀ x, IsEps (value l x)) (H : value l t < Ω)
    (B : ∀ c ∈ l, c < value l t) (p : t < value l t) :
    ∃ u, theta stdΩ 2 0 (poly l u) = value l t ∧
      (u = t ∨ (t = u+1 ∧ (IsSuccLimit u → value l u = u))) := by
  by_cases V : ∀ y < t, theta stdΩ 2 0 (poly l y) < value l t
  · exact ⟨t,poly_exact_of_earlier (E _) H B p V,.inl rfl⟩
  push Not at V
  obtain ⟨u,g,U⟩ := V
  have K := Order.add_one_le_of_lt g
  have J := (value_normal l).monotone K
  have Z := theta_poly_le_V_succ (fun c m => (B c m).trans H)
    (g.trans (p.trans H)) (J.trans_lt H)
  have e := (Z.trans J).antisymm U
  refine ⟨u,e,.inr ⟨((value_normal l).strictMono.injective (J.antisymm (U.trans Z))).symm,?_⟩⟩
  intro L
  have s := (value_normal l).strictMono g
  rcases ((value_normal l).strictMono.id_le u).eq_or_lt with F|F
  · exact F.symm
  exact (s.ne ((poly_limit (E _) (s.trans H) L F).symm.trans e)).elim

#print axioms value_normal
#print axioms poly_limit
#print axioms poly_operand

end
end LogicUnity.CrossRepo.WilkenInterval
