import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCharts

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonTowerEnvelope
open Ordinal Order
open scoped Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullArithmetic
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
noncomputable section

def tower (a : O) : ℕ → O
  | 0 => a+1
  | n+1 => (ω:O)^tower a n

theorem tower_strict {a : O} (A : (ω:O)^a=a) : StrictMono (tower a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    change a+1<(ω:O)^(a+1)
    rw [opow_add_one,A]
    have a1 := (DotAnswerCoreWall.admissible_epsilon A).1
    have H : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left a).2 a1
    exact H.trans (mul_lt_mul_of_pos_left (natCast_lt_omega0 2) a1.pos)
  | succ n IH => exact (isNormal_opow one_lt_omega0).strictMono IH

theorem tower_below_next {a : O} (n : Nat) : tower a n < nextEps a := by
  induction n with
  | zero =>
    exact Wilken2021.principal_of_eps (nextEps_isEps a) (lt_nextEps a)
      (DotAnswerCoreWall.admissible_epsilon (nextEps_isEps a)).1
  | succ n IH => exact ((isNormal_opow one_lt_omega0).strictMono IH).trans_eq (nextEps_isEps a)

theorem code_has_uniform_tower_depth {a k : O} {t : Code} (T : Fits a k t) :
    ∃ n : ℕ, ∀ b, (ω:O)^b=b → (ω:O)^a=a → 0<k → k≤a → k≤b → atBase b t<tower b n := by
  induction T with
  | low X =>
    exact ⟨0,fun b _ _ _ _ K=>(X.trans_le K).trans (lt_add_one b)⟩
  | mark =>
    exact ⟨0,fun b _ _ _ _ _=>lt_add_one b⟩
  | @cons l r L R H N IL IR =>
    obtain ⟨m,M⟩ := IL
    obtain ⟨n,N'⟩ := IR
    refine ⟨max m n + 1,?_⟩
    intro b B A K0 KA KB
    have D := (tower_strict B).monotone
    have H1 := (M b B A K0 KA KB).trans_le (D (le_max_left m n))
    have H2 := (N' b B A K0 KA KB).trans_le (D (le_max_right m n))
    change (ω:O)^atBase b l+atBase b r < (ω:O)^tower b (max m n)
    exact isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono H1)
      (H2.trans ((tower_strict B) (Nat.lt_succ_self _)))

theorem polynomial_anchor_gap {a : O} (A : (ω:O)^a=a) (n : Nat) :
    a^(n:O) < tower a 3 := by
  have a1 := (DotAnswerCoreWall.admissible_epsilon A).1
  have Q : tower a 2=a^ω := by
    change (ω:O)^((ω:O)^(a+1))=a^ω
    rw [opow_add_one,A,opow_mul,A]
  exact ((isNormal_opow a1).strictMono (natCast_lt_omega0 n) |>.trans_eq Q.symm).trans
    ((tower_strict A) (by decide : 2<3))

/-- The known finite-degree donor estimates cannot, even with
donor-dependent unbounded degrees, supply the first missing tower
coordinate by marked substitution. -/
theorem finite_polynomial_donor_misses_tower_three {a b : O} (A : (ω:O)^a=a) (B : (ω:O)^b=b)
    (Ba : b≤a) {mu : O} (H : mu≤b^ω) :
    ∃ x x', x<nextEps a ∧ Linked a b b x x' ∧ mu<x' := by
  let S : Setup a b b := ⟨A,B,B,Ba,le_rfl⟩
  have a1 := (DotAnswerCoreWall.admissible_epsilon A).1
  have b1 := (DotAnswerCoreWall.admissible_epsilon B).1
  have C : Linked a b b (a+1) (b+1) := linked_add S linked_mark (linked_const b1)
  have D : Linked a b b (tower a 3) (tower b 3) :=
    linked_opow S (linked_opow S (linked_opow S C))
  have Q : tower b 2=b^ω := by
    change (ω:O)^((ω:O)^(b+1))=b^ω
    rw [opow_add_one,B,opow_mul,B]
  exact ⟨tower a 3,tower b 3,tower_below_next 3,D,
    (H.trans_eq Q.symm).trans_lt ((tower_strict B) (by decide : 2<3))⟩

#print axioms code_has_uniform_tower_depth
#print axioms finite_polynomial_donor_misses_tower_three
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonTowerEnvelope
