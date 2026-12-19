import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullMarkers
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitRoof

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel2)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeTernaryLimitRoof
noncomputable section
set_option maxHeartbeats 1400000

def idx (a : O) : O := (ω:O)^(a*ω)
def offset (a r : O) : O := a*(a*ω+1)+r
def crest (R : Rows) (a : O) : O := nuVal R a (idx a)+offset a 0
def Room (R : Rows) (a r : O) : Prop := r<a ∧ nuVal R a (idx a)+offset a r≤lhVal a

theorem idx_power {a : O} (E : (ω:O)^a=a) : idx a=a^ω := by rw [idx,opow_mul,E]

theorem offset_lt_next {a r : O} (E : (ω:O)^a=a) (rA : r<a) :
    offset a r<nextEps a := by
  have ac := lt_nextEps a
  have cE := nextEps_isEps a
  have wc : (ω:O)<nextEps a := (omega0_le_of_opow_self E).trans_lt ac
  have c1 := (admissible_epsilon cE).1
  exact (principal_of_eps cE) ((epsMult₁₉ cE).1 ac
    ((principal_of_eps cE) ((epsMult₁₉ cE).1 ac wc) c1)) (rA.trans ac)

theorem offset_linked {a b r : O} (S : Setup a b b) (rB : r<b) :
    Linked a b b (offset a r) (offset b r) := by
  have B1 := (admissible_epsilon S.B).1
  have M : Linked a b b a b := linked_mark
  have K := linked_add S M (linked_const B1)
  have G := linked_add S M K
  have P (c : O) (E : (ω:O)^c=c) : (ω:O)^(c+(c+1))=c*(c*ω) := by
    rw [opow_add,opow_add_one,E]
  have T := linked_opow S G
  rw [P a S.A,P b S.B] at T
  have W := linked_add S (linked_add S T M) (linked_const rB)
  simpa only [offset,mul_add_one] using W

theorem room_point_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a r x : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : idx a≤muVal R a) (S : Room R a r) (X : x≤offset a r) :
    nuVal R a (idx a)+x∈blockJBar R a (idx a) := by
  unfold blockJBar
  by_cases ht : idx a<muVal R a
  · rw [if_pos ht]
    have ap := (admissible_epsilon E).1.pos
    have C := powerCap_cycle_limit_exact hR aA E ht
    have I : powerWidthIdx R a (a*ω)=a*ω+2 := mul_left_cancel₀ ap.ne' C
    have Y := nuWidth_endpoint hR aA E ht
    dsimp only [idx] at Y
    rw [←powerWidthIdx_mul hR aA E ht,I,K] at Y
    have Q : offset a r<a*(a*ω+2) := by
      change a*(a*ω+1)+r<a*(a*ω+2)
      calc
        _ < a*(a*ω+1)+a := (add_lt_add_iff_left _).2 S.1
        _ = _ := by rw [←mul_add_one,add_assoc,one_add_one_eq_two]
    exact ⟨le_self_add,((add_lt_add_iff_left _).2 (X.trans_lt Q)).trans_eq Y⟩
  · rw [if_neg ht]
    exact ⟨le_self_add,((add_le_add_iff_left _).2 X).trans S.2⟩

theorem room_of_one {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : idx a≤muVal R a) : Room R a 1 := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  refine ⟨a1,?_⟩
  rcases H.lt_or_eq with nt|term
  · have C := (first_cycle_limit_strict_gate hR aA E H).1 nt
    have Z : offset a 1≤a*(a*ω+2) := by
      change a*(a*ω+1)+1≤a*(a*ω+2)
      calc
        _ ≤ a*(a*ω+1)+a := (add_le_add_iff_left _).2 a1.le
        _ = _ := by
          rw [←mul_add_one,add_assoc,one_add_one_eq_two]
    change nuVal R a (idx a)+kappaVal R a*(a*ω+2)≤lhVal a at C
    rw [K] at C
    exact ((add_le_add_iff_left _).2 Z).trans C
  · have J := (terminalCap_cycle_limit_exact_bounds hR aA E term).1
    let v := nuVal R a (idx a)
    have V := (nuVal_mem_nuSet hR a1 aA ai H).1.2
    have W := (chart_adjunction hR aA E V).2 J
    have U : liftChart R a v (offset a 1)=v+offset a 1 := by
      change liftChart R a v (a*(a*ω+1)+1)=v+(a*(a*ω+1)+1)
      rw [lift_mul_add (t:=1) a1,kappaVal_one hR,K,add_assoc]
    exact U ▸ W

theorem room_strict_if_all {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : idx a≤muVal R a) (L : ∀ r<a, Room R a r) : idx a<muVal R a := by
  have a1 := (admissible_epsilon E).1
  have alim := isSuccLimit_omega0_opow a1.pos
  have lim : IsSuccLimit a := E ▸ alim
  let v := nuVal R a (idx a)
  have W : v+a*(a*ω+2)≤lhVal a := by
    rw [show a*ω+2=(a*ω+1)+1 by rw [add_assoc,one_add_one_eq_two],mul_add_one,←add_assoc]
    rw [(Ordinal.isNormal_add_right (v+a*(a*ω+1))).apply_of_isSuccLimit lim]
    exact Ordinal.iSup_le fun q=>by simpa only [offset,add_assoc] using (L q.1 q.2).2
  apply (first_cycle_limit_strict_gate hR aA E H).2
  change v+kappaVal R a*(a*ω+2)≤lhVal a
  rwa [K]

/-- Exact raw offset comparisons in actual ν-bars after replacing
the marked grid coordinates and keeping the real residues. -/
theorem native_bar_pair_linked {R : Rows} (hR : presents (·≤2) false R)
    {a b ξ ζ i j i' j' r s : O} (aA : a<A) (bA : b<A)
    (S : Setup a b b) (Ka : kappaVal R a=a) (Kb : kappaVal R b=b)
    (Ha : ξ≤muVal R a) (Hb : ζ≤muVal R b)
    (rB : r<b) (sB : s<b) (Ki : Linked a b b (a*i) (b*i')) (Kj : Linked a b b (a*j) (b*j'))
    (J : rel1 a (a*i) (a*j+kIndex s) ↔ rel1 b (b*i') (b*j'+kIndex s))
    (XY : a*i+r<a*j+s)
    (T : nuVal R a ξ+(a*j+s)∈blockJBar R a ξ)
    (U : nuVal R b ζ+(b*j'+s)∈blockJBar R b ζ) :
    (R 1 (nuVal R a ξ+(a*i+r)) (nuVal R a ξ+(a*j+s)) ↔
      R 1 (nuVal R b ζ+(b*i'+r)) (nuVal R b ζ+(b*j'+s))) ∧
    (R 2 (nuVal R a ξ+(a*i+r)) (nuVal R a ξ+(a*j+s)) ↔
      R 2 (nuVal R b ζ+(b*i'+r)) (nuVal R b ζ+(b*j'+s))) := by
  have rA := rB.trans_le S.KA
  have sA := sB.trans_le S.KA
  have X := linked_add S Ki (linked_const rB)
  have Y := linked_add S Kj (linked_const sB)
  have xy' := (linked_compare S X Y).1 XY
  have E := native_offset_comparison hR aA S.A Ha XY T
  have F := native_offset_comparison hR bA S.B Hb xy' U
  dsimp only at E F
  have qa (i : O) (r : O) (L : r<a) :
      (a*i+r)/a=i ∧ (a*i+r)%a=r := by
    have G := div_rem_unique L (rfl : a*i+r=a*i+r)
    exact ⟨G.1.symm,G.2.symm⟩
  have qb (i : O) (r : O) (L : r<b) :
      (b*i+r)/b=i ∧ (b*i+r)%b=r := by
    have G := div_rem_unique L (rfl : b*i+r=b*i+r)
    exact ⟨G.1.symm,G.2.symm⟩
  rw [Ka,(qa i r rA).1,(qa i r rA).2,(qa j s sA).1,(qa j s sA).2] at E
  rw [Kb,(qb i' r rB).1,(qb i' r rB).2,(qb j' s sB).1,(qb j' s sB).2] at F
  have Z := linked_eq S X (linked_const S.k0)
  have G : i=j ↔ i'=j' := by
    have c := linked_eq S Ki Kj
    exact ⟨fun e=>mul_left_cancel₀ S.k0.ne' (c.1 (congrArg (a*·) e)),fun e=>
      mul_left_cancel₀ (S.k0.trans_le S.KA).ne' (c.2 (congrArg (b*·) e))⟩
  have P := linked_row_two S Ki Kj
  rw [E.1,E.2,F.1,F.2]
  by_cases z : a*i+r=0
  · simp [z,Z.1 z]
  · simp only [z,show ¬b*i'+r=0 from fun h=>z (Z.2 h),if_false]
    by_cases n : r=0
    · simp only [n,if_pos]; exact ⟨J,and_congr_right' P⟩
    · simp only [n,if_false]; exact ⟨and_congr_left' G,and_congr_left' G⟩

#print axioms room_point_in_bar
#print axioms room_of_one
#print axioms room_strict_if_all
#print axioms native_bar_pair_linked
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom
