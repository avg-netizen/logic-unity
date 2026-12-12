import LogicUnity.CrossRepo.OneRowCore
import LogicUnity.CrossRepo.IntersectionScale

/-! The next-epsilon test and the doubled-partner diagram of A-R50. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
private noncomputable abbrev μ := epsilonIntersectionMin
variable {R : Rows} {A : ℕ → Prop} {n : ℕ} {a b : O}

/-- Reaching any larger epsilon forces the source to be its own epsilon
index. This identifies the first possible target without a hypothesis
on the source or a bound on the competing realization. -/
theorem howard_target_bound (hR : presents A true R) (h1 : A 1)
    (ab : a < b) (eb : (ω:O)^b=b) (hit : R 1 a b) :
    ε_ a = a ∧ ε_ (a+1) ≤ b := by
  have range := rowOne_to_epsilon_veblen_power hR h1 ab eb hit
  have lt : (1:O) < PureCut := one_lt_omega0.trans_le (right_le_opow _ one_lt_omega0)
  have fix : ε_ a = a :=
    (mem_range_veblen (zero_lt_one.trans lt).ne').mp range 1 lt
  refine ⟨fix,?_⟩
  rw [←Order.succ_eq_add_one]
  exact any_epsilon_strict_successor_lower a eb (fix.trans_lt ab)

private theorem lt_target (x : O) : x < ε_ (x+1) :=
  (lt_add_one _).trans_le (right_le_veblen _ _)

theorem howard_iff_level_one (hR : presents (· ≤ 1) true R) (x : O) :
    R 1 x (ε_ (x+1)) ↔ x ∈ level R 1 := by
  refine ⟨reach_level_raises hR 0 (lt_target x) (omega0_opow_epsilon _),?_⟩
  rintro ⟨_,b,B,H⟩
  exact rowOne_between hR le_rfl (lt_target x).le
    (howard_target_bound hR le_rfl B.1.2 B.1.1 H).2 H

/-- At each ordinary base the test is equivalent to the doubled-partner
pattern. When the pattern exists the displayed epsilon is its least partner. -/
theorem howard_iff_double (hR : presents (· ≤ 1) true R) (x : O) :
    R 1 x (ε_ (x+1)) ↔ ∃ y, x < y ∧ R 1 x (y+y) ∧ R 1 y (y+y) := by
  constructor
  · intro hit
    have edge := (rowOne_double_iff hR (Ordinal.epsilon_pos (x+1))).mpr (omega0_opow_epsilon _)
    exact ⟨_,lt_target x,rowOne_transitive hR le_rfl hit edge,edge⟩
  rintro ⟨y,xy,rx,ry⟩
  have ey := (rowOne_double_iff hR (zero_le.trans_lt xy)).mp ry
  have hit := rowOne_between hR le_rfl xy.le le_self_add rx
  exact rowOne_between hR le_rfl (lt_target _).le
    (howard_target_bound hR le_rfl xy ey hit).2 hit

/-- The least base of the reflection test. -/
noncomputable def howardThreshold : O := ⨆ k : ℕ, towerMinimum k
noncomputable def howardPartner : O := ε_ (howardThreshold + 1)

private theorem low_iff (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {y : O} (hy : y ≤ μ) (x : O) : R 1 x y ↔ Q 1 x y :=
  iv6_epsilon_conservation hR h0 h1 hQ ((iv6_exact_remaining _).mpr rfl)
    ((hy.trans (nextEpsLevel_isLeast hQ μ 0).1.2.le).trans (Order.le_succ _)) x

private theorem mem_one : howardThreshold ∈ level Q 1 := towerMinimum_sup_least.1
private theorem base_pos : 0 < howardThreshold := epsilon_pos (level_epsilon _ mem_one)
private theorem partner_eps : (ω:O)^howardPartner = howardPartner := omega0_opow_epsilon _
private theorem partner_pos : 0 < howardPartner := base_pos.trans (lt_target _)

theorem howard_partner_double_lt_core :
    howardPartner + howardPartner < canonicalCoreType 1 true := by
  rw [one_row_core_type]
  have J : μ ∈ allEpsLevels Q := (iv6_intersection_min hQ le_rfl).choose_spec.1
  have H := (howard_iff_level_one hQ _).mpr mem_one
  obtain ⟨d,dm,ad,ed⟩ := level_succ_cofinal hQ (J 1) howardThreshold towerMinimum_sup_lt_intersection
  have am : howardPartner < μ := by
    have fix := (howard_target_bound hQ le_rfl (lt_target _) partner_eps H).1
    rw [howardPartner,←Order.succ_eq_add_one]
    exact (any_epsilon_strict_successor_lower _ ed (fix.trans_lt ad)).trans_lt dm
  have ep := level_epsilon 0 (J 0)
  exact (show IsPrincipal (·+·) μ from ep ▸ isPrincipal_add_omega0_opow _) am am

private theorem double_low : howardPartner + howardPartner < μ := by
  unfold μ
  rw [←one_row_core_type]
  exact howard_partner_double_lt_core

/-- Simultaneous higher rows do not change the least base. -/
theorem howard_least (hR : presents A true R) (h0 : A 0) (h1 : A 1) :
    IsLeast {x : O | R 1 x (ε_ (x+1))} howardThreshold := by
  refine ⟨(low_iff hR h0 h1 (le_self_add.trans double_low.le) _).mpr
    ((howard_iff_level_one hQ _).mpr mem_one),?_⟩
  intro x hx
  by_contra! xa
  have low : ε_ (x+1) ≤ howardPartner :=
    (isNormal_veblen 1).monotone (add_le_add xa.le le_rfl)
  exact xa.not_ge (towerMinimum_sup_least.2 ((howard_iff_level_one hQ x).mp
    ((low_iff hR h0 h1 (low.trans (le_self_add.trans double_low.le)) x).mp hx)))

/-- The IV-6 solution passes the test, but it is strictly above even
the top coordinate of the least witness. -/
theorem howard_iv6_comparison (hR : presents (· ≤ 1) true R) {x : O} (hx : iv6 x) :
    R 1 x (ε_ (x+1)) ∧ howardThreshold < howardPartner ∧
      howardPartner < howardPartner + howardPartner ∧ howardPartner + howardPartner < x := by
  rw [(iv6_exact_remaining x).mp hx]
  exact ⟨(one_row_least_unbounded hR).1 _ (lt_target _).le,lt_target _,
    lt_add_of_pos_right _ partner_pos,double_low⟩

private theorem doubled (hR : presents A true R) (h0 : A 0) (h1 : A 1) :
    R 1 howardThreshold (howardPartner+howardPartner) ∧
    R 1 howardPartner (howardPartner+howardPartner) := by
  have H := (low_iff hR h0 h1 double_low.le _).mpr
    ((rowOne_double_iff hQ partner_pos).mpr partner_eps)
  exact ⟨rowOne_transitive hR h1 (howard_least hR h0 h1).1 H,H⟩

theorem howard_double_lower (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    (ab : a < b) (ra : R 1 a (b+b)) (rb : R 1 b (b+b)) :
    howardThreshold ≤ a ∧ howardPartner ≤ b := by
  have eb := additive_double_necessary_general hR h1 (zero_le.trans_lt ab) rb
  have hit := rowOne_between hR h1 ab.le le_self_add ra
  have lower := (howard_target_bound hR h1 ab eb hit).2
  have ha : howardThreshold ≤ a :=
    (howard_least hR h0 h1).2 (rowOne_between hR h1 (lt_target a).le lower hit)
  exact ⟨ha,((isNormal_veblen 1).monotone (add_le_add ha le_rfl)).trans lower⟩

/-- Neither the base nor its partner reaches beyond the displayed
endpoint. A further step would reflect the three positive coordinates
strictly below the least base. -/
theorem howard_exact_caps (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) :
    RowOneExactCap R howardThreshold (howardPartner+howardPartner) ∧
    RowOneExactCap R howardPartner (howardPartner+howardPartner) := by
  let x := howardThreshold
  let y := howardPartner
  have xy : x < y := lt_target _
  obtain ⟨rx,ry⟩ := doubled hR (Nat.zero_le _) hn
  have upper (z : O) (hit : R 1 x z) : z ≤ y+y := by
    by_contra! lt
    let S : Finset O := {x,y,y+y}
    have sx : x ∈ S := by simp [S]
    have sy : y ∈ S := by simp [S]
    have sd : y+y ∈ S := by simp [S]
    have bound (t : O) (ht : t ∈ S) : t < z := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact (xy.trans_le le_self_add).trans lt
      · exact le_self_add.trans_lt lt
      · exact lt
    obtain ⟨g,small,_,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR hn x z).mp hit).2 S bound
    have gxy := lt_of_not_ge ((ord y sy x sx).not.mp xy.not_ge)
    have ga := (row 1 hn x sx _ sd).mp rx
    have gb := (row 1 hn y sy _ sd).mp ry
    rw [←(add rfl y sy y sy _ sd).mp rfl] at ga gb
    exact (small x sx).not_ge (howard_double_lower hR (Nat.zero_le _) hn gxy ga gb).1
  refine ⟨⟨xy.le.trans le_self_add,fun z h=>⟨upper z,fun l=>rowOne_between hR hn h l rx⟩⟩,
    le_self_add,fun z h=>⟨fun e=>upper z ?_,fun l=>rowOne_between hR hn h l ry⟩⟩
  exact rowOne_transitive hR hn (howard_least hR (Nat.zero_le _) hn).1 e

noncomputable def howardFour : Fin 4 → O :=
  ![0,howardThreshold,howardPartner,howardPartner+howardPartner]

private theorem four_closed : AddClosed (Set.range howardFour) := by
  have pa : IsPrincipal (·+·) howardThreshold :=
    (level_epsilon 1 mem_one) ▸ isPrincipal_add_omega0_opow _
  have pb : IsPrincipal (·+·) howardPartner := partner_eps ▸ isPrincipal_add_omega0_opow _
  rintro _ ⟨i,rfl⟩ ⟨u,v,hu,hv,e⟩
  fin_cases i
  · exact (hu.not_ge zero_le).elim
  · exact ((pa hu hv).ne e).elim
  · exact ((pb hu hv).ne e).elim
  · have lt : howardPartner < howardPartner + howardPartner :=
      lt_add_of_pos_right _ partner_pos
    exact ⟨_,⟨2,rfl⟩,_,⟨2,rfl⟩,lt,lt,rfl⟩

/-- Least among *all* realizations of the signed diagram in every
finite additive language of positive order. -/
theorem howard_four_least (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) :
    IsLeast {f | RealizesSigned R n true (signedDiagram R n true howardFour) f} howardFour := by
  refine ⟨⟨?_,fun _=>four_closed,rfl⟩,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact base_pos
    · exact lt_target _
    · exact lt_add_of_pos_right howardPartner partner_pos
  intro f hf
  obtain ⟨rx,ry⟩ := doubled hR (Nat.zero_le _) hn
  obtain ⟨row,add⟩ := signedDiagram_exact.mp hf.2.2
  have sum : f 2 + f 2 = f 3 := ((add rfl).2 2 2 3).mpr rfl
  have a := (row ⟨1,Nat.lt_succ_of_le hn⟩ 1 3).mpr rx
  have b := (row ⟨1,Nat.lt_succ_of_le hn⟩ 2 3).mpr ry
  rw [←sum] at a b
  obtain ⟨lower,partner⟩ := howard_double_lower hR (Nat.zero_le _) hn
    (hf.1 (show (1:Fin 4)<2 by decide)) a b
  intro i
  fin_cases i
  · exact zero_le
  · exact lower
  · exact partner
  · exact (add_le_add partner partner).trans_eq sum

theorem howard_four_minimal (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) :
    SignedMinimal R n true (signedDiagram R n true howardFour) howardFour :=
  ⟨(howard_four_least hR hn).1,fun _ hg le=>le.antisymm ((howard_four_least hR hn).2 hg)⟩

end LogicUnity.CrossRepo
